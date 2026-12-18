//! Deep `IndexTerm`s: building, walking, and dropping a term far past any
//! recursion the default stack could carry.
//!
//! A stack overflow **aborts** rather than unwinding, so under a campaign it
//! reads as a harness that crashed rather than a specification that was too
//! deep — which is why the free-variable walks and `Drop` are iterative
//! (explicit worklists) rather than budgeted. These tests are the proof: each
//! constructs a term whose depth overflowed the old recursive code well
//! before these sizes (the derived recursive `Drop` aborted between 13k and
//! 14k `Unop` levels on a default test-thread stack, measured in a debug
//! build; every depth here is 20-75x past that), so a regression to recursion
//! aborts this test binary instead of shipping.
//!
//! The variant cycle below threads the chain through **every** `Term` variant
//! that owns `IndexTerm` children — boxed terms, `Vec`s of terms, and terms
//! nested inside members, arms, and binders — so a variant whose children the
//! draining `Drop` or the free-variable walk skipped would recurse (and
//! abort) here rather than only on whichever specification first builds it
//! deep.

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, Id, IndexTerm, IntegerType, Pattern, PatternKind, Sctype, Sign, Sym,
    SymSet, Term, UnOp,
};
use num_bigint::BigInt;

fn u32t() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

fn anon(num: u64) -> Sym {
    Sym { name: None, num }
}

fn lit() -> IndexTerm {
    IndexTerm {
        term: Term::Const(Const::Bits((Sign::Unsigned, 32), BigInt::from(1))),
        bt: u32t(),
    }
}

/// Wrap `child` in the `i % 35`th child-owning variant. Exhaustive over every
/// variant that owns `IndexTerm` children; the leaf variants (`Const`, `Sym`,
/// `SizeOf`, `OffsetOf`, `Nil`, `CnNone`) own none and have nothing to
/// exercise. Binder-introducing wrappers bind fresh anonymous symbols
/// (numbered from 1000) so they can never capture the probe symbol below.
fn wrap(i: usize, child: IndexTerm) -> IndexTerm {
    let b = Box::new(child);
    let m = || Id("m".into());
    let ct = || Sctype::Integer(IntegerType::SizeT);
    let term = match i % 35 {
        0 => Term::Unop(UnOp::Not, b),
        1 => Term::Binop(BinOp::Add, b, Box::new(lit())),
        2 => Term::Ite(b, Box::new(lit()), Box::new(lit())),
        3 => Term::EachI {
            start: 0,
            var: (anon(1000), u32t()),
            end: 1,
            body: b,
        },
        4 => Term::Tuple(vec![*b]),
        5 => Term::NthTuple(0, b),
        6 => Term::Struct(anon(2000), vec![(m(), *b)]),
        7 => Term::StructMember(b, m()),
        8 => Term::StructUpdate {
            target: b,
            member: m(),
            value: Box::new(lit()),
        },
        9 => Term::Record(vec![(m(), *b)]),
        10 => Term::RecordMember(b, m()),
        11 => Term::RecordUpdate {
            target: b,
            member: m(),
            value: Box::new(lit()),
        },
        12 => Term::Constructor(anon(2001), vec![(m(), *b)]),
        13 => Term::MemberShift(b, anon(2002), m()),
        14 => Term::ArrayShift {
            base: b,
            ct: ct(),
            index: Box::new(lit()),
        },
        15 => Term::CopyAllocId {
            addr: b,
            loc: Box::new(lit()),
        },
        16 => Term::HasAllocId(b),
        17 => Term::Cons(b, Box::new(lit())),
        18 => Term::Head(b),
        19 => Term::Tail(b),
        20 => Term::Representable(ct(), b),
        21 => Term::Good(ct(), b),
        22 => Term::Aligned {
            t: b,
            align: Box::new(lit()),
        },
        23 => Term::WrapI(IntegerType::SizeT, b),
        24 => Term::MapConst(u32t(), b),
        25 => Term::MapSet(b, Box::new(lit()), Box::new(lit())),
        26 => Term::MapGet(b, Box::new(lit())),
        27 => Term::MapDef((anon(1001), u32t()), b),
        28 => Term::Apply(anon(2003), vec![*b]),
        // The chain rides the *bound* position, where the binder is not in
        // scope, so a free symbol at the bottom stays free.
        29 => Term::Let((anon(1002), b), Box::new(lit())),
        30 => Term::Match(
            b,
            vec![(
                Pattern {
                    pattern: PatternKind::Wild,
                    bt: u32t(),
                },
                lit(),
            )],
        ),
        31 => Term::Cast(u32t(), b),
        32 => Term::CnSome(b),
        33 => Term::IsSome(b),
        34 => Term::GetOpt(b),
        _ => unreachable!(),
    };
    IndexTerm { term, bt: u32t() }
}

/// The pure-depth case: a one-million-level linear `Box` chain. The derived
/// recursive `Drop` overflowed the stack at a fraction of this depth; the
/// iterative drain keeps the depth on the heap, so this returns.
#[test]
fn a_million_deep_chain_drops_without_overflowing() {
    let mut deep = lit();
    for _ in 0..1_000_000 {
        deep = IndexTerm {
            term: Term::Unop(UnOp::Not, Box::new(deep)),
            bt: u32t(),
        };
    }
    drop(deep);
}

/// Every child-owning variant, cycled ~300k levels deep: the drain must take
/// the chain out of whichever position each variant owns it in — a skipped
/// edge recurses at full depth and aborts here.
#[test]
fn every_child_owning_variant_drains_through_drop() {
    let mut deep = lit();
    for i in 0..(35 * 8_500) {
        deep = wrap(i, deep);
    }
    drop(deep);
}

/// The free-variable walks over the same all-variant chain: a free symbol at
/// the bottom must come back — proving the walk reaches through every
/// variant's children iteratively, and that the ~17k binder scopes enclosing
/// it (every `EachI`/`MapDef` level, all binding other symbols) neither
/// capture it nor cost Rust stack.
#[test]
fn free_vars_walks_a_deep_term_iteratively() {
    let x = anon(7);
    let mut deep = IndexTerm {
        term: Term::Sym(x.clone()),
        bt: u32t(),
    };
    for i in 0..(35 * 8_500) {
        deep = wrap(i, deep);
    }
    assert_eq!(deep.free_vars(), SymSet::from([x.clone()]));
    let bts = deep.free_vars_bts();
    assert_eq!(bts.len(), 1);
    assert_eq!(bts.get(&x), Some(&u32t()));
}

/// Deep *binder* nesting specifically: 300k enclosing scopes of one shadowed
/// symbol, with the innermost occurrence bound and one outer occurrence free.
/// This is the shape where the walk's shadow accounting (a count per symbol,
/// raised and lowered as scopes open and close) has to agree with the old
/// recursive remove-from-the-body's-map arrangement at every level.
#[test]
fn deep_shadowed_binders_scope_correctly() {
    let s = anon(3);
    let var = |bt: BaseType| IndexTerm {
        term: Term::Sym(s.clone()),
        bt,
    };
    // let s = s in (let s = s in … (s) …): only the outermost bound term's
    // occurrence is free; every inner one sits under at least one `s` binder.
    let mut deep = var(u32t());
    for _ in 0..300_000 {
        deep = IndexTerm {
            term: Term::Let((s.clone(), Box::new(var(u32t()))), Box::new(deep)),
            bt: u32t(),
        };
    }
    assert_eq!(deep.free_vars(), SymSet::from([s.clone()]));
    assert_eq!(deep.free_vars_bts().len(), 1);
}

//! A typed generator of well-formed index terms over a pool of free
//! variables, and of the contexts that bind them.
//!
//! Two things distinguish it from a strategy written per property.
//!
//! **It generates at a requested type.** A [`Universe`] fixes the scalar
//! world — one `(sign, width)`, or math `Integer` — and every term comes out
//! at that type or at `Bool`, so a generated term is well typed by
//! construction rather than by the strategy author remembering. That is what
//! `eval` demands (`Bits` operands must share one tag, and `Bits` never mixes
//! with math integers) and what the solver's sorts demand, so a generator
//! that could produce a mistyped term would be measuring the type check
//! rather than the semantics.
//!
//! **It generates free variables, and binders that shadow them.** A closed
//! term reaches neither the declared-variable path nor the environments' most
//! interesting disagreement, which is a binder reusing a symbol the context
//! already binds. [`BINDERS`] therefore overlaps [`SCALAR_SYMS`] on purpose:
//! roughly a third of the `let`s and `each`es this emits rebind a pool
//! variable, so the two interpreters' shadowing rules are compared on every
//! run rather than by inspection.
//!
//! # Where the operator lists live
//!
//! [`binops`] defines the numeric operator list shared by differential and
//! soundness tests, including the integer and bitvector division families.
//! Keeping one list makes both tests exercise the same fragment.

use austen_lib::gen_dsl::{BaseType, BinOp, IndexTerm, Sctype, Sign, Sym, UnOp};
use num_bigint::BigInt;
use proptest::prelude::*;

use super::soundness::Ctx;
use super::{
    aligned, big_bits, binop, bits, boolean, c_char, c_int, cast, each_i, good, id, int, ite, let_,
    list_table, null, ptr, sym, unop, var,
};

/// The scalar world one generated term lives in.
///
/// A term's shape is the same either way; what changes is which operators
/// agree, which literals are worth drawing, and whether arithmetic wraps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Universe {
    Bits(Sign, u16),
    Integer,
}

impl Universe {
    pub fn bt(self) -> BaseType {
        match self {
            Universe::Bits(s, w) => BaseType::Bits(s, w),
            Universe::Integer => BaseType::Integer,
        }
    }
}

/// The symbols a pool binds at the universe's type.
pub const SCALAR_SYMS: [u64; 3] = [101, 102, 103];

/// The symbol a pool binds at `Bool`, so `declare` is exercised at a sort
/// that is not a bitvector.
pub const BOOL_SYM: u64 = 110;

/// Binder symbols for generated `let`s and `each`es.
///
/// `101` is in [`SCALAR_SYMS`] on purpose — see the module docs. The other
/// two are fresh, so the generator emits both the shadowing and the
/// non-shadowing case rather than only ever one of them.
pub const BINDERS: [u64; 3] = [1, 2, SCALAR_SYMS[0]];

/// The free variables a generated term may mention.
#[derive(Debug, Clone)]
pub struct Pool {
    universe: Universe,
    scalars: Vec<Sym>,
    booleans: Vec<Sym>,
}

impl Pool {
    /// The full pool: three variables at the universe's type and one at
    /// `Bool`.
    pub fn new(universe: Universe) -> Self {
        Pool {
            universe,
            scalars: SCALAR_SYMS.iter().map(|n| sym(*n)).collect(),
            booleans: vec![sym(BOOL_SYM)],
        }
    }

    /// No free variables — the closed case, which is what
    /// `smt_differential.rs` draws over: it decides a case by computing both
    /// sides, and a free variable has no single value to decode.
    pub fn closed(universe: Universe) -> Self {
        Pool {
            universe,
            scalars: Vec::new(),
            booleans: Vec::new(),
        }
    }
}

/// The `Bits` operators both interpreters agree on wherever `eval` answers.
///
/// `Div`, `Rem`, and `Mod` agree at both numeric classes, including negative
/// operands. Division by zero makes `eval` decline rather than disagree.
/// So do shifts: `eval` refuses an amount past the width
/// (C calls it undefined) and matches Z3 everywhere it does answer.
pub fn binops(universe: Universe) -> Vec<BinOp> {
    let mut ops = vec![
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Min,
        BinOp::Max,
        BinOp::Div,
        BinOp::Rem,
        BinOp::Mod,
    ];
    if matches!(universe, Universe::Bits(..)) {
        ops.extend([
            BinOp::BwXor,
            BinOp::BwAnd,
            BinOp::BwOr,
            BinOp::ShiftLeft,
            BinOp::ShiftRight,
        ]);
    }
    ops
}

/// The unary operators in the shared fragment. The bit-scans are `Bits`-only;
/// `Negate` applies at either bitvector signedness and at mathematical integers.
pub fn unops(universe: Universe) -> Vec<UnOp> {
    match universe {
        Universe::Bits(..) => vec![
            UnOp::BwCompl,
            UnOp::Negate,
            UnOp::BwClz,
            UnOp::BwCtz,
            UnOp::BwFfs,
            UnOp::BwFls,
        ],
        Universe::Integer => vec![UnOp::Negate],
    }
}

/// A literal at the universe's type.
///
/// `Bits` draws the boundaries — where wrapping and sign extension bite —
/// and then a spread across the whole range. `Integer` stays small, because
/// math-integer overflow makes `eval` decline and a declined case measures
/// nothing.
pub fn literal(universe: Universe) -> BoxedStrategy<IndexTerm> {
    match universe {
        Universe::Bits(sign, width) => {
            let (min, max) = austen_lib::gen_dsl::bits_range(sign, width);
            prop_oneof![
                Just(min.clone()),
                Just(max.clone()),
                Just(BigInt::ZERO),
                Just(BigInt::from(1)),
                (0i64..=i64::MAX).prop_map(move |n| {
                    let span = &max - &min + 1u32;
                    &min + (BigInt::from(n) % &span)
                }),
            ]
            .prop_map(move |n| big_bits(sign, width, n))
            .boxed()
        }
        Universe::Integer => (-1000i128..1000).prop_map(int).boxed(),
    }
}

/// A leaf: a literal, or one of the pool's variables at the same type.
fn leaf(pool: &Pool) -> BoxedStrategy<IndexTerm> {
    let lit = literal(pool.universe);
    if pool.scalars.is_empty() {
        return lit;
    }
    let bt = pool.universe.bt();
    let vars: Vec<IndexTerm> = pool
        .scalars
        .iter()
        .map(|s| IndexTerm::sym(s.clone(), bt.clone()))
        .collect();
    prop_oneof![
        2 => lit,
        1 => proptest::sample::select(vars),
    ]
    .boxed()
}

fn boolean_leaf(pool: &Pool) -> BoxedStrategy<IndexTerm> {
    let lit = any::<bool>().prop_map(boolean).boxed();
    if pool.booleans.is_empty() {
        return lit;
    }
    let vars: Vec<IndexTerm> = pool
        .booleans
        .iter()
        .map(|s| IndexTerm::sym(s.clone(), BaseType::Bool))
        .collect();
    prop_oneof![
        2 => lit,
        1 => proptest::sample::select(vars),
    ]
    .boxed()
}

/// A term at the universe's type, up to `depth` operators deep.
pub fn value_term(pool: Pool, depth: u32) -> BoxedStrategy<IndexTerm> {
    if depth == 0 {
        return leaf(&pool);
    }
    let universe = pool.universe;
    let bt = universe.bt();
    let inner = {
        let pool = pool.clone();
        move || value_term(pool.clone(), depth - 1)
    };
    let cond = {
        let pool = pool.clone();
        move || prop_term(pool.clone(), depth - 1)
    };
    let binder_bt = bt.clone();
    prop_oneof![
        4 => leaf(&pool),
        6 => (proptest::sample::select(binops(universe)), inner(), inner())
            .prop_map(|(op, a, b)| binop(op, a, b)),
        2 => (proptest::sample::select(unops(universe)), inner())
            .prop_map(|(op, a)| unop(op, a)),
        // A literal exponent: SMT expands it, `eval` squares and multiplies.
        // The exponent stays a literal because a symbolic one is refused.
        1 => (0i128..6, inner()).prop_map(move |(e, base)| {
            let exp = match universe {
                Universe::Bits(sign, width) => big_bits(sign, width, BigInt::from(e)),
                Universe::Integer => int(e),
            };
            binop(BinOp::Exp, base, exp)
        }),
        2 => (cond(), inner(), inner()).prop_map(|(c, a, b)| ite(c, a, b)),
        3 => (
            proptest::sample::select(BINDERS.to_vec()),
            inner(),
            inner()
        ).prop_map(move |(b, bound, body)| {
            // `let b = bound in body + b`, so the binding is actually read —
            // and, when `b` is a pool symbol, so that the read is the one
            // that distinguishes shadowing from a leak.
            let use_ = binop(BinOp::Add, body, var(b, binder_bt.clone()));
            let_(b, bound, use_)
        }),
    ]
    .boxed()
}

/// A term at `Bool` over the same universe.
pub fn prop_term(pool: Pool, depth: u32) -> BoxedStrategy<IndexTerm> {
    if depth == 0 {
        return boolean_leaf(&pool);
    }
    let universe = pool.universe;
    let inner = {
        let pool = pool.clone();
        move || prop_term(pool.clone(), depth - 1)
    };
    let operand = {
        let pool = pool.clone();
        move || value_term(pool.clone(), depth - 1)
    };
    let each_bt = universe.bt();
    prop_oneof![
        3 => boolean_leaf(&pool),
        4 => (
            proptest::sample::select(vec![BinOp::Lt, BinOp::Le, BinOp::Eq]),
            operand(),
            operand()
        ).prop_map(|(op, a, b)| binop(op, a, b)),
        3 => (
            proptest::sample::select(vec![BinOp::And, BinOp::Or, BinOp::Implies]),
            inner(),
            inner()
        ).prop_map(|(op, a, b)| binop(op, a, b)),
        2 => inner().prop_map(|a| unop(UnOp::Not, a)),
        2 => (
            proptest::sample::select(BINDERS.to_vec()),
            0i64..3,
            0i64..4,
            operand()
        ).prop_map(move |(b, start, span, bound)| {
            // `each i in start..=start+span. i <= bound`, over the same type,
            // so both interpreters bind the index the same way — and `i` is
            // sometimes a pool symbol, which is the capture case.
            let body = binop(BinOp::Le, var(b, each_bt.clone()), bound);
            each_i(start, b, each_bt.clone(), start + span, body)
        }),
    ]
    .boxed()
}

// ---- pointers, casts, and the C-type terms -------------------------------
//
// Everything below generates a term `austen_lib::gen_dsl::eval` has no arm for *yet*.
// That is deliberate and is why it lands ahead of the arms rather than with
// them: `agreement` skips a case `eval` declines, so these are inert against
// the comparison until an arm exists, and a generator written in the same
// commit as the arm it exercises is a generator nobody has seen fail.
//
// What makes them non-inert *now* is the other half of the contract — the SMT
// side must accept every one of them (`smt_differential.rs` asserts exactly
// that). So a malformed term is caught here, by the solver, in the commit that
// introduces it; when the arms land, the same terms start being compared
// without anything being rewritten.

/// Addresses a generated pointer may name.
///
/// Chosen against `list_table`'s node — 16 bytes, aligned to 8 — so
/// `Good<struct List *>` and `Aligned` come out true for some and false for
/// others rather than uniformly one of them. The last two are the ends of the
/// space, where `MemberShift`/`ArrayShift`'s wrapping is visible: CN's runtime
/// does this arithmetic in `uintptr_t` (`utils.h:408`) and the translation
/// `bvadd`s, so a shift off the top wraps rather than saturating.
pub const ADDRESSES: [u64; 7] = [0, 4, 8, 16, 20, 0x2000_0000_0000, u64::MAX - 7];

/// A pointer-valued term: NULL, an address, or one shifted.
///
/// `MemberShift` and `ArrayShift` both read `list_table`, so a property using
/// this must translate against that table — `value_of` with no structs cannot
/// size `struct List`.
pub fn pointer_term(depth: u32) -> BoxedStrategy<IndexTerm> {
    let leaf = prop_oneof![
        1 => Just(null()),
        3 => proptest::sample::select(ADDRESSES.to_vec()).prop_map(ptr),
    ]
    .boxed();
    if depth == 0 {
        return leaf;
    }
    let (tag, _) = list_table();
    let member_tag = tag.clone();
    let inner = move || pointer_term(depth - 1);
    prop_oneof![
        4 => leaf,
        // `&p->value` / `&p->next` — offsets 0 and 8 in the shared table, so
        // one of the two is the identity and the other is not.
        2 => (
            proptest::sample::select(vec!["value", "next"]),
            inner(),
        ).prop_map(move |(m, p)| {
            IndexTerm::member_shift(p, member_tag.clone(), id(m))
        }),
        // `&base[i]` over both a 4-byte and a 16-byte element, at a *signed*
        // index. A signed `-1` steps back one element rather than forward 2^32 of them.
        2 => (
            proptest::sample::select(vec![c_int(), Sctype::Struct(tag.clone())]),
            -3i128..4,
            inner(),
        ).prop_map(|(ct, i, p)| {
            IndexTerm::array_shift_cast(p, ct, bits(Sign::Signed, 32, i))
        }),
    ]
    .boxed()
}

/// The base types a generated `Cast` may cross between.
///
/// `Integer` is deliberately absent: CN's solver reaches `assert false` on
/// `Integer ↔ Bits` (`solver.ml:1027`) and this translation refuses it in
/// kind, so a generated one would only ever exercise a refusal — which
/// `smt_support.rs` already pins by name, and which `agreement` would panic on
/// if `eval` ever started answering it.
pub fn cast_types() -> Vec<BaseType> {
    vec![
        BaseType::Bits(Sign::Unsigned, 8),
        BaseType::Bits(Sign::Signed, 8),
        BaseType::Bits(Sign::Signed, 32),
        BaseType::Bits(Sign::Unsigned, 64),
        BaseType::Loc(None),
    ]
}

/// A closed term at `bt`, for whichever of [`cast_types`] it is.
fn scalar_at(bt: BaseType, depth: u32) -> BoxedStrategy<IndexTerm> {
    match bt {
        BaseType::Bits(sign, width) => value_term(Pool::closed(Universe::Bits(sign, width)), depth),
        _ => pointer_term(depth),
    }
}

/// `(to)(x : from)`, over every pair of [`cast_types`].
///
/// The pair is drawn rather than fixed because the rule is asymmetric and easy
/// to get backwards: `bv_cast` extends by the **source's** sign and the
/// target's never matters, so `(u64)(i8)-1` is all-ones while `(u64)(u8)255`
/// is `255` — two casts to one target that differ only in where they came
/// from.
pub fn cast_term(depth: u32) -> BoxedStrategy<IndexTerm> {
    (
        proptest::sample::select(cast_types()),
        proptest::sample::select(cast_types()),
    )
        .prop_flat_map(move |(from, to)| {
            scalar_at(from, depth).prop_map(move |t| cast(to.clone(), t))
        })
        .boxed()
}

/// A proposition about pointers: the two orderings, equality, and `Aligned`.
///
/// `Lt`/`Le` are absent because `eval` refuses them at `Loc` and CN todos
/// them; `LtPointer`/`LePointer` are the spellings that have a reading, and
/// both are **unsigned**
/// 64-bit comparisons. Generate addresses on either side of the sign boundary.
pub fn pointer_prop(depth: u32) -> BoxedStrategy<IndexTerm> {
    let operand = move || pointer_term(depth);
    prop_oneof![
        3 => (
            proptest::sample::select(vec![BinOp::LtPointer, BinOp::LePointer, BinOp::Eq]),
            operand(),
            operand(),
        ).prop_map(|(op, a, b)| binop(op, a, b)),
        2 => (proptest::sample::select(vec![1i128, 2, 4, 8, 16]), operand())
            .prop_map(|(a, p)| aligned(p, big_bits(Sign::Unsigned, 64, BigInt::from(a)))),
        2 => (
            proptest::sample::select(good_ctypes()),
            operand(),
        ).prop_map(|(ct, p)| good(ct, p)),
    ]
    .boxed()
}

/// The pointee types a generated `Good<T *>` may name.
///
/// Every `Good` in the CN corpus is on a pointer — 66 of them, censused across
/// all 55 exported specs, with no struct value and no array — so this is the
/// shape worth generating rather than a survey of `Sctype`. The alignments
/// are 1, 4 and 8, and `Void` is the special case CN's `Memory.align_of_ctype`
/// sends to 1 where the layout table would refuse it.
pub fn good_ctypes() -> Vec<Sctype> {
    let (tag, _) = list_table();
    vec![
        Sctype::Pointer(Box::new(c_char())),
        Sctype::Pointer(Box::new(c_int())),
        Sctype::Pointer(Box::new(Sctype::Struct(tag))),
        Sctype::Pointer(Box::new(Sctype::Void)),
    ]
}

/// A context binding every variable in the pool to a closed literal.
///
/// This is `eval`'s shape of context — the projection
/// [`Ctx::values`](super::soundness::Ctx::values) succeeds on — so a term
/// generated over the same pool always has an environment `eval` can answer
/// under, and a declined case is `eval`'s partiality rather than a missing
/// binding.
pub fn context(pool: &Pool) -> BoxedStrategy<Ctx> {
    let scalars = pool.scalars.clone();
    let booleans = pool.booleans.clone();
    let universe = pool.universe;

    let scalar_values = proptest::collection::vec(literal(universe), scalars.len());
    let bool_values = proptest::collection::vec(any::<bool>(), booleans.len());

    (scalar_values, bool_values)
        .prop_map(move |(vs, bs)| {
            let mut bindings: Vec<(Sym, IndexTerm)> = scalars
                .iter()
                .cloned()
                .zip(vs)
                .chain(booleans.iter().cloned().zip(bs.into_iter().map(boolean)))
                .collect();
            bindings.sort_by(|(a, _), (b, _)| a.cmp(b));
            Ctx::new(bindings)
        })
        .boxed()
}

/// A pool and a matching context and term, drawn together.
///
/// The three have to agree — a term may only mention what the pool declares,
/// and the context must bind all of it — so they are drawn from one strategy
/// rather than being three parameters a property has to keep consistent.
pub fn context_and_term(universe: Universe, depth: u32) -> BoxedStrategy<(Ctx, IndexTerm)> {
    let pool = Pool::new(universe);
    (context(&pool), value_term(pool, depth)).boxed()
}

/// [`context_and_term`] at `Bool`.
pub fn context_and_prop(universe: Universe, depth: u32) -> BoxedStrategy<(Ctx, IndexTerm)> {
    let pool = Pool::new(universe);
    (context(&pool), prop_term(pool, depth)).boxed()
}

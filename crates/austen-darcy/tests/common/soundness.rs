//! The soundness law both properties are instances of, and the one way to ask
//! it.
//!
//! A *transform* takes a term to another term. It is **sound at a context**
//! when the solver cannot separate the two under everything the context says:
//!
//! ```text
//!     ctx  ⊨  before == after
//! ```
//!
//! The two properties this file exists for are that law with different halves
//! filled in, which is why there is one prover here and not two:
//!
//! | property | `before` | `after` | a context binds a symbol to |
//! |---|---|---|---|
//! | `eval` is sound | `e` | the literal `eval(e, ctx)` returned | a **value** |
//! | partial evaluation is sound | `e` | `partialEval(e, ctx)` | a **term** |
//!
//! So `eval`'s soundness is partial evaluation's with the residual required to
//! be closed. Stating it once is what keeps the two from drifting into
//! different notions of "agrees".
//!
//! # Why validity and not a model comparison
//!
//! [`smt_differential`] answers a neighbouring question by *computing* both
//! sides: it translates a **closed** term, reads Z3's model, and compares the
//! decoded value against `eval`'s. That is the right shape for a closed term,
//! where the model is forced, and it cannot be stretched to a term with free
//! variables — there is no single value to decode.
//!
//! Asking the solver to *refute* the equality instead lifts exactly that
//! restriction, and buys three things a closed comparison cannot reach:
//!
//! * **the declared-variable path** — [`Translator::declare`] and `Env::Root`
//!   lookups, which a closed term never touches;
//! * **shadowing** — a `let` or an `each` binder that reuses a context
//!   symbol, where an environment that resolved to the wrong one would be
//!   invisible to any closed term;
//! * **every** model rather than one. A model comparison passes when the
//!   translation is underconstrained and Z3 happens to name the right value;
//!   `Proof::Proved` is a statement about all of them.
//!
//! [`smt_differential`]: ../smt_differential.rs
//! [`Translator::declare`]: austen_darcy::smt::Translator::declare

use austen_darcy::smt::{Env, Proof, SmtError};
use austen_lib::gen_dsl::{IndexTerm, Scalar, StructDef, Sym, SymMap, Value, free_vars_bts_list};

use super::in_address;

/// What each free variable is equal to.
///
/// Deliberately a list of *terms* rather than of values: that is what makes
/// one context type serve both properties. `eval`'s context is the special
/// case where every right-hand side is a closed literal, which
/// [`values`](Ctx::values) is the projection into.
#[derive(Debug, Clone)]
pub struct Ctx(Vec<(Sym, IndexTerm)>);

impl Ctx {
    pub fn new(bindings: Vec<(Sym, IndexTerm)>) -> Self {
        Ctx(bindings)
    }

    pub fn empty() -> Self {
        Ctx(Vec::new())
    }

    pub fn iter(&self) -> impl Iterator<Item = &(Sym, IndexTerm)> {
        self.0.iter()
    }

    /// The environment `eval` reads: each binding evaluated closed.
    ///
    /// `None` when any right-hand side is outside `eval`'s fragment — a
    /// context that chains one variable through another, say. Such a context
    /// is still a perfectly good one for the *term* instantiation, which is
    /// why this is a projection rather than the representation.
    pub fn values(&self) -> Option<SymMap<Value>> {
        self.0
            .iter()
            .map(|(s, t)| Some((s.clone(), austen_lib::gen_dsl::eval(t, &SymMap::new())?)))
            .collect()
    }

    /// The environment a term-to-term transform reads.
    pub fn terms(&self) -> SymMap<IndexTerm> {
        self.0.iter().cloned().collect()
    }

    /// The equalities the solver assumes: `x == e`, one per binding.
    ///
    /// The variable is annotated at its binding's type, so the two sides of
    /// each equality are at one sort by construction and a mismatch is a
    /// malformed context rather than a refutation to puzzle over.
    pub fn equalities(&self) -> Vec<IndexTerm> {
        self.0
            .iter()
            .map(|(s, t)| equals(&IndexTerm::sym(s.clone(), t.bt.clone()), t))
            .collect()
    }
}

/// `a == b`, at whatever type the two share.
///
/// Through [`IndexTerm::eq`] rather than built by hand, because that path
/// carries a `debug_assert_eq!` on the two operand types — which is exactly
/// the invariant [`Ctx::equalities`] claims below, and a hand-rolled
/// `Term::Binop` would let a mistyped context through to be puzzled over as a
/// refutation instead.
pub fn equals(a: &IndexTerm, b: &IndexTerm) -> IndexTerm {
    IndexTerm::eq(a.clone(), b.clone())
}

/// The term denoting a value — what makes `eval`'s answer comparable to a
/// term at all.
///
/// The inverse of evaluation on the fragment `eval` returns: every arm builds
/// the constant `eval_const` would have read back. `None` for a value with no
/// literal, which today is only a record whose members collide (the smart
/// constructor's rejection) — kept as an `Option` rather than a panic so a
/// future `Value` variant is a skipped case and not a broken test file.
///
/// One deviation to know about: `Scalar::Pointer` is provenance-free, because
/// `eval` drops CN's `alloc_id`. Round-tripping it therefore has to invent
/// one, and [`super::ptr`]'s is as good as any — the translation compares
/// addresses and ignores the id, so nothing downstream reads what was
/// invented.
pub fn literal(v: &Value) -> Option<IndexTerm> {
    Some(match v {
        Value::Unit => IndexTerm::unit(),
        Value::Scalar(Scalar::Int(n)) => super::big_int(n.clone()),
        Value::Scalar(Scalar::Bits(sign, width, n)) => super::big_bits(*sign, *width, n.clone()),
        Value::Scalar(Scalar::Bool(b)) => super::boolean(*b),
        Value::Scalar(Scalar::Pointer { addr, .. }) => super::ptr(*addr),
        Value::Struct { tag, fields } => {
            let members = fields
                .iter()
                .map(|(id, v)| Some((id.clone(), literal(v)?)))
                .collect::<Option<Vec<_>>>()?;
            IndexTerm::struct_(tag.clone(), members)
        }
        Value::Record(fields) => {
            let members = fields
                .iter()
                .map(|(id, v)| Some((id.clone(), literal(v)?)))
                .collect::<Option<Vec<_>>>()?;
            IndexTerm::record(members).ok()?
        }
        // No literal: a constructor value names its constructor and not the
        // datatype a written-back term's `bt` would have to carry, and a map
        // value has no term spelling at all. The translation refuses the
        // datatype and map terms anyway, so there is nothing to compare.
        Value::Constructor { .. } | Value::Map { .. } => return None,
    })
}

/// What asking the law returned.
///
/// Four outcomes rather than a `bool`, because only one of them is a
/// soundness failure and the other three must not be able to hide inside a
/// pass. [`Refuted`](Outcome::Refuted) is the finding: a model where the
/// transform changed the term's meaning. `Unknown` is the solver declining,
/// and `Untranslatable` is the documented row where `eval` answers and the
/// translation refuses, as with an untranslatable right operand of a
/// short-circuit connective. Both are loud at the
/// call site instead of being counted as agreement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Proved,
    Refuted,
    Unknown(Option<String>),
    Untranslatable(SmtError),
}

/// Ask the law: is `before == after` under everything `ctx` says?
pub fn sound_at(ctx: &Ctx, before: &IndexTerm, after: &IndexTerm) -> Outcome {
    sound_at_in(ctx, before, after, &[])
}

/// [`sound_at`] against a struct layout table.
pub fn sound_at_in(
    ctx: &Ctx,
    before: &IndexTerm,
    after: &IndexTerm,
    structs: &[(Sym, StructDef)],
) -> Outcome {
    let assumptions = ctx.equalities();
    let goal = equals(before, after);

    in_address(structs, |tr, prover| {
        // Every symbol the goal or an assumption mentions, declared once:
        // the two have to be read against *one* environment, or the
        // equalities constrain a different variable than the goal reads and
        // the proof is vacuous. `goal` is `before == after`, so it already
        // contributes both sides' symbols.
        let free = free_vars_bts_list(std::iter::once(&goal).chain(assumptions.iter()));
        let vars = match tr.declare_all(&free) {
            Ok(vars) => vars,
            Err(e) => return Outcome::Untranslatable(e),
        };
        let env = Env::Root(&vars);

        let mut asserted = Vec::with_capacity(assumptions.len());
        for a in &assumptions {
            match tr.boolean(&env, a) {
                Ok(b) => asserted.push(b),
                Err(e) => return Outcome::Untranslatable(e),
            }
        }
        let goal = match tr.boolean(&env, &goal) {
            Ok(g) => g,
            Err(e) => return Outcome::Untranslatable(e),
        };

        let refs: Vec<_> = asserted.iter().collect();
        match prover.prove_under(&refs, &goal) {
            Proof::Proved => Outcome::Proved,
            Proof::Refuted => Outcome::Refuted,
            Proof::Unknown { reason } => Outcome::Unknown(reason),
        }
    })
}

/// What `eval` reduces `e` to under `ctx`, as a term — the residual whose
/// soundness [`eval_is_sound`] then asks about.
///
/// `None` when `eval` declines, which is not an answer either way: `eval` is
/// deliberately partial (an `i128` carrier, C's shift rules, division by
/// zero) and the solver answering where it does not is the expected shape,
/// not a disagreement.
///
/// Separate from `eval_is_sound` because "did `eval` answer" and "was the
/// answer sound" are different questions with very different costs, and only
/// the second needs a solver. The anti-vacuity check asks the first 600
/// times; routing it through the prover made that a 600-solve test measuring
/// something no solver was needed for.
pub fn eval_residual(ctx: &Ctx, e: &IndexTerm) -> Option<IndexTerm> {
    let env = ctx.values()?;
    literal(&austen_lib::gen_dsl::eval(e, &env)?)
}

/// The law for `eval`: `eval(e, ctx) = v` implies `ctx ⊨ e == v`.
///
/// `None` exactly where [`eval_residual`] declines.
pub fn eval_is_sound(ctx: &Ctx, e: &IndexTerm) -> Option<Outcome> {
    Some(sound_at(ctx, e, &eval_residual(ctx, e)?))
}

/// Assert the law holds, with the failure naming both sides.
///
/// **The one place the outcome policy is written.** The three non-`Proved`
/// outcomes are separated on purpose: a `Refuted` is a soundness bug in
/// whichever half produced `after`, while the other two mean the check never
/// ran and would otherwise be a silent pass. Every caller goes through here
/// rather than matching `Outcome` itself, so adding a fourth outcome is one
/// edit and cannot be handled as a pass by whichever call site forgot.
#[track_caller]
pub fn assert_sound(ctx: &Ctx, before: &IndexTerm, after: &IndexTerm) {
    assert_sound_in(ctx, before, after, &[]);
}

/// [`assert_sound`] against a struct layout table.
#[track_caller]
pub fn assert_sound_in(
    ctx: &Ctx,
    before: &IndexTerm,
    after: &IndexTerm,
    structs: &[(Sym, StructDef)],
) {
    match sound_at_in(ctx, before, after, structs) {
        Outcome::Proved => {}
        Outcome::Refuted => panic!(
            "unsound: a model separates the two under {:?}\n  before: {before:?}\n  after:  {after:?}",
            ctx.0
        ),
        Outcome::Unknown(reason) => panic!("the solver gave up ({reason:?}) on {before:?}"),
        Outcome::Untranslatable(e) => {
            panic!("the translation refused {before:?} / {after:?}: {e}")
        }
    }
}

//! Term builders, shared C fixtures, and the oracles the SMT tests ask
//! questions through.
//!
//! [`value_of`] is the sharp one: it translates a *closed* term, asks Z3 for a
//! model, and decodes the answer. That makes every semantic claim in these
//! tests a **measurement of what Z3 actually does**, not a restatement of what
//! the port intended — which matters most exactly where CN's own reading and
//! `austen_lib::gen_dsl::eval`'s disagree, since a test written from the documentation
//! would confirm the documentation rather than the code.
//!
//! Beside it are the *validity* oracles — [`is_valid`], [`is_satisfiable`],
//! [`constraint_is_valid`], and the law in [`soundness`] — which ask about
//! every model rather than reading one, and so are the only ones that work on
//! a term with free variables. [`terms`] is the generator both kinds draw
//! from.

#![allow(dead_code)]

/// The soundness law, and the prover that asks it.
pub mod soundness;
/// A typed generator of terms over free variables, and of their contexts.
pub mod terms;

use austen_darcy::smt::{
    Env, ModelValue, PointerEncoding, Program, Proof, Prover, SmtError, SolverConfig, Translator,
};
use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, FunctionBody, Id, IndexTerm, IntegerBaseType, IntegerType,
    LogicalConstraint, LogicalFunctionDef, Sctype, Sign, StructDef, Sym, Term, UnOp,
};
use num_bigint::BigInt;

/// Shared synthetic heap used by Darcy integration tests.
pub fn heap() -> austen_lib::gen_dsl::Region {
    austen_lib::gen_dsl::Region {
        base: 0x10000,
        size: austen_lib::gen_dsl::DEFAULT_HEAP_BYTES,
    }
}

// ---- term builders -------------------------------------------------------

pub fn at(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

pub fn int(n: i128) -> IndexTerm {
    at(Term::Const(Const::Z(n.into())), BaseType::Integer)
}

pub fn big_int(n: BigInt) -> IndexTerm {
    at(Term::Const(Const::Z(n)), BaseType::Integer)
}

pub fn bits(sign: Sign, width: u16, n: i128) -> IndexTerm {
    at(
        Term::Const(Const::Bits((sign, width), n.into())),
        BaseType::Bits(sign, width),
    )
}

pub fn big_bits(sign: Sign, width: u16, n: BigInt) -> IndexTerm {
    at(
        Term::Const(Const::Bits((sign, width), n)),
        BaseType::Bits(sign, width),
    )
}

pub fn u8t(n: i128) -> IndexTerm {
    bits(Sign::Unsigned, 8, n)
}

pub fn i8t(n: i128) -> IndexTerm {
    bits(Sign::Signed, 8, n)
}

pub fn u32t(n: i128) -> IndexTerm {
    bits(Sign::Unsigned, 32, n)
}

pub fn i32t(n: i128) -> IndexTerm {
    bits(Sign::Signed, 32, n)
}

pub fn u64t(n: i128) -> IndexTerm {
    bits(Sign::Unsigned, 64, n)
}

pub fn boolean(b: bool) -> IndexTerm {
    at(Term::Const(Const::Bool(b)), BaseType::Bool)
}

pub fn null() -> IndexTerm {
    at(Term::Const(Const::Null), BaseType::Loc(None))
}

pub fn ptr(addr: u64) -> IndexTerm {
    at(
        Term::Const(Const::Pointer {
            alloc_id: BigInt::from(7),
            addr: BigInt::from(addr),
        }),
        BaseType::Loc(None),
    )
}

pub fn sym(num: u64) -> Sym {
    Sym { name: None, num }
}

pub fn named(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

pub fn var(num: u64, bt: BaseType) -> IndexTerm {
    IndexTerm::sym(sym(num), bt)
}

pub fn id(name: &str) -> Id {
    Id(name.into())
}

/// A unary application, annotated at the operand's type — the annotation is
/// not what dispatch reads, but a plausible one keeps the term well-formed.
pub fn unop(op: UnOp, t: IndexTerm) -> IndexTerm {
    let bt = t.bt.clone();
    at(Term::Unop(op, Box::new(t)), bt)
}

pub fn binop(op: BinOp, a: IndexTerm, b: IndexTerm) -> IndexTerm {
    let bt = match op {
        BinOp::And
        | BinOp::Or
        | BinOp::Implies
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Eq
        | BinOp::LtPointer
        | BinOp::LePointer
        | BinOp::SetMember
        | BinOp::Subset => BaseType::Bool,
        _ => a.bt.clone(),
    };
    at(Term::Binop(op, Box::new(a), Box::new(b)), bt)
}

/// A shared record fixture, with its base type read off its members.
/// Unlike `IndexTerm::record`, this omits duplicate-member validation so callers
/// building known-valid fixtures need no `Result` unwrap.
pub fn record(fields: Vec<(Id, IndexTerm)>) -> IndexTerm {
    let bt = BaseType::Record(
        fields
            .iter()
            .map(|(i, t)| (i.clone(), t.bt.clone()))
            .collect(),
    );
    at(Term::Record(fields), bt)
}

pub fn ite(c: IndexTerm, a: IndexTerm, b: IndexTerm) -> IndexTerm {
    let bt = a.bt.clone();
    at(Term::Ite(Box::new(c), Box::new(a), Box::new(b)), bt)
}

pub fn let_(binder: u64, bound: IndexTerm, body: IndexTerm) -> IndexTerm {
    let bt = body.bt.clone();
    at(
        Term::Let((sym(binder), Box::new(bound)), Box::new(body)),
        bt,
    )
}

pub fn each_i(start: i64, binder: u64, bt: BaseType, end: i64, body: IndexTerm) -> IndexTerm {
    at(
        Term::EachI {
            start,
            var: (sym(binder), bt),
            end,
            body: Box::new(body),
        },
        BaseType::Bool,
    )
}

pub fn cast(target: BaseType, t: IndexTerm) -> IndexTerm {
    at(Term::Cast(target.clone(), Box::new(t)), target)
}

/// C-type predicate fixtures shared by `smt_layout`, `smt_support`, and `terms`.
/// These predicates desugar before translation.
pub fn good(ct: Sctype, t: IndexTerm) -> IndexTerm {
    at(Term::Good(ct, Box::new(t)), BaseType::Bool)
}

pub fn representable(ct: Sctype, t: IndexTerm) -> IndexTerm {
    at(Term::Representable(ct, Box::new(t)), BaseType::Bool)
}

pub fn aligned(t: IndexTerm, align: IndexTerm) -> IndexTerm {
    at(
        Term::Aligned {
            t: Box::new(t),
            align: Box::new(align),
        },
        BaseType::Bool,
    )
}

/// Provenance-only term fixtures shared by `smt_pointers`, `smt_scalars`, and
/// `smt_support`.
pub fn has_alloc_id(p: IndexTerm) -> IndexTerm {
    at(Term::HasAllocId(Box::new(p)), BaseType::Bool)
}

pub fn copy_alloc_id(addr: IndexTerm, loc: IndexTerm) -> IndexTerm {
    at(
        Term::CopyAllocId {
            addr: Box::new(addr),
            loc: Box::new(loc),
        },
        BaseType::Loc(None),
    )
}

// ---- shared C fixtures ---------------------------------------------------

pub fn u8_() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 8)
}

pub fn i32_() -> BaseType {
    BaseType::Bits(Sign::Signed, 32)
}

pub fn u64_() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 64)
}

pub fn c_int() -> Sctype {
    Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int))
}

pub fn c_char() -> Sctype {
    Sctype::Integer(IntegerType::Char)
}

/// `struct List { int value; struct List *next; }` — 4 bytes, 4 of padding,
/// then 8: 16 padded, aligned to 8.
///
/// Here rather than per file because three test files assert offsets, sizes
/// and member order against it, and two definitions of one fixture can drift.
/// Returns the tag with it, so nothing has to restate `named("List", 30)`.
pub fn list_table() -> (Sym, Vec<(Sym, StructDef)>) {
    let tag = named("List", 30);
    let def = StructDef {
        members: vec![
            (id("value"), c_int()),
            (
                id("next"),
                Sctype::Pointer(Box::new(Sctype::Struct(tag.clone()))),
            ),
        ],
    };
    (tag.clone(), vec![(tag, def)])
}

// ---- oracles -------------------------------------------------------------

/// Open a Z3 context, a translator and a solver, and run `f` in them.
///
/// Every oracle below goes through here, so "how a test reaches Z3" is one
/// fact rather than six copies of the same five-line preamble. `Send + Sync`
/// because [`SolverConfig::scope`] requires them of the closure and its
/// result.
pub fn in_context<R: Send + Sync>(
    structs: &[(Sym, StructDef)],
    f: impl FnOnce(&mut Translator<'_>, &Prover) -> R + Send + Sync,
) -> R {
    in_encoding(Program::new(structs), PointerEncoding::default(), f)
}

/// A concrete-evaluator comparison uses address equality explicitly rather
/// than CN's default allocation-carrying pointer equality.
pub fn in_address<R: Send + Sync>(
    structs: &[(Sym, StructDef)],
    f: impl FnOnce(&mut Translator<'_>, &Prover) -> R + Send + Sync,
) -> R {
    in_encoding(Program::new(structs), PointerEncoding::Address, f)
}

/// [`in_context`], on a translator reading pointers as CN's
/// `NULL | AiA(alloc_id, addr)` datatype.
///
/// A second *name* rather than a flag at the call site: a test that is about
/// provenance should say so where it is read. It is not a second
/// implementation — everything below takes the encoding as a parameter, so
/// the two paths cannot drift.
pub fn in_provenance<R: Send + Sync>(
    structs: &[(Sym, StructDef)],
    f: impl FnOnce(&mut Translator<'_>, &Prover) -> R + Send + Sync,
) -> R {
    in_encoding(Program::new(structs), PointerEncoding::Provenance, f)
}

fn in_encoding<R: Send + Sync>(
    program: Program<'_>,
    pointers: PointerEncoding,
    f: impl FnOnce(&mut Translator<'_>, &Prover) -> R + Send + Sync,
) -> R {
    let config = SolverConfig::default();
    config.scope(|| {
        let mut tr = Translator::with_pointers(program, pointers);
        let prover = Prover::new(&config);
        f(&mut tr, &prover)
    })
}

// ---- the four oracle bodies -----------------------------------------------
//
// Free functions over the borrowed translator, so the `*_at` family and the
// `*_with_functions` family are each one line over them. That is what makes
// "what `translates` means" one fact: the two families differ in the
// `Program` they open, and in nothing else.

fn does_translate(tr: &mut Translator<'_>, t: &IndexTerm) -> bool {
    let Ok(vars) = tr.declare_all(&t.free_vars_bts()) else {
        return false;
    };
    tr.term(&Env::Root(&vars), t).is_ok()
}

fn refusal(tr: &mut Translator<'_>, t: &IndexTerm) -> SmtError {
    // A free variable at an untranslatable type is itself a refusal, and
    // the one a caller wants to see — declaring is where a
    // `Datatype`-sorted variable is first rejected.
    let vars = match tr.declare_all(&t.free_vars_bts()) {
        Ok(vars) => vars,
        Err(e) => return e,
    };
    match tr.term(&Env::Root(&vars), t) {
        Ok(_) => panic!("expected a refusal, got a translation"),
        Err(e) => e,
    }
}

fn model_value(
    tr: &mut Translator<'_>,
    prover: &Prover,
    t: &IndexTerm,
) -> Result<ModelValue, SmtError> {
    let expr = tr.term(&Env::Empty, t)?;
    let model = prover
        .model()
        .expect("an assertion-free solver is satisfiable");
    tr.decode(&model, &expr)
}

fn holds(tr: &mut Translator<'_>, prover: &Prover, t: &IndexTerm) -> bool {
    let vars = tr.declare_all(&t.free_vars_bts()).expect("declares");
    let goal = tr.boolean(&Env::Root(&vars), t).expect("translates");
    prover.assert(&goal);
    prover.check().is_sat()
}

/// What Z3 says a **closed** scalar term is worth.
///
/// No assertions, so the check is trivially satisfiable and the model is read
/// under completion — the value of a ground term is forced whatever the model
/// happens to name.
pub fn value_of(t: &IndexTerm) -> Result<ModelValue, SmtError> {
    value_of_in(t, &[])
}

pub fn value_of_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> Result<ModelValue, SmtError> {
    value_at(t, structs, PointerEncoding::default())
}

pub fn value_at(
    t: &IndexTerm,
    structs: &[(Sym, StructDef)],
    pointers: PointerEncoding,
) -> Result<ModelValue, SmtError> {
    in_encoding(Program::new(structs), pointers, |tr, prover| {
        model_value(tr, prover, t)
    })
}

/// The signed mathematical value of a closed `Bits`/`Integer` term.
pub fn number_of(t: &IndexTerm) -> BigInt {
    match value_of(t).expect("translates") {
        ModelValue::Int(n) => n,
        v @ ModelValue::Bits { .. } => v.signed_value().expect("a Bits has one"),
        other => panic!("not a number: {other:?}"),
    }
}

/// The unsigned bit pattern of a closed `Bits`/`Loc` term.
pub fn pattern_of(t: &IndexTerm) -> BigInt {
    value_of(t)
        .expect("translates")
        .choice_bits()
        .expect("a fixed-width value")
        .1
}

pub fn bool_of(t: &IndexTerm) -> bool {
    bool_at(t, PointerEncoding::default())
}

pub fn bool_at(t: &IndexTerm, pointers: PointerEncoding) -> bool {
    match value_at(t, &[], pointers).expect("translates") {
        ModelValue::Bool(b) => b,
        other => panic!("not a boolean under {pointers:?}: {other:?}"),
    }
}

/// Is this term valid — true under every assignment to its free variables?
pub fn is_valid(t: &IndexTerm) -> bool {
    is_valid_in(t, &[])
}

pub fn is_valid_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> bool {
    valid_at(t, structs, PointerEncoding::default())
}

pub fn valid_at(t: &IndexTerm, structs: &[(Sym, StructDef)], pointers: PointerEncoding) -> bool {
    in_encoding(Program::new(structs), pointers, |tr, prover| {
        let vars = tr.declare_all(&t.free_vars_bts()).expect("declares");
        let goal = tr.boolean(&Env::Root(&vars), t).expect("translates");
        matches!(prover.prove(&goal), Proof::Proved)
    })
}

/// Is there *any* assignment satisfying this term?
pub fn is_satisfiable(t: &IndexTerm) -> bool {
    satisfiable_at(t, PointerEncoding::default())
}

pub fn satisfiable_at(t: &IndexTerm, pointers: PointerEncoding) -> bool {
    in_encoding(Program::default(), pointers, |tr, prover| {
        holds(tr, prover, t)
    })
}

/// A constraint's validity, so `Forall` can be tested the way it arrives.
pub fn constraint_is_valid(lc: &LogicalConstraint) -> bool {
    in_context(&[], |tr, prover| {
        let vars = tr.declare_all(&lc.free_vars_bts()).expect("declares");
        let goal = tr.constraint(&Env::Root(&vars), lc).expect("translates");
        matches!(prover.prove(&goal), Proof::Proved)
    })
}

// ---- the same oracles, on CN's pointer ------------------------------------
//
// Named wrappers rather than a flag at every call site: a test that is about
// provenance should say so where it is read. Each is one line over the
// `*_at` form above, so there is no second implementation to drift.

pub fn value_of_with_provenance(t: &IndexTerm) -> Result<ModelValue, SmtError> {
    value_at(t, &[], PointerEncoding::Provenance)
}

pub fn bool_of_with_provenance(t: &IndexTerm) -> bool {
    bool_at(t, PointerEncoding::Provenance)
}

pub fn is_valid_with_provenance(t: &IndexTerm) -> bool {
    valid_at(t, &[], PointerEncoding::Provenance)
}

pub fn is_valid_with_provenance_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> bool {
    valid_at(t, structs, PointerEncoding::Provenance)
}

pub fn translates_with_provenance_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> bool {
    translates_at(t, structs, PointerEncoding::Provenance)
}

pub fn is_satisfiable_with_provenance(t: &IndexTerm) -> bool {
    satisfiable_at(t, PointerEncoding::Provenance)
}

/// The error a term fails to translate with.
pub fn translation_error(t: &IndexTerm) -> SmtError {
    translation_error_in(t, &[])
}

pub fn translation_error_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> SmtError {
    in_context(structs, |tr, _| refusal(tr, t))
}

/// The four oracles above, on a translator that also carries a logical
/// function table — what a `Term::Apply` resolves its callee against.
///
/// Named entry points rather than a fourth parameter on every helper above,
/// which is `in_provenance`'s rule: a test that is about the function table
/// should say so where it is read. They are not a second implementation —
/// each is one line over the same shared body, so the two families cannot
/// drift on what "translates" or "satisfiable" means.
///
/// No `structs` parameter: nothing needs both tables at once yet, and a
/// `&[]` at every call site would be noise. Add one by taking a `Program`
/// here if a test ever wants a struct-typed logical function.
pub fn in_functions<R: Send + Sync>(
    functions: &[(Sym, LogicalFunctionDef)],
    f: impl FnOnce(&mut Translator<'_>, &Prover) -> R + Send + Sync,
) -> R {
    in_encoding(
        Program::default().and_functions(functions),
        PointerEncoding::default(),
        f,
    )
}

pub fn translates_with_functions(t: &IndexTerm, functions: &[(Sym, LogicalFunctionDef)]) -> bool {
    in_functions(functions, |tr, _| does_translate(tr, t))
}

pub fn function_translation_error(
    t: &IndexTerm,
    functions: &[(Sym, LogicalFunctionDef)],
) -> SmtError {
    in_functions(functions, |tr, _| refusal(tr, t))
}

/// What Z3 says a closed term is worth, against a function table.
///
/// Useful when the supplied equations determine the result, including closed
/// recursive applications. Entailment tests separately check that the solver
/// must respect those equations, rather than accepting one model's choice.
pub fn value_with_functions(
    t: &IndexTerm,
    functions: &[(Sym, LogicalFunctionDef)],
) -> Result<ModelValue, SmtError> {
    in_functions(functions, |tr, prover| model_value(tr, prover, t))
}

pub fn satisfiable_with_functions(t: &IndexTerm, functions: &[(Sym, LogicalFunctionDef)]) -> bool {
    in_functions(functions, |tr, prover| holds(tr, prover, t))
}

/// Entailment requires a proof; `Unknown` is not an unsatisfiability result.
pub fn valid_with_functions(t: &IndexTerm, functions: &[(Sym, LogicalFunctionDef)]) -> bool {
    in_functions(functions, |tr, prover| {
        let vars = tr.declare_all(&t.free_vars_bts()).expect("declares");
        let goal = tr.boolean(&Env::Root(&vars), t).expect("translates");
        matches!(prover.prove(&goal), Proof::Proved)
    })
}

/// The general form of the two families above: a whole `Program`, for a test
/// whose subject is a table these have no named opener for — or one that needs
/// more than one table at once. Still one line over the same shared bodies, so
/// it is a third spelling of "what translates" and not a third meaning.
pub fn in_program<R: Send + Sync>(
    program: Program<'_>,
    f: impl FnOnce(&mut Translator<'_>, &Prover) -> R + Send + Sync,
) -> R {
    in_encoding(program, PointerEncoding::default(), f)
}

pub fn translates_with_program(t: &IndexTerm, program: Program<'_>) -> bool {
    in_program(program, |tr, _| does_translate(tr, t))
}

pub fn value_with_program(t: &IndexTerm, program: Program<'_>) -> Result<ModelValue, SmtError> {
    in_program(program, |tr, prover| model_value(tr, prover, t))
}

/// Compare an `eval` value with a decoded model value using the same agreement
/// rule across test suites.
pub fn agreed(expected: &austen_lib::gen_dsl::Value, actual: &ModelValue) -> bool {
    use austen_lib::gen_dsl::{Scalar, Value};
    match (expected, actual) {
        (Value::Scalar(Scalar::Bool(a)), ModelValue::Bool(b)) => a == b,
        (Value::Scalar(Scalar::Int(a)), ModelValue::Int(b)) => a == b,
        (Value::Scalar(Scalar::Bits(_, _, a)), v @ ModelValue::Bits { .. }) => {
            v.signed_value() == Some(a.clone())
        }
        // Concrete comparisons explicitly use Address encoding: `eval`
        // does not carry the SMT pointer's allocation identity.
        (
            Value::Scalar(Scalar::Pointer { addr, .. }),
            ModelValue::Pointer {
                alloc_id: None,
                addr: b,
            },
        ) => addr == b,
        _ => false,
    }
}

/// One builder for every logical-function fixture, taking the `Sym` rather
/// than minting it.
///
/// Taking it is what lets a *recursive* body mention its own callee, and what
/// keeps a function's name and number written once — a table whose row names a
/// function nobody applies is a silent pass in a file whose whole subject is
/// name resolution. `body: None` is CN's `Uninterp`.
pub fn logical(
    name: &Sym,
    args: Vec<(Sym, BaseType)>,
    ret: BaseType,
    body: Option<FunctionBody>,
) -> (Sym, LogicalFunctionDef) {
    (
        name.clone(),
        LogicalFunctionDef {
            name: name.clone(),
            args,
            return_bt: ret,
            body,
        },
    )
}

pub fn def(
    name: &Sym,
    args: Vec<(Sym, BaseType)>,
    ret: BaseType,
    body: IndexTerm,
) -> (Sym, LogicalFunctionDef) {
    logical(name, args, ret, Some(FunctionBody::Def(body)))
}

pub fn rec_def(
    name: &Sym,
    args: Vec<(Sym, BaseType)>,
    ret: BaseType,
    body: IndexTerm,
) -> (Sym, LogicalFunctionDef) {
    logical(name, args, ret, Some(FunctionBody::RecDef(body)))
}

/// An unsigned 8-bit model value, for the `Bits` assertions above.
pub fn bits_value(n: u64) -> ModelValue {
    ModelValue::Bits {
        sign: Sign::Unsigned,
        width: 8,
        unsigned: BigInt::from(n),
    }
}

/// Whether a term translates at all, for the support-matrix tests.
pub fn translates(t: &IndexTerm) -> bool {
    translates_in(t, &[])
}

pub fn translates_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> bool {
    translates_at(t, structs, PointerEncoding::default())
}

pub fn translates_at(
    t: &IndexTerm,
    structs: &[(Sym, StructDef)],
    pointers: PointerEncoding,
) -> bool {
    in_encoding(Program::new(structs), pointers, |tr, _| {
        does_translate(tr, t)
    })
}

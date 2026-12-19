//! `eval`'s fragment, as a test.
//!
//! Which `Term`s and `Const`s the evaluator reduces is a fact the whole
//! project reasons from: it decides how far a specification converts and
//! which constraints a generator can check. Written down only in prose and in
//! `eval_at`'s `_ => None`, it is precisely the shape that goes stale: adding
//! a `Term` variant compiles everywhere and silently lands outside the
//! fragment.
//!
//! So the point here is **totality**, not coverage — the other tests do
//! coverage. The `match`es below have no `_` arm, so a variant added to
//! `austen_lib::gen_dsl` fails to compile here until someone writes down what it does.
//!
//! # Four axes, because a context is more than one table
//!
//! [`eval`] runs under the empty context and [`eval_in`] under a real one, and
//! the difference is not cosmetic: the layout-dependent terms (`SizeOf`,
//! `OffsetOf`, the two shifts, and the three C-type predicates) *decline*
//! without a struct table. A matrix with one column would either call those
//! unsupported, which is wrong, or call them supported and quietly stop
//! testing the empty-context path that the plain validation actually runs on.
//!
//! [`GenModule`] now carries three tables a term can read, so there are four
//! columns rather than two: `Apply` needs the *logical function* table and no
//! layouts at all, `Constructor` and `Match` need the *datatype* table and
//! neither of the others, and filing any of them under one verdict with
//! `SizeOf` would say the struct table was what unblocked it. Which table an
//! arm depends on is the fact a reader comes here for. The probes are
//! **drop-one** rather than a nested chain: every term runs under the full
//! context and under the full context minus each table, and the verdict is
//! the set of tables whose removal makes it decline — so an arm that one day
//! reads *two* tables fails loudly here instead of classifying as whichever
//! table a chain would probe later, and a fourth table joins as one more
//! probe rather than a position in an order.

use austen_lib::gen_dsl::{
    BaseType, BinOp, CertainDeclines, Const, ConstructorDef, DatatypeDef, Evaluator, FunctionBody,
    GenModule, Id, IndexTerm, IntegerBaseType, IntegerType, LogicalFunctionDef, Pattern,
    PatternKind, Sctype, Sign, StructDef, Sym, SymMap, Term, UnOp, eval, eval_in,
};
use num_bigint::BigInt;
use strum::IntoEnumIterator;

/// What this evaluator does with a construct, per context.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Support {
    /// Reduces to a value under either entry point.
    Evaluates,
    /// Reduces only when the context carries the C struct layouts.
    NeedsLayouts,
    /// Reduces only when the context carries the logical function table.
    NeedsFunctions,
    /// Reduces only when the context carries the datatype table.
    NeedsDatatypes,
    /// Outside the fragment: `None` however it is called.
    Outside,
}

use Support::{Evaluates, NeedsDatatypes, NeedsFunctions, NeedsLayouts, Outside};

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn at(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

fn u64_() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 64)
}

fn u64t(n: i128) -> IndexTerm {
    at(
        Term::Const(Const::Bits((Sign::Unsigned, 64), n.into())),
        u64_(),
    )
}

fn boolean(b: bool) -> IndexTerm {
    at(Term::Const(Const::Bool(b)), BaseType::Bool)
}

fn ptr(addr: u64) -> IndexTerm {
    at(
        Term::Const(Const::Pointer {
            alloc_id: BigInt::ZERO,
            addr: addr.into(),
        }),
        BaseType::Loc(None),
    )
}

fn c_int() -> Sctype {
    Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int))
}

/// `struct List { int value; struct List *next; }`: one padded member and
/// one pointer member, so sizes and offsets are both observable.
fn list_ctx() -> (Sym, GenModule) {
    let tag = sym("List", 30);
    let def = StructDef {
        members: vec![
            (Id("value".into()), c_int()),
            (
                Id("next".into()),
                Sctype::Pointer(Box::new(Sctype::Struct(tag.clone()))),
            ),
        ],
    };
    (
        tag.clone(),
        GenModule {
            structs: vec![(tag, def)],
            ..GenModule::default()
        },
    )
}

/// The name the `Apply` row applies, and its declaration: `f() = 1`, the
/// shape of CN's nullary builtins such as `MAXi32`.
fn applied() -> Sym {
    sym("f", 94)
}

/// [`list_ctx`] plus the logical function table — the third probe context.
fn funcs_ctx() -> GenModule {
    let (_, mut ctx) = list_ctx();
    let f = LogicalFunctionDef {
        name: applied(),
        args: vec![],
        return_bt: u64_(),
        body: Some(FunctionBody::Def(u64t(1))),
    };
    ctx.functions = vec![(applied(), f)];
    ctx
}

/// The constructor the `Constructor` and `Match` rows build, and the
/// datatype declaring it: `datatype Unit { U {} }`, the smallest inhabited
/// shape.
fn constructed() -> Sym {
    sym("U", 96)
}

/// [`funcs_ctx`] plus the datatype table — the *full* context, which is what
/// a converted specification hands the engines and the harness.
fn full_ctx() -> GenModule {
    let mut ctx = funcs_ctx();
    let dt = sym("Unit", 97);
    ctx.datatypes = vec![(
        dt.clone(),
        DatatypeDef {
            name: dt,
            constructors: vec![ConstructorDef {
                name: constructed(),
                params: vec![],
            }],
        },
    )];
    ctx
}

/// One representative term per `Term` variant, with what it should do.
///
/// Representative in the sense that matters: it is a term the arm *would*
/// reduce if the arm existed, so an `Outside` verdict is about the missing arm
/// and not about a badly-built operand.
fn cases() -> Vec<(&'static str, IndexTerm, Support)> {
    let (tag, _) = list_ctx();
    let member = Id("next".into());
    let record_bt = BaseType::Record(vec![(Id("f".into()), u64_())]);
    let struct_bt = BaseType::Struct(tag.clone());
    vec![
        ("Const", u64t(1), Evaluates),
        ("Sym", at(Term::Sym(sym("x", 1)), u64_()), Outside),
        (
            "Unop",
            at(
                Term::Unop(UnOp::Not, Box::new(boolean(true))),
                BaseType::Bool,
            ),
            Evaluates,
        ),
        (
            "Binop",
            at(
                Term::Binop(BinOp::Add, Box::new(u64t(1)), Box::new(u64t(2))),
                u64_(),
            ),
            Evaluates,
        ),
        (
            "Ite",
            at(
                Term::Ite(
                    Box::new(boolean(true)),
                    Box::new(u64t(1)),
                    Box::new(u64t(2)),
                ),
                u64_(),
            ),
            Evaluates,
        ),
        (
            "EachI",
            at(
                Term::EachI {
                    start: 0,
                    var: (sym("i", 90), u64_()),
                    end: 2,
                    body: Box::new(boolean(true)),
                },
                BaseType::Bool,
            ),
            Evaluates,
        ),
        (
            "Tuple",
            at(Term::Tuple(vec![u64t(1)]), BaseType::Tuple(vec![u64_()])),
            Outside,
        ),
        (
            "NthTuple",
            at(
                Term::NthTuple(
                    0,
                    Box::new(at(
                        Term::Tuple(vec![u64t(1)]),
                        BaseType::Tuple(vec![u64_()]),
                    )),
                ),
                u64_(),
            ),
            Outside,
        ),
        (
            "Struct",
            at(
                Term::Struct(tag.clone(), vec![(Id("value".into()), u64t(1))]),
                struct_bt.clone(),
            ),
            Evaluates,
        ),
        (
            "StructMember",
            at(
                Term::StructMember(
                    Box::new(at(
                        Term::Struct(tag.clone(), vec![(Id("value".into()), u64t(7))]),
                        struct_bt.clone(),
                    )),
                    Id("value".into()),
                ),
                u64_(),
            ),
            Evaluates,
        ),
        (
            "StructUpdate",
            at(
                Term::StructUpdate {
                    target: Box::new(at(
                        Term::Struct(tag.clone(), vec![(Id("value".into()), u64t(1))]),
                        struct_bt,
                    )),
                    member: Id("value".into()),
                    value: Box::new(u64t(2)),
                },
                BaseType::Struct(tag.clone()),
            ),
            Evaluates,
        ),
        (
            "Record",
            at(
                Term::Record(vec![(Id("f".into()), u64t(1))]),
                record_bt.clone(),
            ),
            Evaluates,
        ),
        (
            "RecordMember",
            at(
                Term::RecordMember(
                    Box::new(at(
                        Term::Record(vec![(Id("f".into()), u64t(9))]),
                        record_bt.clone(),
                    )),
                    Id("f".into()),
                ),
                u64_(),
            ),
            Evaluates,
        ),
        (
            "RecordUpdate",
            at(
                Term::RecordUpdate {
                    target: Box::new(at(Term::Record(vec![(Id("f".into()), u64t(1))]), record_bt)),
                    member: Id("f".into()),
                    value: Box::new(u64t(2)),
                },
                BaseType::Record(vec![(Id("f".into()), u64_())]),
            ),
            Evaluates,
        ),
        (
            "Constructor",
            at(
                Term::Constructor(constructed(), vec![]),
                BaseType::Datatype(sym("Unit", 97)),
            ),
            NeedsDatatypes,
        ),
        (
            "MemberShift",
            at(
                Term::MemberShift(Box::new(ptr(0x1000)), tag.clone(), member),
                BaseType::Loc(None),
            ),
            NeedsLayouts,
        ),
        (
            "ArrayShift",
            at(
                Term::ArrayShift {
                    base: Box::new(ptr(0x1000)),
                    ct: c_int(),
                    index: Box::new(u64t(2)),
                },
                BaseType::Loc(None),
            ),
            // Sized without the table — an `int` needs no struct definition —
            // so this one answers under either entry point. The table matters
            // only for a struct element.
            Evaluates,
        ),
        (
            "CopyAllocId",
            at(
                Term::CopyAllocId {
                    addr: Box::new(u64t(1)),
                    loc: Box::new(ptr(0x1000)),
                },
                BaseType::Loc(None),
            ),
            Outside,
        ),
        (
            "HasAllocId",
            at(Term::HasAllocId(Box::new(ptr(0x1000))), BaseType::Bool),
            Outside,
        ),
        (
            "SizeOf",
            at(Term::SizeOf(Sctype::Struct(tag.clone())), u64_()),
            NeedsLayouts,
        ),
        (
            "OffsetOf",
            at(Term::OffsetOf(tag.clone(), Id("next".into())), u64_()),
            NeedsLayouts,
        ),
        (
            "Nil",
            at(Term::Nil(u64_()), BaseType::List(Box::new(u64_()))),
            Outside,
        ),
        (
            "Cons",
            at(
                Term::Cons(
                    Box::new(u64t(1)),
                    Box::new(at(Term::Nil(u64_()), BaseType::List(Box::new(u64_())))),
                ),
                BaseType::List(Box::new(u64_())),
            ),
            Outside,
        ),
        (
            "Head",
            at(
                Term::Head(Box::new(at(
                    Term::Nil(u64_()),
                    BaseType::List(Box::new(u64_())),
                ))),
                u64_(),
            ),
            Outside,
        ),
        (
            "Tail",
            at(
                Term::Tail(Box::new(at(
                    Term::Nil(u64_()),
                    BaseType::List(Box::new(u64_())),
                ))),
                BaseType::List(Box::new(u64_())),
            ),
            Outside,
        ),
        (
            "Representable",
            at(
                Term::Representable(
                    Sctype::Pointer(Box::new(Sctype::Struct(tag.clone()))),
                    Box::new(ptr(0x1000)),
                ),
                BaseType::Bool,
            ),
            // `Evaluates` where `Good` on the *same* C type is `NeedsLayouts`,
            // and that is the whole difference between the two predicates on
            // a pointer: under `cnBV`, `Representable` on a pointer is
            // vacuously `true` (CN's `makeTerm.ml`), so it never asks the
            // table for the pointee's alignment. Only `Good` does.
            Evaluates,
        ),
        (
            "Good",
            at(
                Term::Good(
                    Sctype::Pointer(Box::new(Sctype::Struct(tag.clone()))),
                    Box::new(ptr(0x1000)),
                ),
                BaseType::Bool,
            ),
            NeedsLayouts,
        ),
        (
            "Aligned",
            at(
                Term::Aligned {
                    t: Box::new(ptr(0x1000)),
                    align: Box::new(u64t(8)),
                },
                BaseType::Bool,
            ),
            // No layout involved: the alignment is given rather than looked up.
            Evaluates,
        ),
        (
            "WrapI",
            at(
                Term::WrapI(c_integer_type(), Box::new(u64t(1))),
                BaseType::Bits(Sign::Signed, 32),
            ),
            Outside,
        ),
        (
            "MapConst",
            at(
                Term::MapConst(u64_(), Box::new(u64t(0))),
                BaseType::make_map(u64_(), u64_()),
            ),
            Evaluates,
        ),
        (
            "MapSet",
            at(
                Term::MapSet(Box::new(map_const()), Box::new(u64t(0)), Box::new(u64t(1))),
                BaseType::make_map(u64_(), u64_()),
            ),
            Evaluates,
        ),
        (
            "MapGet",
            at(
                Term::MapGet(Box::new(map_const()), Box::new(u64t(0))),
                u64_(),
            ),
            Evaluates,
        ),
        (
            "MapDef",
            at(
                Term::MapDef((sym("i", 93), u64_()), Box::new(u64t(0))),
                BaseType::make_map(u64_(), u64_()),
            ),
            Outside,
        ),
        (
            "Apply",
            at(Term::Apply(applied(), vec![]), u64_()),
            NeedsFunctions,
        ),
        (
            "Let",
            at(
                Term::Let(
                    (sym("y", 95), Box::new(u64t(3))),
                    Box::new(at(Term::Sym(sym("y", 95)), u64_())),
                ),
                u64_(),
            ),
            Evaluates,
        ),
        (
            "Match",
            at(
                Term::Match(
                    Box::new(at(
                        Term::Constructor(constructed(), vec![]),
                        BaseType::Datatype(sym("Unit", 97)),
                    )),
                    vec![(
                        Pattern {
                            pattern: PatternKind::Constructor(constructed(), vec![]),
                            bt: BaseType::Datatype(sym("Unit", 97)),
                        },
                        u64t(1),
                    )],
                ),
                u64_(),
            ),
            // Through its scrutinee: destructuring is structural, but only a
            // constructor value can be destructured and only the table
            // builds one.
            NeedsDatatypes,
        ),
        (
            "Cast",
            at(Term::Cast(u64_(), Box::new(ptr(0x1000))), u64_()),
            Evaluates,
        ),
        (
            "CnNone",
            at(Term::CnNone(u64_()), BaseType::Option(Box::new(u64_()))),
            Outside,
        ),
        (
            "CnSome",
            at(
                Term::CnSome(Box::new(u64t(1))),
                BaseType::Option(Box::new(u64_())),
            ),
            Outside,
        ),
        (
            "IsSome",
            at(
                Term::IsSome(Box::new(at(
                    Term::CnNone(u64_()),
                    BaseType::Option(Box::new(u64_())),
                ))),
                BaseType::Bool,
            ),
            Outside,
        ),
        (
            "GetOpt",
            at(
                Term::GetOpt(Box::new(at(
                    Term::CnNone(u64_()),
                    BaseType::Option(Box::new(u64_())),
                ))),
                u64_(),
            ),
            Outside,
        ),
    ]
}

fn map_const() -> IndexTerm {
    at(
        Term::MapConst(u64_(), Box::new(u64t(0))),
        BaseType::make_map(u64_(), u64_()),
    )
}

fn c_integer_type() -> IntegerType {
    IntegerType::Signed(IntegerBaseType::Int)
}

/// `Sym` is the one case whose verdict is about the *environment* rather than
/// the fragment: it reduces when bound and declines when not, and the table
/// above draws it unbound. Named here so the `Outside` above is not read as a
/// missing arm.
#[test]
fn a_symbol_is_outside_only_because_the_table_binds_nothing() {
    let x = at(Term::Sym(sym("x", 1)), u64_());
    let mut env = SymMap::new();
    env.insert(
        sym("x", 1),
        austen_lib::gen_dsl::Value::Scalar(austen_lib::gen_dsl::Scalar::Int(3.into())),
    );
    assert!(eval(&x, &env).is_some());
    assert!(eval(&x, &SymMap::new()).is_none());
}

#[test]
fn evaluator_is_a_reusable_context_for_pure_terms() {
    let full = full_ctx();
    let evaluator = Evaluator::new(&full);
    let env = SymMap::new();
    let literal = u64t(7);

    assert_eq!(
        Evaluator::empty().eval(&literal, &env),
        eval(&literal, &env)
    );

    let cases = cases();
    for name in ["SizeOf", "Apply", "Constructor", "Match"] {
        let term = &cases
            .iter()
            .find(|(candidate, _, _)| *candidate == name)
            .expect("the support matrix contains the context-dependent term")
            .1;
        assert_eq!(
            evaluator.eval(term, &env),
            eval_in(term, &env, &full),
            "{name}"
        );
        assert!(evaluator.eval(term, &env).is_some(), "{name}");
    }

    let term = at(Term::Apply(applied(), vec![]), u64_());
    assert_eq!(Evaluator::empty().eval(&term, &env), None);
    assert_eq!(
        Evaluator::from_declarations(full.declarations()).eval(&term, &env),
        evaluator.eval(&term, &env)
    );
}

#[test]
fn every_term_constructor_is_classified() {
    let full = full_ctx();
    let env = SymMap::new();
    let cases = cases();

    for (name, term, support) in &cases {
        let bare = eval(term, &env).is_some();
        let with_full = eval_in(term, &env, &full).is_some();
        let declines_without = |strip: fn(&mut GenModule)| {
            let mut ctx = full.clone();
            strip(&mut ctx);
            eval_in(term, &env, &ctx).is_none()
        };
        let actual = if !with_full {
            assert!(
                !bare,
                "{name}: reduces bare but not under the full context — a table made an arm worse"
            );
            Outside
        } else {
            let needed = (
                declines_without(|c| c.structs.clear()),
                declines_without(|c| c.functions.clear()),
                declines_without(|c| c.datatypes.clear()),
            );
            let verdict = match needed {
                (false, false, false) => Evaluates,
                (true, false, false) => NeedsLayouts,
                (false, true, false) => NeedsFunctions,
                (false, false, true) => NeedsDatatypes,
                // A term reading two tables has no single-table verdict;
                // extend `Support` rather than letting it file under
                // whichever table a probe order happens to reach.
                _ => panic!("{name}: needs more than one table ({needed:?}) — extend Support"),
            };
            assert_eq!(
                bare,
                verdict == Evaluates,
                "{name}: bare evaluation disagrees with the drop-one verdict"
            );
            verdict
        };
        assert_eq!(actual, *support, "{name}");
        assert_eq!(
            term_name_of(&term.term),
            *name,
            "the case is filed under the wrong constructor"
        );
    }

    // Totality: one case per variant, none twice.
    let mut names: Vec<&str> = cases.iter().map(|(n, _, _)| *n).collect();
    names.sort_unstable();
    let mut deduped = names.clone();
    deduped.dedup();
    assert_eq!(names, deduped, "a constructor is classified twice");
    let mut all = ALL_TERM_NAMES.to_vec();
    all.sort_unstable();
    assert_eq!(
        names, all,
        "every `Term` constructor needs exactly one row here"
    );
}

/// Every `Const`, classified under the pure evaluator: one row per variant,
/// which `every_constant_is_classified` checks against the forcing function.
fn const_cases() -> Vec<(&'static str, Const, Support)> {
    vec![
        ("Z", Const::Z(BigInt::from(1)), Evaluates),
        (
            "Bits",
            Const::Bits((Sign::Unsigned, 8), BigInt::from(1)),
            Evaluates,
        ),
        ("Q", Const::Q(num_rational::BigRational::default()), Outside),
        (
            "MemByte",
            Const::MemByte {
                alloc_id: None,
                value: BigInt::ZERO,
            },
            Outside,
        ),
        (
            "Pointer",
            Const::Pointer {
                alloc_id: BigInt::ZERO,
                addr: BigInt::from(16),
            },
            Evaluates,
        ),
        ("AllocId", Const::AllocId(BigInt::ZERO), Outside),
        ("Bool", Const::Bool(true), Evaluates),
        ("Unit", Const::Unit, Evaluates),
        ("Null", Const::Null, Evaluates),
        ("CTypeConst", Const::CTypeConst(c_int()), Outside),
        // Source defaults need an input evaluator; the pure convenience has none.
        ("Default", Const::InputDefault(u64_()), Outside),
        // Compiler placeholders never evaluate, even with an input evaluator.
        ("Unknown", Const::Unknown(u64_()), Outside),
    ]
}

#[test]
fn every_constant_is_classified() {
    let env = SymMap::new();
    let cases = const_cases();

    for (name, c, support) in &cases {
        let term = at(Term::Const(c.clone()), u64_());
        let actual = if eval(&term, &env).is_some() {
            Evaluates
        } else {
            Outside
        };
        assert_eq!(actual, *support, "{name}");
        assert_eq!(const_name_of(c), *name);
    }
    assert_eq!(cases.len(), ALL_CONST_NAMES.len());
}

/// Every `BinOp`, at the types where it either has a reading or pointedly does
/// not. The pointer row is the interesting one and the reason this exists
/// separately from the term matrix: `Eq`, `LtPointer` and `LePointer` reduce at
/// `Loc` and `Lt`/`Le` do not, which is CN's own asymmetry rather than an
/// oversight.
#[test]
fn every_binop_is_classified_at_a_pointer() {
    let env = SymMap::new();
    let reduces = |op: BinOp| {
        let t = at(
            Term::Binop(op, Box::new(ptr(0x10)), Box::new(ptr(0x20))),
            BaseType::Bool,
        );
        eval(&t, &env).is_some()
    };
    for op in BinOp::iter() {
        let expected = matches!(op, BinOp::Eq | BinOp::LtPointer | BinOp::LePointer);
        assert_eq!(reduces(op), expected, "{op:?} at Loc");
    }
}

/// Aggregate equality is an explicit value-class policy, not a consequence
/// of every aggregate deriving Rust equality. Maps, declared datatype
/// constructors, structs, and records all have a language reading —
/// `Value::language_eq`'s, CN's own `EQ` arm coverage — while cross-class
/// pairs still fail closed.
#[test]
fn equality_is_classified_at_aggregate_values() {
    let full = full_ctx();
    let env = SymMap::new();
    let binop = |op: BinOp, left: IndexTerm, right: IndexTerm, ctx: &GenModule| {
        eval_in(
            &at(
                Term::Binop(op, Box::new(left), Box::new(right)),
                BaseType::Bool,
            ),
            &env,
            ctx,
        )
        .and_then(|value| value.as_bool())
    };

    let datatype = at(
        Term::Constructor(constructed(), vec![]),
        BaseType::Datatype(sym("Unit", 97)),
    );
    for op in BinOp::iter() {
        assert_eq!(
            binop(op, datatype.clone(), datatype.clone(), &full),
            (op == BinOp::Eq).then_some(true),
            "{op:?} at Datatype"
        );
    }
    let mut without_datatypes = full.clone();
    without_datatypes.datatypes.clear();
    assert_eq!(
        binop(
            BinOp::Eq,
            datatype.clone(),
            datatype.clone(),
            &without_datatypes,
        ),
        None
    );

    let map_bt = BaseType::make_map(u64_(), u64_());
    let map = at(Term::MapConst(u64_(), Box::new(u64t(3))), map_bt);
    assert_eq!(binop(BinOp::Eq, map.clone(), map, &full), Some(true));

    let (tag, _) = list_ctx();
    let struct_ = at(
        Term::Struct(tag.clone(), vec![]),
        BaseType::Struct(tag.clone()),
    );
    assert_eq!(
        binop(BinOp::Eq, struct_.clone(), struct_.clone(), &full),
        Some(true)
    );
    // Two struct tags are two types: decline, never false.
    let other_tag = at(
        Term::Struct(sym("Other", 98), vec![]),
        BaseType::Struct(sym("Other", 98)),
    );
    assert_eq!(binop(BinOp::Eq, struct_, other_tag, &full), None);
    let record_bt = BaseType::Record(vec![(Id("f".into()), u64_())]);
    let record = at(Term::Record(vec![(Id("f".into()), u64t(1))]), record_bt);
    assert_eq!(binop(BinOp::Eq, record.clone(), record, &full), Some(true));
    assert_eq!(binop(BinOp::Eq, datatype, u64t(1), &full), None);
}

/// `CertainDeclines` is the evaluator's fragment read statically, so it owes
/// the matrix the same verdicts: every head with no arm is claimed, nothing
/// that reduces is, and a table a term needs is a static miss once that
/// table is gone. The two exceptions are the rows whose `Outside` is about
/// the *input* rather than the fragment — an unbound symbol and a source
/// default — which no static reading can decide.
#[test]
fn the_static_decline_analysis_agrees_with_the_matrix() {
    let full = full_ctx();
    let env = SymMap::new();
    let claimed = |term: &IndexTerm, ctx: &GenModule| {
        let verdict = CertainDeclines::new(ctx.declarations()).certain(term, &SymMap::new());
        if verdict.is_some() {
            assert_eq!(
                eval_in(term, &env, ctx),
                None,
                "claimed to decline, but it reduces: {term:?}"
            );
        }
        verdict.is_some()
    };
    let without = |strip: fn(&mut GenModule)| {
        let mut ctx = full.clone();
        strip(&mut ctx);
        ctx
    };

    for (name, term, support) in &cases() {
        assert_eq!(
            claimed(term, &full),
            *support == Outside && *name != "Sym",
            "{name} under the full context"
        );
        for (table, ctx, needs) in [
            ("structs", without(|c| c.structs.clear()), NeedsLayouts),
            (
                "functions",
                without(|c| c.functions.clear()),
                NeedsFunctions,
            ),
            (
                "datatypes",
                without(|c| c.datatypes.clear()),
                NeedsDatatypes,
            ),
        ] {
            assert_eq!(
                claimed(term, &ctx),
                *support == needs || (*support == Outside && *name != "Sym"),
                "{name} without the {table} table"
            );
        }
    }

    for (name, constant, support) in const_cases() {
        assert_eq!(
            claimed(&at(Term::Const(constant), u64_()), &full),
            support == Outside && name != "Default",
            "{name}"
        );
    }
}

/// The forcing functions: exhaustive `match`es with no `_` arm, so a new
/// variant is a compile error here rather than a silent omission above.
fn term_name_of(t: &Term) -> &'static str {
    match t {
        Term::Const(_) => "Const",
        Term::Sym(_) => "Sym",
        Term::Unop(_, _) => "Unop",
        Term::Binop(_, _, _) => "Binop",
        Term::Ite(_, _, _) => "Ite",
        Term::EachI { .. } => "EachI",
        Term::Tuple(_) => "Tuple",
        Term::NthTuple(_, _) => "NthTuple",
        Term::Struct(_, _) => "Struct",
        Term::StructMember(_, _) => "StructMember",
        Term::StructUpdate { .. } => "StructUpdate",
        Term::Record(_) => "Record",
        Term::RecordMember(_, _) => "RecordMember",
        Term::RecordUpdate { .. } => "RecordUpdate",
        Term::Constructor(_, _) => "Constructor",
        Term::MemberShift(_, _, _) => "MemberShift",
        Term::ArrayShift { .. } => "ArrayShift",
        Term::CopyAllocId { .. } => "CopyAllocId",
        Term::HasAllocId(_) => "HasAllocId",
        Term::SizeOf(_) => "SizeOf",
        Term::OffsetOf(_, _) => "OffsetOf",
        Term::Nil(_) => "Nil",
        Term::Cons(_, _) => "Cons",
        Term::Head(_) => "Head",
        Term::Tail(_) => "Tail",
        Term::Representable(_, _) => "Representable",
        Term::Good(_, _) => "Good",
        Term::Aligned { .. } => "Aligned",
        Term::WrapI(_, _) => "WrapI",
        Term::MapConst(_, _) => "MapConst",
        Term::MapSet(_, _, _) => "MapSet",
        Term::MapGet(_, _) => "MapGet",
        Term::MapDef(_, _) => "MapDef",
        Term::Apply(_, _) => "Apply",
        Term::Cast(_, _) => "Cast",
        Term::Let(_, _) => "Let",
        Term::Match(_, _) => "Match",
        Term::CnNone(_) => "CnNone",
        Term::CnSome(_) => "CnSome",
        Term::IsSome(_) => "IsSome",
        Term::GetOpt(_) => "GetOpt",
    }
}

fn const_name_of(c: &Const) -> &'static str {
    match c {
        Const::Z(_) => "Z",
        Const::Bits(_, _) => "Bits",
        Const::Q(_) => "Q",
        Const::MemByte { .. } => "MemByte",
        Const::Pointer { .. } => "Pointer",
        Const::AllocId(_) => "AllocId",
        Const::Bool(_) => "Bool",
        Const::Unit => "Unit",
        Const::Null => "Null",
        Const::CTypeConst(_) => "CTypeConst",
        Const::InputDefault(_) => "Default",
        Const::Unknown(_) => "Unknown",
    }
}

const ALL_TERM_NAMES: [&str; 41] = [
    "Const",
    "Sym",
    "Unop",
    "Binop",
    "Ite",
    "EachI",
    "Tuple",
    "NthTuple",
    "Struct",
    "StructMember",
    "StructUpdate",
    "Record",
    "RecordMember",
    "RecordUpdate",
    "Constructor",
    "MemberShift",
    "ArrayShift",
    "CopyAllocId",
    "HasAllocId",
    "SizeOf",
    "OffsetOf",
    "Nil",
    "Cons",
    "Head",
    "Tail",
    "Representable",
    "Good",
    "Aligned",
    "WrapI",
    "MapConst",
    "MapSet",
    "MapGet",
    "MapDef",
    "Apply",
    "Let",
    "Match",
    "Cast",
    "CnNone",
    "CnSome",
    "IsSome",
    "GetOpt",
];

const ALL_CONST_NAMES: [&str; 12] = [
    "Z",
    "Bits",
    "Q",
    "MemByte",
    "Pointer",
    "AllocId",
    "Bool",
    "Unit",
    "Null",
    "CTypeConst",
    "Default",
    "Unknown",
];

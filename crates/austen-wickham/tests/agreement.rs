//! The engine's headline contract: every tree Wickham accepts passes its
//! definition's validating walk under the same context, translates to a
//! seq, and reconstructs back to the identical tree — for every term shape
//! the walk interprets.

use std::sync::Arc;

use austen_lib::gen_dsl::choice::translate::MAX_CALL_DEPTH;
use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, GenDef, GenFailure, GenModule, GenTerm, Incoming, IndexTerm,
    IntegerBaseType, IntegerType, Label, LogicalConstraint, Scope, Sctype, Sign, Sym, Term,
    TreeProducer,
};
use austen_wickham::{DEFAULT_MAX_ATTEMPTS, SeededWickham};

mod common;

use common::heap;

fn seeded(
    def: GenDef,
    mut module: GenModule,
    incoming: impl Into<Incoming>,
    max_attempts: u32,
    seed: u64,
) -> TestWickham {
    let entry = def.name.clone();
    let root = GenTerm::call(entry.clone(), vec![], def.oarg.clone());
    if module.generator(&entry).is_none() {
        module.defs.push((entry, def));
    }
    let engine = SeededWickham::seeded(Arc::new(module), incoming, max_attempts, seed)
        .expect("valid test module");
    TestWickham { engine, root }
}

struct TestWickham {
    engine: SeededWickham,
    root: GenTerm,
}

impl TestWickham {
    fn produce(&mut self) -> Result<austen_lib::gen_dsl::ChoiceTree, GenFailure> {
        TreeProducer::produce(&mut self.engine, &self.root)
    }
}

fn s(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn it(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

fn u8t() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 8)
}

fn u8c(v: i128) -> IndexTerm {
    it(
        Term::Const(Const::Bits((Sign::Unsigned, 8), v.into())),
        u8t(),
    )
}

fn var(sym: &Sym, bt: BaseType) -> IndexTerm {
    it(Term::Sym(sym.clone()), bt)
}

fn binop(op: BinOp, l: IndexTerm, r: IndexTerm, bt: BaseType) -> IndexTerm {
    it(Term::Binop(op, Box::new(l), Box::new(r)), bt)
}

fn ret_unit() -> GenTerm {
    GenTerm::return_(it(Term::Const(Const::Unit), BaseType::Unit))
}

fn arb(label: u32, bt: BaseType) -> GenTerm {
    let drawn = s("recorded", 1_000_000 + u64::from(label));
    GenTerm::recorded_arbitrary_value(Label(label), drawn, bt)
}

fn def_of(name: Sym, body: GenTerm) -> GenDef {
    GenDef {
        filename: String::new(),
        recursive: false,
        spec: true,
        oarg: body.bt.clone(),
        name,
        iargs: vec![],
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body,
    }
}

/// Run 50 seeds; every accepted tree must validate, translate, and
/// reconstruct to itself, and at least one seed must accept.
fn battery(def: GenDef, ctx: GenModule) {
    let mut accepted = 0;
    for seed in 0..50 {
        let mut w = seeded(def.clone(), ctx.clone(), heap(), DEFAULT_MAX_ATTEMPTS, seed);
        match w.produce() {
            Ok(tree) => {
                accepted += 1;
                // Wickham checked writes against its heap region inline;
                // validation must be handed the same bounds to agree.
                def.validate_in(&ctx, Some(heap()), &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: validate: {e:?}"));
                let seq = def.translate_in(&ctx, &tree).unwrap();
                assert_eq!(
                    def.reconstruct_in(&ctx, &seq).unwrap(),
                    tree,
                    "seed {seed}: reconstruct round-trip"
                );
            }
            // Rejection sampling may run dry on hard-to-satisfy shapes.
            Err(GenFailure::RetriesExhausted { .. }) => {}
            Err(failure) => panic!("seed {seed}: structural failure {failure:?}"),
        }
    }
    assert!(accepted > 0, "no seed accepted for {:?}", def.name);
}

#[test]
fn scalar_chain_with_assert_agrees() {
    // let* x = arbitrary(u8); assert(x & 1 == 0); return ()
    let x = s("x", 0);
    let even = binop(
        BinOp::Eq,
        binop(BinOp::BwAnd, var(&x, u8t()), u8c(1), u8t()),
        u8c(0),
        BaseType::Bool,
    );
    let body = GenTerm::let_star(
        (x, arb(0, u8t())),
        GenTerm::assert(LogicalConstraint::T(even), ret_unit()),
    );
    battery(def_of(s("even", 9), body), GenModule::default());
}

#[test]
fn scope_term_agrees() {
    let body = GenTerm::scope(
        "inner",
        GenTerm::let_star((s("x", 0), arb(0, u8t())), ret_unit()),
    );
    battery(def_of(s("scoped", 9), body), GenModule::default());
}

#[test]
fn ite_on_drawn_bool_agrees() {
    let b = s("b", 0);
    let body = GenTerm::let_star(
        (b.clone(), arb(0, BaseType::Bool)),
        GenTerm::ite(
            var(&b, BaseType::Bool),
            GenTerm::let_star((s("x", 1), arb(1, u8t())), ret_unit()),
            ret_unit(),
        ),
    );
    battery(def_of(s("branchy", 9), body), GenModule::default());
}

#[test]
fn call_chain_with_args_agrees() {
    // g(n) draws y and asserts y <= n; the caller draws n and calls g.
    let g = s("g", 50);
    let n = s("n", 0);
    let y = s("y", 1);
    let le = binop(BinOp::Le, var(&y, u8t()), var(&n, u8t()), BaseType::Bool);
    let g_body = GenTerm::let_star(
        (y, arb(0, u8t())),
        GenTerm::assert(LogicalConstraint::T(le), ret_unit()),
    );
    let mut g_def = def_of(g.clone(), g_body);
    g_def.iargs = vec![(n.clone(), u8t())];

    let caller_body = GenTerm::let_star(
        (n.clone(), arb(0, u8t())),
        GenTerm::let_star(
            (
                s("r", 2),
                GenTerm::scope(
                    "g",
                    GenTerm::call(g.clone(), vec![var(&n, u8t())], BaseType::Unit),
                ),
            ),
            ret_unit(),
        ),
    );
    let ctx = GenModule::of_defs(vec![(g, g_def)]);
    battery(def_of(s("caller", 9), caller_body), ctx);
}

#[test]
fn map_with_drawn_bound_agrees() {
    let n = s("n", 0);
    let v = s("v", 1);
    let perm = binop(
        BinOp::And,
        binop(BinOp::Le, u8c(0), var(&v, u8t()), BaseType::Bool),
        binop(BinOp::Lt, var(&v, u8t()), var(&n, u8t()), BaseType::Bool),
        BaseType::Bool,
    );
    let body = GenTerm::let_star(
        (n.clone(), arb(0, u8t())),
        GenTerm::let_star(
            (
                s("m", 2),
                GenTerm::map(
                    (v.clone(), u8t(), perm),
                    GenTerm::scope(
                        var(&v, u8t()),
                        GenTerm::let_star((s("e", 3), arb(1, u8t())), ret_unit()),
                    ),
                ),
            ),
            ret_unit(),
        ),
    );
    battery(def_of(s("mappy", 9), body), GenModule::default());
}

#[test]
fn two_pointer_def_agrees() {
    let body = GenTerm::let_star(
        (s("p", 0), arb(0, BaseType::Loc(None))),
        GenTerm::let_star((s("q", 1), arb(1, BaseType::Loc(None))), ret_unit()),
    );
    battery(def_of(s("ptrs", 9), body), GenModule::default());
}

#[test]
fn asgn_def_agrees() {
    // let* p = arbitrary(Loc); asgn(p, int, 7); return () — every accepted
    // write was granted inline against the region, and the validating walk
    // grants it again under the same bounds.
    let p = s("p", 0);
    let body = GenTerm::let_star(
        (p.clone(), arb(0, BaseType::Loc(None))),
        GenTerm::asgn(
            var(&p, BaseType::Loc(None)),
            Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int)),
            u8c(7),
            ret_unit(),
        ),
    );
    battery(def_of(s("writer", 9), body), GenModule::default());
}

/// `list() = let* stop = arbitrary(bool); ite(stop, return, call list())`
/// — the coin-guarded recursive shape sized generation exists for.
fn list_def_and_ctx() -> (GenDef, GenModule) {
    let list = s("list", 60);
    let stop = s("stop", 0);
    let body = GenTerm::let_star(
        (stop.clone(), arb(0, BaseType::Bool)),
        GenTerm::ite(
            var(&stop, BaseType::Bool),
            GenTerm::scope("then", ret_unit()),
            GenTerm::scope(
                "else",
                GenTerm::let_star(
                    (
                        s("t", 1),
                        GenTerm::scope("list", GenTerm::call(list.clone(), vec![], BaseType::Unit)),
                    ),
                    ret_unit(),
                ),
            ),
        ),
    );
    let def = def_of(list.clone(), body);
    let ctx = GenModule::of_defs(vec![(list, def.clone())]);
    (def, ctx)
}

#[test]
fn coin_guarded_recursion_agrees() {
    let (def, ctx) = list_def_and_ctx();
    battery(def, ctx);
}

#[test]
fn coin_guarded_recursion_stays_within_call_depth() {
    let (def, ctx) = list_def_and_ctx();
    fn call_nesting(scope: &Scope) -> usize {
        scope
            .scopes
            .values()
            .map(|child| 1 + call_nesting(child))
            .max()
            .unwrap_or(0)
    }
    for seed in 0..50 {
        let mut w = seeded(def.clone(), ctx.clone(), heap(), DEFAULT_MAX_ATTEMPTS, seed);
        if let Ok(tree) = w.produce() {
            // Every nesting level is one explicit "else" scope plus one
            // explicit "list" scope around the call, so tree depth bounds
            // call depth from above.
            assert!(call_nesting(&tree.root) <= 2 * MAX_CALL_DEPTH);
        }
    }
}

#[test]
fn unconditionally_recursive_def_terminates() {
    // f() calls itself with no base case: no attempt can ever finish, and
    // the size budget (not a hang) is what says so.
    let f = s("f", 70);
    let body = GenTerm::let_star(
        (s("r", 0), GenTerm::call(f.clone(), vec![], BaseType::Unit)),
        ret_unit(),
    );
    let def = def_of(f.clone(), body);
    let ctx = GenModule::of_defs(vec![(f, def.clone())]);
    let mut w = seeded(def, ctx, heap(), 32, 5);
    assert_eq!(
        w.produce(),
        Err(GenFailure::RetriesExhausted { attempts: 32 })
    );
}

/// The campaign's generation deadline discards the *request*, and the tally
/// says so.
///
/// Wickham's counterpart to Bennet's: CN's `--input-timeout` bounds one
/// `cn_test_generator_F` call, which is one request's worth of generation
/// here. A rejection sampler rarely needs the bound — an attempt that walks
/// each term once is bounded by the term — but the flag is the campaign's,
/// so the engine honours it rather than accepting it and doing nothing.
///
/// Zero is the deterministic case: the walk cannot reach its first draw, so
/// the request reports exhausted retries and only the histogram distinguishes
/// that from a constraint no draw could satisfy.
#[test]
fn a_generation_deadline_discards_the_request_and_tallies_it() {
    let name = Sym {
        name: Some("gen".into()),
        num: 1,
    };
    let bt = BaseType::Bits(Sign::Unsigned, 8);
    let body = GenTerm::let_star(
        (
            Sym {
                name: Some("x".into()),
                num: 2,
            },
            GenTerm::recorded_arbitrary_value(
                Label(0),
                Sym {
                    name: Some("d".into()),
                    num: 3,
                },
                bt.clone(),
            ),
        ),
        GenTerm::return_(IndexTerm::sym(
            Sym {
                name: Some("x".into()),
                num: 2,
            },
            bt,
        )),
    );
    let def = def_of(name.clone(), body);
    let root = GenTerm::call(name.clone(), vec![], def.oarg.clone());
    let module = Arc::new(GenModule::of_defs(vec![(name, def)]));

    let mut unbounded = SeededWickham::seeded(Arc::clone(&module), heap(), 4, 0)
        .expect("valid test module")
        .with_generator_timeout(None);
    unbounded
        .produce(&root)
        .expect("an unconstrained draw succeeds");
    assert_eq!(
        unbounded
            .rejections()
            .get(austen_lib::gen_dsl::RejectReason::GeneratorTimeout),
        0,
        "no deadline, no discards"
    );

    let mut expired = SeededWickham::seeded(module, heap(), 4, 0)
        .expect("valid test module")
        .with_generator_timeout(Some(std::time::Duration::ZERO));
    assert_eq!(
        expired.produce(&root),
        Err(GenFailure::RetriesExhausted { attempts: 1 }),
        "only the first attempt ran"
    );
    assert_eq!(
        expired
            .rejections()
            .get(austen_lib::gen_dsl::RejectReason::GeneratorTimeout),
        1,
        "one timeout and no retries"
    );
}

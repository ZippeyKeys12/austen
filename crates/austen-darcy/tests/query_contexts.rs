//! Queries own their Z3 declarations and return only decoded domain values.
//! A second query may redefine the same logical symbol, while a caller's
//! existing Z3 expressions and model continue to mean what they did before.

mod common;

use austen_darcy::smt::{SmtError, names};
use austen_darcy::{DrawVar, Outcome, PathFact, SolverConfig, SymbolicPath, query};
use austen_lib::gen_dsl::{BaseType, BinOp, GenModule, IndexTerm, LogicalConstraint, Region, Term};
use common::{at, binop, bits_value, int, ite, named, rec_def, u8_, u8t};
use z3::ast::BV;
use z3::{Context, Model, RecFuncDecl, SatResult, Solver, Sort};

const HEAP: Region = Region {
    base: 0x1000,
    size: 0x1000,
};

/// `count(n) = if n <= 0 then base else count(n - 1) + 1`, sampled at 3.
/// Every fixture deliberately uses the same function and draw identities.
fn recursive_query(base: u64) -> (SymbolicPath, GenModule) {
    let function = named("count", 1);
    let argument = named("n", 2);
    let result = named("result", 3);
    let n = IndexTerm::sym(argument.clone(), u8_());
    let apply = |argument| at(Term::Apply(function.clone(), vec![argument]), u8_());
    let body = ite(
        binop(BinOp::Le, n.clone(), u8t(0)),
        u8t(i128::from(base)),
        binop(BinOp::Add, apply(binop(BinOp::Sub, n, u8t(1))), u8t(1)),
    );
    let path = SymbolicPath {
        draws: vec![DrawVar {
            sym: result.clone(),
            bt: u8_(),
            skew: 0,
        }],
        facts: vec![PathFact::Assertion(LogicalConstraint::T(binop(
            BinOp::Eq,
            IndexTerm::sym(result, u8_()),
            apply(u8t(3)),
        )))],
        ..SymbolicPath::default()
    };
    let module = GenModule {
        functions: vec![rec_def(&function, vec![(argument, u8_())], u8_(), body)],
        ..GenModule::default()
    };
    (path, module)
}

fn expected(base: u64) -> Outcome {
    Outcome::Model(vec![bits_value(base + 3)])
}

#[test]
fn sequential_queries_redefine_recursive_symbols_without_changing_prior_models() {
    let mut outcomes = Vec::new();
    for base in [10, 20, 1] {
        let (path, module) = recursive_query(base);
        outcomes.push(
            query::solve(&path, &module, HEAP, &SolverConfig::default())
                .expect("each recursive definition translates in its own query"),
        );
    }
    assert_eq!(outcomes, [expected(10), expected(20), expected(1)]);
}

/// The caller already owns a function with the exact name and signature the
/// query will use, with a different equation: `count(n) = 177`.
fn caller_values() -> (BV, Model) {
    let integer = Sort::bitvector(8);
    let function = RecFuncDecl::new(names::fn_name(&named("count", 1)), &[&integer], &integer);
    let argument = BV::new_const("caller_n", 8);
    function.add_def(&[&argument], &BV::from_u64(177, 8));
    let value = function.apply(&[&BV::from_u64(3, 8)]).as_bv().unwrap();
    let solver = Solver::new();
    solver.assert(value.eq(BV::from_u64(177, 8)));
    assert_eq!(solver.check(), SatResult::Sat);
    (value, solver.get_model().expect("the caller has a model"))
}

fn assert_caller_values(value: &BV, model: &Model) {
    // Combining an old expression with a freshly constructed one also checks
    // that the restored implicit context is usable, beyond pointer identity.
    let next = value.bvadd(BV::from_u64(1, 8));
    assert_eq!(model.eval(&next, true).unwrap().as_u64(), Some(178));
    let solver = Solver::new();
    solver.assert(value.eq(BV::from_u64(177, 8)).not());
    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn a_successful_query_restores_the_callers_context_and_values() {
    let caller = Context::thread_local();
    let (value, model) = caller_values();
    let (path, module) = recursive_query(10);
    let outcome = query::solve(&path, &module, HEAP, &SolverConfig::default())
        .expect("the query's recursive equation is independent of the caller's");

    assert_eq!(Context::thread_local(), caller);
    assert_eq!(outcome, expected(10));
    assert_caller_values(&value, &model);
}

#[test]
fn a_translation_error_restores_the_callers_context_and_values() {
    let caller = Context::thread_local();
    let (value, model) = caller_values();
    let (mut path, module) = recursive_query(10);
    // The first constraint installs the recursive declaration. The second
    // refuses a non-Boolean assertion through an ordinary typed error.
    path.facts
        .push(PathFact::Assertion(LogicalConstraint::T(int(1))));
    let error = query::solve(&path, &module, HEAP, &SolverConfig::default()).unwrap_err();

    assert_eq!(
        error,
        SmtError::TypeMismatch {
            expected: BaseType::Bool,
            actual: BaseType::Integer,
        }
    );
    assert_eq!(Context::thread_local(), caller);
    assert_caller_values(&value, &model);
}

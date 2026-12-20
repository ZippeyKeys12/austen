mod common;

use austen_darcy::query::{Outcome, solve};
use austen_darcy::smt::{ModelValue, SolverConfig};
use austen_darcy::{DrawVar, PathFact, SymbolicPath};
use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, FunctionBody, GenModule, IndexTerm, LogicalConstraint,
    LogicalFunctionDef, Region, Sym, Term,
};
use common::{at, binop, int, ite, let_, sym, var};

#[test]
fn an_unused_recursive_result_does_not_block_repair() {
    let recurse = sym(1);
    let key = sym(2);
    let depth = sym(3);
    let default_key = sym(4);
    let call = |name: &Sym, args| at(Term::Apply(name.clone(), args), BaseType::Integer);
    let next_depth = binop(BinOp::Sub, var(depth.num, BaseType::Integer), int(1));
    let left_key = binop(BinOp::Mul, int(2), var(key.num, BaseType::Integer));
    let right_key = binop(BinOp::Add, left_key.clone(), int(1));
    // This function always returns zero, but each path passes a different
    // symbolic key. An unguarded equation makes Z3 unwind the tree.
    let body = ite(
        IndexTerm::le(var(depth.num, BaseType::Integer), int(0)),
        int(0),
        binop(
            BinOp::Add,
            call(&recurse, vec![left_key, next_depth.clone()]),
            call(&recurse, vec![right_key, next_depth]),
        ),
    );
    let source_default = at(
        Term::Const(Const::InputDefault(BaseType::Integer)),
        BaseType::Integer,
    );
    let body_with_default = let_(7, source_default.clone(), body.clone());

    let guard = var(5, BaseType::Bool);
    let draw = var(6, BaseType::Bool);
    let repair = LogicalConstraint::T(draw.clone());
    let recursive = |actual_key| call(&recurse, vec![actual_key, int(8)]);
    let guarded = |result| {
        LogicalConstraint::T(binop(
            BinOp::Implies,
            guard.clone(),
            IndexTerm::eq(result, int(1)),
        ))
    };
    let ordinary_call = recursive(var(8, BaseType::Integer));
    let named = var(9, BaseType::Integer);
    let discarded = let_(10, ordinary_call.clone(), draw);

    // This integration test runs in its own process. Bound Z3's work without a
    // wall-clock deadline so these paths only need to repair their draw.
    z3::set_global_param("rlimit", "10000");
    for (scenario, body, constraints, pins) in [
        (
            "ordinary call behind the pin",
            body.clone(),
            vec![guarded(ordinary_call.clone()), repair.clone()],
            vec![IndexTerm::not_(guard.clone())],
        ),
        (
            "named call whose only use is behind the pin",
            body.clone(),
            vec![
                // Gather names map-element values outside the guard.
                LogicalConstraint::T(IndexTerm::eq(named.clone(), ordinary_call)),
                guarded(named),
                repair.clone(),
            ],
            vec![IndexTerm::not_(guard.clone())],
        ),
        (
            "unused logical let binding",
            body.clone(),
            vec![LogicalConstraint::T(discarded)],
            vec![],
        ),
        (
            "default in argument",
            body,
            vec![
                guarded(recursive(call(&default_key, vec![]))),
                repair.clone(),
            ],
            vec![IndexTerm::not_(guard.clone())],
        ),
        (
            "default in function body",
            body_with_default,
            vec![guarded(recursive(int(0))), repair],
            vec![IndexTerm::not_(guard.clone())],
        ),
    ] {
        let module = GenModule {
            functions: vec![
                (
                    recurse.clone(),
                    LogicalFunctionDef {
                        name: recurse.clone(),
                        args: vec![
                            (key.clone(), BaseType::Integer),
                            (depth.clone(), BaseType::Integer),
                        ],
                        return_bt: BaseType::Integer,
                        body: Some(FunctionBody::RecDef(body)),
                    },
                ),
                (
                    default_key.clone(),
                    LogicalFunctionDef {
                        name: default_key.clone(),
                        args: vec![],
                        return_bt: BaseType::Integer,
                        body: Some(FunctionBody::Def(source_default.clone())),
                    },
                ),
            ],
            ..GenModule::default()
        };
        let path = SymbolicPath {
            draws: vec![DrawVar {
                sym: sym(6),
                bt: BaseType::Bool,
                skew: 0,
            }],
            facts: constraints.into_iter().map(PathFact::Assertion).collect(),
            pins,
            ..SymbolicPath::default()
        };
        assert_eq!(
            solve(
                &path,
                &module,
                Region { base: 0, size: 0 },
                &SolverConfig::default(),
            ),
            Ok(Outcome::Model(vec![ModelValue::Bool(true)])),
            "{scenario}",
        );
    }
}

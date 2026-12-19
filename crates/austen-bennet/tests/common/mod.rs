//! The exhaustive Boolean fixture the pruning tests share: an enumerating
//! entropy stream, the accepted-tree set it produces through the real Bennet
//! producer, and the round trip every accepted tree makes across the retained
//! wire — validator, linearizer, reconstruction, and the checked parser.
//!
//! One copy rather than one per pruning pass: the round trip is the claim
//! that pruning preserved the *source* choices, and two authors of it can
//! drift on what "preserved" checks.

#![allow(dead_code)]

use std::sync::Arc;

use austen_bennet::Bennet;
use austen_lib::gen_dsl::{
    BaseType, BinOp, ChoiceTree, Env, GenFailure, GenModule, GenTerm, Incoming, IndexTerm,
    LogicalConstraint, ParseOutput, Region, Rewind, Rng, Sign, Sym, TapeParser, Term,
    TreeLinearizer, TreeProducer,
};
use austen_lib::spec::{ArgType, CType, Ensures, Field, FunctionSpec, Lat, SpecModule};

pub fn assertion(condition: IndexTerm, rest: GenTerm) -> GenTerm {
    GenTerm::assert(LogicalConstraint::T(condition), rest)
}

/// A recorded draw whose survival is what every test observes.
pub fn payload() -> GenTerm {
    GenTerm::arbitrary(BaseType::Bool)
}

pub fn heap() -> Region {
    Region {
        base: 0x10000,
        size: austen_lib::gen_dsl::DEFAULT_HEAP_BYTES,
    }
}

/// The integer types CN gives assignment-aware binders: both signs of its
/// four native widths.
pub fn native_integer_types() -> impl Iterator<Item = BaseType> {
    [Sign::Signed, Sign::Unsigned].into_iter().flat_map(|sign| {
        [8, 16, 32, 64]
            .into_iter()
            .map(move |width| BaseType::Bits(sign, width))
    })
}

/// One accepted tree across the retained wire: validated, linearized, and
/// re-read by the checked parser, whose candidate state is returned.
pub fn checked_output(
    module: &GenModule,
    root: &GenTerm,
    tree: &ChoiceTree,
    region: Region,
) -> ParseOutput {
    let incoming = Incoming::from(region);
    root.validate_with_incoming(module, &incoming, tree)
        .expect("the accepted tree passes all retained checks");
    let tape = TreeLinearizer::new(module, &incoming)
        .linearize(root, Env::new(), tree)
        .expect("the accepted tree linearizes");
    TapeParser::new(module, &incoming)
        .parse(root, Env::new(), &tape.0)
        .expect("checked parsing accepts the accepted tree")
}

/// All draws in these fixtures are Booleans. A word's top bit is exactly
/// what the real bounded sampler uses for that two-element domain. Enumerate
/// every stream up to a checked length, with retries disabled, so the result
/// is an exhaustive success set rather than a probabilistic seed sweep.
pub struct BooleanStream {
    pub mask: u64,
    pub cursor: usize,
    pub bits: usize,
    /// Whether the producer draws a fallback size first; a root call carrying
    /// its own size literal does not.
    pub fallback_size: bool,
}

impl Rng for BooleanStream {
    fn next_u64(&mut self) -> u64 {
        let position = self.cursor;
        self.cursor += 1;
        if self.fallback_size && position == 0 {
            return 0;
        }
        let position = position - usize::from(self.fallback_size);
        // One per-input default seed precedes producer draw entropy.
        if position == 0 {
            return 0;
        }
        let position = position - 1;
        assert!(
            position < self.bits,
            "Boolean enumeration bound was too small"
        );
        ((self.mask >> position) & 1) << 63
    }
}

impl Rewind for BooleanStream {
    type Mark = usize;

    fn save(&self) -> Self::Mark {
        self.cursor
    }

    fn restore(&mut self, mark: Self::Mark) {
        self.cursor = mark;
    }
}

/// Every distinct tree the producer accepts for `root` over `production`,
/// each proven to still cross the retained `wire` under `wire_root`.
pub fn accepted_trees(
    production: &Arc<GenModule>,
    root: &GenTerm,
    wire: &GenModule,
    wire_root: &GenTerm,
    bits: usize,
    fallback_size: bool,
) -> Vec<ChoiceTree> {
    let incoming = Incoming::from(heap());
    let mut accepted = Vec::new();
    for mask in 0..1 << bits {
        let rng = BooleanStream {
            mask,
            cursor: 0,
            bits,
            fallback_size,
        };
        let mut engine = Bennet::new(Arc::clone(production), heap(), 1, rng)
            .expect("valid Boolean module")
            .with_max_size(1)
            .with_max_backtracks(0);
        let tree = match engine.produce(root) {
            Ok(tree) => tree,
            Err(GenFailure::RetriesExhausted { attempts: 1 }) => continue,
            Err(error) => panic!("structural failure in Boolean fixture: {error:?}"),
        };
        if accepted.contains(&tree) {
            continue;
        }
        wire_root
            .validate_in(wire, Some(heap()), &tree)
            .expect("every accepted production tree validates against source wire");
        let tape = TreeLinearizer::new(wire, &incoming)
            .linearize(wire_root, Env::new(), &tree)
            .expect("source paths still locate every recorded choice");
        assert_eq!(
            wire_root.reconstruct_in(wire, tape.as_bytes()).unwrap(),
            tree,
            "linearization preserves the complete source choice tree"
        );
        TapeParser::new(wire, &incoming)
            .parse(wire_root, Env::new(), tape.as_bytes())
            .expect("the checked parser accepts the original constraints");
        accepted.push(tree);
    }
    accepted
}

/// One three-parameter Boolean specification — `p || q`, `!p || r`, `!q` —
/// whose complete front-end conversion both pruning passes are measured on.
pub fn boolean_spec() -> SpecModule {
    let named = |name: &str, num| Sym {
        name: Some(name.into()),
        num,
    };
    let variable = |name, num| IndexTerm::sym(named(name, num), BaseType::Bool);
    let or = |left, right| IndexTerm {
        term: Term::Binop(BinOp::Or, Box::new(left), Box::new(right)),
        bt: BaseType::Bool,
    };
    let (p, q, r) = (variable("p", 0), variable("q", 1), variable("r", 2));
    let mut constraints = Lat::I(());
    for condition in [
        or(p.clone(), q.clone()),
        or(IndexTerm::not_(p), r),
        IndexTerm::not_(q),
    ]
    .into_iter()
    .rev()
    {
        constraints = Lat::Constraint(LogicalConstraint::T(condition), Box::new(constraints));
    }
    let mut internal = ArgType::L(constraints);
    for (name, num) in [("p", 0), ("q", 1), ("r", 2)].into_iter().rev() {
        internal = ArgType::Computational((named(name, num), BaseType::Bool), Box::new(internal));
    }
    SpecModule {
        next_sym: Some(100),
        functions: vec![FunctionSpec {
            generator: None,
            linkage: Default::default(),
            name: "booleans".into(),
            params: ["p", "q", "r"]
                .into_iter()
                .map(|name| Field {
                    name: name.into(),
                    ty: CType::Bool,
                })
                .collect(),
            ret: CType::Void,
            internal: Some(internal),
            ensures: Ensures::assert_true(named("return", 3)),
        }],
        ..SpecModule::default()
    }
}

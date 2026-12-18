use std::cell::RefCell;

use austen_harness::oracle::{
    Access, CandidateState, CandidateWrite, GlobalPointerAuthority, MaterializedAllocation,
    MemoryAccessError, MemoryRegion, MemoryView, ObjectState, OwnershipExtent, PostFailure,
    PostState, PostVerdict, PreFailure, PreVerdict, PreconditionCheck, RegionKind, TrackedObject,
    check_postcondition, check_precondition, check_precondition_with_allocations,
};
use austen_lib::spec::{
    ArgType, BaseType, BinOp, CType, Clause, Const, Ensures, Field, FunctionBody, FunctionSpec, Id,
    IndexTerm, Init, IntegerBaseType, IntegerType, Lat, LogicalConstraint, LogicalFunctionDef,
    PointerOrigin, PredicateDef, Request, RequestName, Scalar, Sctype, Sign, SpecModule, Sym,
    SymMap, Term, TypeDef, Value,
};

/// The `(address, bytes)` pairs a model memory saw written back.
type WriteLog = Vec<(u64, Vec<u8>)>;

struct ModelMemory {
    base: u64,
    bytes: Vec<u8>,
    reads: RefCell<Vec<(u64, u64)>>,
    writes_back: RefCell<WriteLog>,
    foreign_writes_back: RefCell<WriteLog>,
}

struct FaultingMemory;

#[test]
fn input_defaults_are_shared_by_requires_ensures_and_nested_logical_calls() {
    let x = sym("x", 10_001);
    let ret = sym("ret", 10_002);
    let logical = sym("default_value", 10_003);
    let inner = sym("nested_default", 10_004);
    let ty = u32_bt();
    let default = IndexTerm {
        term: Term::Const(Const::InputDefault(ty.clone())),
        bt: ty.clone(),
    };
    let call = IndexTerm {
        term: Term::Apply(logical.clone(), vec![]),
        bt: ty.clone(),
    };
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "defaulted".into(),
        params: vec![Field {
            name: "x".into(),
            ty: CType::Int {
                bits: 32,
                signed: false,
            },
        }],
        ret: CType::Int {
            bits: 32,
            signed: false,
        },
        internal: Some(ArgType::Computational(
            (x.clone(), ty.clone()),
            Box::new(ArgType::L(Lat::Constraint(
                LogicalConstraint::T(IndexTerm::eq(var(&x, ty.clone()), call.clone())),
                Box::new(Lat::I(())),
            ))),
        )),
        ensures: Ensures {
            var: (ret.clone(), ty.clone()),
            body: Lat::Constraint(
                LogicalConstraint::T(IndexTerm::eq(var(&ret, ty.clone()), call)),
                Box::new(Lat::I(())),
            ),
        },
    };
    let module = SpecModule {
        logical_functions: vec![
            LogicalFunctionDef {
                name: logical,
                args: vec![],
                return_bt: ty.clone(),
                body: Some(FunctionBody::Def(IndexTerm {
                    term: Term::Apply(inner.clone(), vec![]),
                    bt: ty.clone(),
                })),
            },
            LogicalFunctionDef {
                name: inner,
                args: vec![],
                return_bt: ty.clone(),
                body: Some(FunctionBody::Def(default)),
            },
        ],
        ..SpecModule::default()
    };
    let bindings: SymMap<Value> = [(
        x,
        Value::Scalar(Scalar::bits(Sign::Unsigned, 32, 37).unwrap()),
    )]
    .into_iter()
    .collect();
    let mut defaults = austen_lib::spec::DefaultChoices::new();
    defaults.insert(austen_lib::spec::DefaultChoice::new(ty, 37).unwrap());
    assert_eq!(
        check_precondition(
            &module,
            &function,
            CandidateState::new(bindings.clone(), vec![], &[], &FaultingMemory)
                .with_defaults(defaults.clone())
        ),
        PreVerdict::Passed
    );
    assert!(matches!(
        check_precondition(
            &module,
            &function,
            CandidateState::new(bindings, vec![], &[], &FaultingMemory),
        ),
        PreVerdict::Unsupported(_)
    ));
    assert_eq!(
        check_postcondition(
            &module,
            &function,
            PostState::new(SymMap::new(), 37, &[], &FaultingMemory).with_defaults(defaults.clone())
        ),
        PostVerdict::Passed
    );
    assert!(matches!(
        check_postcondition(
            &module,
            &function,
            PostState::new(SymMap::new(), 38, &[], &FaultingMemory).with_defaults(defaults)
        ),
        PostVerdict::Failed(_)
    ));
    assert!(matches!(
        check_postcondition(
            &module,
            &function,
            PostState::new(SymMap::new(), 37, &[], &FaultingMemory)
        ),
        PostVerdict::Unsupported(_)
    ));
}

#[test]
fn mathematical_integer_defaults_are_exact_in_both_oracle_phases() {
    let huge = num_bigint::BigInt::from(1u8) << 200usize;
    for expected in [huge.clone(), -huge] {
        let default = IndexTerm {
            term: Term::Const(Const::InputDefault(BaseType::Integer)),
            bt: BaseType::Integer,
        };
        let condition = LogicalConstraint::T(IndexTerm::eq(
            default,
            IndexTerm::num_lit(expected.clone(), &BaseType::Integer).unwrap(),
        ));
        let mut function = base_function(ArgType::L(Lat::Constraint(
            condition.clone(),
            Box::new(Lat::I(())),
        )));
        function.ensures.body = Lat::Constraint(condition, Box::new(Lat::I(())));
        let module = SpecModule::default();
        let mut defaults = austen_lib::spec::DefaultChoices::new();
        defaults.insert(austen_lib::spec::DefaultChoice::integer(expected.clone()).unwrap());
        let serialized = serde_json::to_vec(&defaults).unwrap();
        let defaults: austen_lib::spec::DefaultChoices =
            serde_json::from_slice(&serialized).unwrap();
        assert_eq!(
            check_precondition(
                &module,
                &function,
                CandidateState::new(SymMap::new(), vec![], &[], &FaultingMemory)
                    .with_defaults(defaults.clone()),
            ),
            PreVerdict::Passed,
        );
        assert_eq!(
            check_postcondition(
                &module,
                &function,
                PostState::new(SymMap::new(), 0, &[], &FaultingMemory).with_defaults(defaults),
            ),
            PostVerdict::Passed,
        );
        let mut wrong = austen_lib::spec::DefaultChoices::new();
        wrong.insert(austen_lib::spec::DefaultChoice::integer(expected + 1).unwrap());
        assert!(matches!(
            check_precondition(
                &module,
                &function,
                CandidateState::new(SymMap::new(), vec![], &[], &FaultingMemory)
                    .with_defaults(wrong.clone()),
            ),
            PreVerdict::Failed(_),
        ));
        assert!(matches!(
            check_postcondition(
                &module,
                &function,
                PostState::new(SymMap::new(), 0, &[], &FaultingMemory).with_defaults(wrong),
            ),
            PostVerdict::Failed(_),
        ));
    }
}

impl MemoryView for FaultingMemory {
    fn read_into(
        &self,
        _addr: u64,
        _size: u64,
        _out: &mut Vec<u8>,
    ) -> Result<(), MemoryAccessError> {
        Err(MemoryAccessError::new("memory is no longer readable"))
    }
}

impl ModelMemory {
    fn zeroed(base: u64, size: usize) -> Self {
        Self::containing(base, vec![0; size])
    }

    fn containing(base: u64, bytes: Vec<u8>) -> Self {
        Self {
            base,
            bytes,
            reads: RefCell::new(Vec::new()),
            writes_back: RefCell::new(Vec::new()),
            foreign_writes_back: RefCell::new(Vec::new()),
        }
    }
}

impl MemoryView for ModelMemory {
    fn read_into(&self, addr: u64, size: u64, out: &mut Vec<u8>) -> Result<(), MemoryAccessError> {
        self.reads.borrow_mut().push((addr, size));
        let start = usize::try_from(addr - self.base)
            .map_err(|_| MemoryAccessError::new("address is below model memory"))?;
        let end =
            start
                .checked_add(usize::try_from(size).map_err(|_| {
                    MemoryAccessError::new("model memory access does not fit usize")
                })?)
                .ok_or_else(|| MemoryAccessError::new("model memory access wraps"))?;
        let bytes = self
            .bytes
            .get(start..end)
            .ok_or_else(|| MemoryAccessError::new("model memory access is out of range"))?;
        out.clear();
        out.extend_from_slice(bytes);
        Ok(())
    }

    fn write_back(&self, addr: u64, bytes: &[u8]) -> Result<(), MemoryAccessError> {
        self.writes_back.borrow_mut().push((addr, bytes.to_vec()));
        Ok(())
    }

    // The model is already fault-free, so the probe is the same read; a
    // separate write-back log keeps the raw and foreign channels observable.
    fn read_foreign(
        &self,
        addr: u64,
        size: u64,
        out: &mut Vec<u8>,
    ) -> Result<(), MemoryAccessError> {
        self.read_into(addr, size, out)
    }

    fn write_back_foreign(&self, addr: u64, bytes: &[u8]) -> Result<(), MemoryAccessError> {
        self.foreign_writes_back
            .borrow_mut()
            .push((addr, bytes.to_vec()));
        Ok(())
    }
}

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn i32_bt() -> BaseType {
    BaseType::Bits(Sign::Signed, 32)
}

fn u32_bt() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

/// An initialised `Owned<ct>` request at `pointer`.
fn owned(ct: Sctype, pointer: IndexTerm) -> Request {
    Request::P {
        name: RequestName::Owned(ct, Init::Init),
        pointer,
        iargs: vec![],
    }
}

/// An initialised `Owned<int>` request at `pointer`.
fn owned_i32(pointer: IndexTerm) -> Request {
    owned(i32_ct(), pointer)
}

fn i32_ct() -> Sctype {
    Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int))
}

fn var(name: &Sym, bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Sym(name.clone()),
        bt,
    }
}

fn int(value: i128) -> IndexTerm {
    IndexTerm {
        term: Term::Const(Const::Bits((Sign::Signed, 32), value.into())),
        bt: i32_bt(),
    }
}

fn base_function(internal: ArgType<()>) -> FunctionSpec {
    FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: Some(internal),
        ensures: Ensures::assert_true(sym("return", 0)),
    }
}

fn shifted_i32(pointer: &Sym, elements: i128) -> IndexTerm {
    let mut shifted =
        IndexTerm::array_shift_cast(var(pointer, BaseType::Loc(None)), i32_ct(), int(elements));
    shifted.bt = BaseType::Loc(Some(Box::new(i32_ct())));
    shifted
}

fn split_i32_owned_function(second_offset: i128) -> (FunctionSpec, Sym) {
    let pointer = sym("p", 145);
    let first = sym("first", 146);
    let second = sym("second", 147);
    let post = sym("post", 148);
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                first,
                (owned_i32(var(&pointer, BaseType::Loc(None))), i32_bt()),
            ),
            Box::new(Lat::Resource(
                (
                    second,
                    (owned_i32(shifted_i32(&pointer, second_offset)), i32_bt()),
                ),
                Box::new(Lat::I(())),
            )),
        ))),
    );
    (
        FunctionSpec {
            generator: None,
            linkage: Default::default(),
            name: "split_i32".into(),
            params: vec![],
            ret: CType::Void,
            internal: Some(internal),
            ensures: Ensures {
                var: (sym("return", 149), BaseType::Unit),
                body: Lat::Resource(
                    (
                        post,
                        (owned_i32(shifted_i32(&pointer, second_offset)), i32_bt()),
                    ),
                    Box::new(Lat::I(())),
                ),
            },
        },
        pointer,
    )
}

fn named_int_predicate(name: Sym) -> PredicateDef {
    let formal_pointer = sym("predicate_pointer", 20);
    let read = sym("read", 21);
    PredicateDef {
        name,
        pointer: formal_pointer.clone(),
        iargs: vec![],
        oarg: i32_bt(),
        clauses: Some(vec![Clause {
            guard: IndexTerm {
                term: Term::Const(Const::Bool(true)),
                bt: BaseType::Bool,
            },
            packing_ft: Lat::Resource(
                (
                    read.clone(),
                    (
                        Request::P {
                            name: RequestName::Owned(i32_ct(), Init::Init),
                            pointer: var(&formal_pointer, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        i32_bt(),
                    ),
                ),
                Box::new(Lat::I(var(&read, i32_bt()))),
            ),
        }]),
    }
}

#[test]
fn named_predicate_reads_the_virtual_pre_state() {
    let pointer = sym("p", 1);
    let result = sym("result", 2);
    let predicate_name = sym("IntAt", 10);
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                result.clone(),
                (
                    Request::P {
                        name: RequestName::PName(predicate_name.clone()),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let module = SpecModule {
        predicates: vec![named_int_predicate(predicate_name)],
        ..SpecModule::default()
    };
    let function = base_function(internal);
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x10_000)));
    bindings.insert(
        result.clone(),
        Value::Scalar(Scalar::Bits(Sign::Signed, 32, 42.into())),
    );
    let memory = ModelMemory::zeroed(0x10_000, 32);
    let regions = [MemoryRegion::heap(0x10_000, 32)];
    let passed = CandidateState::new(
        bindings.clone(),
        vec![CandidateWrite {
            addr: 0x10_000,
            bytes: 42i32.to_le_bytes().to_vec(),
        }],
        &regions,
        &memory,
    );
    assert_eq!(
        check_precondition(&module, &function, passed),
        PreVerdict::Passed
    );

    bindings.insert(
        result.clone(),
        Value::Scalar(Scalar::Bits(Sign::Signed, 32, 41.into())),
    );
    let mismatched = CandidateState::new(
        bindings,
        vec![CandidateWrite {
            addr: 0x10_000,
            bytes: 42i32.to_le_bytes().to_vec(),
        }],
        &regions,
        &memory,
    );
    assert_eq!(
        check_precondition(&module, &function, mismatched),
        PreVerdict::Failed(PreFailure::ResourceValueMismatch {
            step: 0,
            symbol: result,
        })
    );
}

#[test]
fn quantified_owned_requests_validate_every_element_and_write() {
    let pointer = sym("p", 1);
    let index = sym("i", 2);
    let values = sym("values", 3);
    let index_term = var(&index, i32_bt());
    let permission = IndexTerm {
        term: Term::Binop(
            BinOp::And,
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Le, Box::new(int(0)), Box::new(index_term.clone())),
                bt: BaseType::Bool,
            }),
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Lt, Box::new(index_term), Box::new(int(2))),
                bt: BaseType::Bool,
            }),
        ),
        bt: BaseType::Bool,
    };
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                values.clone(),
                (
                    Request::Q {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        q: (index, i32_bt()),
                        step: i32_ct(),
                        permission,
                        iargs: vec![],
                    },
                    BaseType::Map(Box::new(i32_bt()), Box::new(i32_bt())),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let function = base_function(internal);
    let entries = vec![
        (0, Value::Scalar(Scalar::Bits(Sign::Signed, 32, 4.into()))),
        (1, Value::Scalar(Scalar::Bits(Sign::Signed, 32, 9.into()))),
    ];
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x20_000)));
    bindings.insert(
        values,
        Value::Map {
            entries,
            default: None,
        },
    );
    let memory = ModelMemory::zeroed(0x20_000, 32);
    let regions = [MemoryRegion::heap(0x20_000, 32)];
    let allocation_roots = [0x20_000];
    let state = CandidateState::new(
        bindings,
        vec![
            CandidateWrite {
                addr: 0x20_000,
                bytes: 4i32.to_le_bytes().to_vec(),
            },
            CandidateWrite {
                addr: 0x20_004,
                bytes: 9i32.to_le_bytes().to_vec(),
            },
        ],
        &regions,
        &memory,
    )
    .with_allocation_roots(&allocation_roots);
    let checked = check_precondition_with_allocations(&SpecModule::default(), &function, state);
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [MaterializedAllocation {
            base: 0x20_000,
            size: 8,
        }],
        "a quantified array is one freeable allocation, not two element bases"
    );
    assert_eq!(
        checked.heap_claims,
        [
            OwnershipExtent {
                base: 0x20_000,
                size: 4,
            },
            OwnershipExtent {
                base: 0x20_004,
                size: 4,
            },
        ]
    );
}

#[test]
fn computed_heap_interior_is_not_a_synthetic_allocation_root() {
    let pointer = sym("p", 145);
    let byte = sym("byte", 146);
    let shifted = shifted_i32(&pointer, 1);
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                byte,
                (
                    Request::P {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: shifted,
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let function = base_function(internal);
    let base = 0x21_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer.clone(), Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base, 16);
    let regions = [MemoryRegion::heap(base, 16)];
    let roots = [base];
    let state = CandidateState::new(
        bindings,
        vec![CandidateWrite {
            addr: base + 4,
            bytes: 0x5a_i32.to_le_bytes().to_vec(),
        }],
        &regions,
        &memory,
    )
    .with_allocation_roots(&roots);

    let checked = check_precondition_with_allocations(&SpecModule::default(), &function, state);
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert!(
        checked.allocations.is_empty(),
        "heap authority survives pointer arithmetic, but allocation-root provenance must not"
    );
    assert_eq!(
        checked.heap_claims,
        [OwnershipExtent {
            base: base + 4,
            size: 4,
        }]
    );
}

#[test]
fn adjacent_member_claims_form_one_allocation_and_freed_tail_cannot_be_retaken() {
    let (function, pointer) = split_i32_owned_function(1);
    let base = 0x22_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base, 8);
    let regions = [MemoryRegion::heap(base, 8)];
    let roots = [base];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings.clone(), Vec::new(), &regions, &memory)
            .with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [MaterializedAllocation { base, size: 8 }],
        "sequential field ownership describes the whole drawn allocation"
    );
    let released = checked
        .allocations
        .iter()
        .map(|allocation| allocation.tracked().released())
        .collect::<Vec<_>>();
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory).with_objects(&released),
        ),
        PostVerdict::Failed(PostFailure::FreedTake { step: 0 }),
        "mmap bytes in the second field must not survive a logical free"
    );
}

#[test]
fn an_adjacent_claim_with_its_own_drawn_root_stays_a_separate_allocation() {
    let pointer = sym("p", 160);
    let adjacent = sym("q", 161);
    let first = sym("first", 162);
    let second = sym("second", 163);
    let function = base_function(ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::Computational(
            (adjacent.clone(), BaseType::Loc(None)),
            Box::new(ArgType::L(Lat::Resource(
                (
                    first,
                    (owned_i32(var(&pointer, BaseType::Loc(None))), i32_bt()),
                ),
                Box::new(Lat::Resource(
                    (
                        second,
                        (owned_i32(var(&adjacent, BaseType::Loc(None))), i32_bt()),
                    ),
                    Box::new(Lat::I(())),
                )),
            ))),
        )),
    ));
    let base = 0x23_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer.clone(), Value::Scalar(Scalar::heap_pointer(base)));
    bindings.insert(adjacent, Value::Scalar(Scalar::heap_pointer(base + 4)));
    let memory = ModelMemory::zeroed(base, 8);
    let regions = [MemoryRegion::heap(base, 8)];
    let roots = [base, base + 4];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [
            MaterializedAllocation { base, size: 4 },
            MaterializedAllocation {
                base: base + 4,
                size: 4,
            },
        ],
        "a second materialized root is an allocation boundary"
    );

    let (function, pointer) = split_i32_owned_function(1);
    let unused_interior = [base, base + 2];
    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(
            {
                let mut bindings = SymMap::new();
                bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
                bindings
            },
            Vec::new(),
            &regions,
            &memory,
        )
        .with_allocation_roots(&unused_interior),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [MaterializedAllocation { base, size: 8 }],
        "an unused drawn alias inside a claim is not an allocation boundary"
    );
}

#[test]
fn a_root_derived_claim_across_the_next_root_withholds_the_prefix() {
    let pointer = sym("p", 184);
    let boundary = sym("q", 185);
    let first = sym("first", 186);
    let second = sym("second", 187);
    let after = sym("after", 188);
    let function = base_function(ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::Computational(
            (boundary.clone(), BaseType::Loc(None)),
            Box::new(ArgType::L(Lat::Resource(
                (
                    first,
                    (owned_i32(var(&pointer, BaseType::Loc(None))), i32_bt()),
                ),
                Box::new(Lat::Resource(
                    (
                        second,
                        (owned_i32(var(&boundary, BaseType::Loc(None))), i32_bt()),
                    ),
                    Box::new(Lat::Resource(
                        (after, (owned_i32(shifted_i32(&pointer, 2)), i32_bt())),
                        Box::new(Lat::I(())),
                    )),
                )),
            ))),
        )),
    ));
    let base = 0x23_100;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    bindings.insert(boundary, Value::Scalar(Scalar::heap_pointer(base + 4)));
    let memory = ModelMemory::zeroed(base, 12);
    let regions = [MemoryRegion::heap(base, 12)];
    let roots = [base, base + 4];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [MaterializedAllocation {
            base: base + 4,
            size: 4,
        }],
        "a p-derived tail beyond q makes p ambiguous rather than publishing its prefix"
    );
}

#[test]
fn a_gap_before_an_unrooted_claim_withholds_the_candidate_allocation() {
    let (function, pointer) = split_i32_owned_function(2);
    let base = 0x24_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base, 12);
    let regions = [MemoryRegion::heap(base, 12)];
    let roots = [base];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert!(
        checked.allocations.is_empty(),
        "publishing only the prefix would let the postcondition retake a possibly freed tail"
    );
    assert_eq!(
        checked.heap_claims,
        [
            OwnershipExtent { base, size: 4 },
            OwnershipExtent {
                base: base + 8,
                size: 4,
            },
        ]
    );
}

#[test]
fn direct_claims_before_a_root_do_not_make_the_interior_tail_freeable() {
    for offset in [-1, -2] {
        let (function, pointer) = split_i32_owned_function(offset);
        let base = 0x25_000;
        let bytes_before = u64::try_from(-offset).unwrap() * 4;
        let mut bindings = SymMap::new();
        bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
        let memory = ModelMemory::zeroed(base - bytes_before, (bytes_before + 4) as usize);
        let regions = [MemoryRegion::heap(base - bytes_before, bytes_before + 4)];
        let roots = [base];

        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(bindings, Vec::new(), &regions, &memory)
                .with_allocation_roots(&roots),
        );
        assert_eq!(checked.verdict, PreVerdict::Passed);
        assert!(
            checked.allocations.is_empty(),
            "Owned(p + {offset} * 4); Owned(p) makes p an interior tail even across padding"
        );
    }
}

#[test]
fn a_lower_claim_from_an_independent_root_does_not_poison_a_later_allocation() {
    let lower_root = sym("q", 164);
    let root = sym("p", 165);
    let lower_value = sym("lower_value", 166);
    let root_value = sym("root_value", 167);
    let function = base_function(ArgType::Computational(
        (lower_root.clone(), BaseType::Loc(None)),
        Box::new(ArgType::Computational(
            (root.clone(), BaseType::Loc(None)),
            Box::new(ArgType::L(Lat::Resource(
                (
                    lower_value,
                    (owned_i32(shifted_i32(&lower_root, -2)), i32_bt()),
                ),
                Box::new(Lat::Resource(
                    (
                        root_value,
                        (owned_i32(var(&root, BaseType::Loc(None))), i32_bt()),
                    ),
                    Box::new(Lat::I(())),
                )),
            ))),
        )),
    ));
    let lower_base = 0x25_100;
    let base = 0x25_200;
    let mut bindings = SymMap::new();
    bindings.insert(lower_root, Value::Scalar(Scalar::heap_pointer(lower_base)));
    bindings.insert(root, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(lower_base - 8, (base - lower_base + 12) as usize);
    let regions = [MemoryRegion::heap(lower_base - 8, base - lower_base + 12)];
    let roots = [lower_base, base];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [MaterializedAllocation { base, size: 4 }],
        "an ambiguous q-derived prefix cannot couple an unrelated p allocation by address order"
    );
}

#[test]
fn a_define_alias_preserves_the_root_of_a_negative_pointer_shift() {
    let pointer = sym("p", 168);
    let alias = sym("before_p", 169);
    let before = sym("before", 170);
    let at = sym("at", 171);
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Define(
            (alias.clone(), shifted_i32(&pointer, -2)),
            Box::new(Lat::Resource(
                (
                    before,
                    (owned_i32(var(&alias, BaseType::Loc(None))), i32_bt()),
                ),
                Box::new(Lat::Resource(
                    (
                        at,
                        (owned_i32(var(&pointer, BaseType::Loc(None))), i32_bt()),
                    ),
                    Box::new(Lat::I(())),
                )),
            )),
        ))),
    );
    let base = 0x25_300;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base - 8, 12);
    let regions = [MemoryRegion::heap(base - 8, 12)];
    let roots = [base];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &base_function(internal),
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert!(
        checked.allocations.is_empty(),
        "Define must not erase that p-8 came from the source-drawn p root"
    );
}

#[test]
fn a_quantified_range_beginning_before_its_root_is_not_freeable() {
    let pointer = sym("p", 150);
    let index = sym("i", 151);
    let values = sym("values", 152);
    let index_term = var(&index, i32_bt());
    let permission = IndexTerm {
        term: Term::Binop(
            BinOp::And,
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Le, Box::new(int(-1)), Box::new(index_term.clone())),
                bt: BaseType::Bool,
            }),
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Lt, Box::new(index_term), Box::new(int(1))),
                bt: BaseType::Bool,
            }),
        ),
        bt: BaseType::Bool,
    };
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                values,
                (
                    Request::Q {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        q: (index, i32_bt()),
                        step: i32_ct(),
                        permission,
                        iargs: vec![],
                    },
                    BaseType::Map(Box::new(i32_bt()), Box::new(i32_bt())),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let function = base_function(internal);
    let base = 0x26_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base - 4, 8);
    let regions = [MemoryRegion::heap(base - 4, 8)];
    let roots = [base];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert!(
        checked.allocations.is_empty(),
        "the index-zero claim must not hide the same Q request's negative prefix"
    );
}

#[test]
fn a_predicate_with_ownership_before_its_pointer_does_not_publish_the_tail() {
    let pointer = sym("p", 153);
    let predicate_name = sym("BeforeAndAt", 154);
    let formal = sym("predicate_pointer", 155);
    let before = sym("before", 156);
    let at = sym("at", 157);
    let result = sym("result", 158);
    let predicate = PredicateDef {
        name: predicate_name.clone(),
        pointer: formal.clone(),
        iargs: vec![],
        oarg: BaseType::Unit,
        clauses: Some(vec![Clause {
            guard: IndexTerm {
                term: Term::Const(Const::Bool(true)),
                bt: BaseType::Bool,
            },
            packing_ft: Lat::Resource(
                (before, (owned_i32(shifted_i32(&formal, -1)), i32_bt())),
                Box::new(Lat::Resource(
                    (at, (owned_i32(var(&formal, BaseType::Loc(None))), i32_bt())),
                    Box::new(Lat::I(IndexTerm::unit())),
                )),
            ),
        }]),
    };
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                result,
                (
                    Request::P {
                        name: RequestName::PName(predicate_name),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    BaseType::Unit,
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let module = SpecModule {
        predicates: vec![predicate],
        ..SpecModule::default()
    };
    let function = base_function(internal);
    let base = 0x27_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base - 4, 8);
    let regions = [MemoryRegion::heap(base - 4, 8)];
    let roots = [base];

    let checked = check_precondition_with_allocations(
        &module,
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert!(
        checked.allocations.is_empty(),
        "nested predicate ownership before p makes p an interior pointer"
    );
}

#[test]
fn a_quantified_predicate_does_not_conflate_an_independent_lower_child_root() {
    let parent = sym("parent", 172);
    let child = sym("child", 173);
    let predicate_name = sym("ParentAndChild", 174);
    let formal_parent = sym("predicate_parent", 175);
    let formal_child = sym("predicate_child", 176);
    let parent_value = sym("parent_value", 177);
    let child_value = sym("child_value", 178);
    let result = sym("result", 179);
    let index = sym("i", 189);
    let predicate = PredicateDef {
        name: predicate_name.clone(),
        pointer: formal_parent.clone(),
        iargs: vec![(formal_child.clone(), BaseType::Loc(None))],
        oarg: BaseType::Unit,
        clauses: Some(vec![Clause {
            guard: IndexTerm {
                term: Term::Const(Const::Bool(true)),
                bt: BaseType::Bool,
            },
            packing_ft: Lat::Resource(
                (
                    parent_value,
                    (
                        owned_i32(var(&formal_parent, BaseType::Loc(None))),
                        i32_bt(),
                    ),
                ),
                Box::new(Lat::Resource(
                    (
                        child_value,
                        (owned_i32(var(&formal_child, BaseType::Loc(None))), i32_bt()),
                    ),
                    Box::new(Lat::I(IndexTerm::unit())),
                )),
            ),
        }]),
    };
    let index_term = var(&index, i32_bt());
    let permission = IndexTerm {
        term: Term::Binop(
            BinOp::And,
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Le, Box::new(int(0)), Box::new(index_term.clone())),
                bt: BaseType::Bool,
            }),
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Lt, Box::new(index_term), Box::new(int(1))),
                bt: BaseType::Bool,
            }),
        ),
        bt: BaseType::Bool,
    };
    let internal = ArgType::Computational(
        (parent.clone(), BaseType::Loc(None)),
        Box::new(ArgType::Computational(
            (child.clone(), BaseType::Loc(None)),
            Box::new(ArgType::L(Lat::Resource(
                (
                    result,
                    (
                        Request::Q {
                            name: RequestName::PName(predicate_name),
                            pointer: var(&parent, BaseType::Loc(None)),
                            q: (index, i32_bt()),
                            step: i32_ct(),
                            permission,
                            iargs: vec![var(&child, BaseType::Loc(None))],
                        },
                        BaseType::Map(Box::new(i32_bt()), Box::new(BaseType::Unit)),
                    ),
                ),
                Box::new(Lat::I(())),
            ))),
        )),
    );
    let module = SpecModule {
        predicates: vec![predicate],
        ..SpecModule::default()
    };
    let child_base = 0x27_100;
    let parent_base = 0x27_200;
    let mut bindings = SymMap::new();
    bindings.insert(parent, Value::Scalar(Scalar::heap_pointer(parent_base)));
    bindings.insert(child, Value::Scalar(Scalar::heap_pointer(child_base)));
    let memory = ModelMemory::zeroed(child_base, (parent_base - child_base + 4) as usize);
    let regions = [MemoryRegion::heap(child_base, parent_base - child_base + 4)];
    let roots = [child_base, parent_base];

    let checked = check_precondition_with_allocations(
        &module,
        &base_function(internal),
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [
            MaterializedAllocation {
                base: child_base,
                size: 4,
            },
            MaterializedAllocation {
                base: parent_base,
                size: 4,
            },
        ],
        "a quantified predicate's lower child is not a negative member of its parent"
    );
}

#[test]
fn a_decoded_child_pointer_selects_its_own_root_not_the_parent_resource() {
    let parent = sym("parent", 180);
    let tag = sym("Node", 181);
    let decoded = sym("decoded", 182);
    let child_value = sym("child_value", 183);
    let child_member = Id("child".into());
    let parent_ct = Sctype::Struct(tag.clone());
    let parent_bt = BaseType::Struct(tag.clone());
    let child_pointer = IndexTerm {
        term: Term::StructMember(
            Box::new(var(&decoded, parent_bt.clone())),
            child_member.clone(),
        ),
        bt: BaseType::Loc(Some(Box::new(i32_ct()))),
    };
    let internal = ArgType::Computational(
        (parent.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                decoded,
                (
                    owned(parent_ct, var(&parent, BaseType::Loc(None))),
                    parent_bt,
                ),
            ),
            Box::new(Lat::Resource(
                (child_value, (owned(i32_ct(), child_pointer), i32_bt())),
                Box::new(Lat::I(())),
            )),
        ))),
    );
    let module = SpecModule {
        types: vec![TypeDef {
            name: "Node".into(),
            tag: Some(tag),
            fields: vec![Field {
                name: child_member.0.to_string(),
                ty: CType::Pointer {
                    pointee: Box::new(CType::Int {
                        bits: 32,
                        signed: true,
                    }),
                },
            }],
        }],
        ..SpecModule::default()
    };
    let child_base = 0x27_300_u64;
    let parent_base = 0x27_400_u64;
    let mut bytes = vec![0; (parent_base - child_base + 8) as usize];
    let parent_offset = (parent_base - child_base) as usize;
    bytes[parent_offset..parent_offset + 8].copy_from_slice(&child_base.to_le_bytes());
    let memory = ModelMemory::containing(child_base, bytes);
    let regions = [MemoryRegion::heap(child_base, parent_base - child_base + 8)];
    let roots = [child_base, parent_base];
    let mut bindings = SymMap::new();
    bindings.insert(parent, Value::Scalar(Scalar::heap_pointer(parent_base)));

    let checked = check_precondition_with_allocations(
        &module,
        &base_function(internal),
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [
            MaterializedAllocation {
                base: child_base,
                size: 4,
            },
            MaterializedAllocation {
                base: parent_base,
                size: 8,
            },
        ],
        "selecting a decoded child leaf must not inherit every root in its parent aggregate"
    );
}

#[derive(Clone, Copy, Debug)]
enum PointerProjection {
    Direct,
    Record,
    RecordUpdate,
    Struct,
    LogicalIdentity,
    Map,
}

const PROJECTION_BASE: u64 = 0x27_500;

fn computed_projection_allocations(
    projection: PointerProjection,
    independent_sibling: bool,
) -> Vec<MaterializedAllocation> {
    let pointer = sym("p", 190);
    let sibling = sym("q", 191);
    let aggregate = sym("aggregate", 192);
    let pointer_bt = BaseType::Loc(Some(Box::new(i32_ct())));
    let shifted = shifted_i32(&pointer, 1);
    let sibling_term = var(&sibling, pointer_bt.clone());
    let mut module = SpecModule::default();
    let (definition, selected) = match projection {
        PointerProjection::Direct => (None, shifted),
        PointerProjection::Record
        | PointerProjection::RecordUpdate
        | PointerProjection::LogicalIdentity => {
            let selected_member = Id("selected".into());
            let sibling_member = Id("sibling".into());
            let aggregate_bt = BaseType::Record(vec![
                (selected_member.clone(), pointer_bt.clone()),
                (sibling_member.clone(), pointer_bt.clone()),
            ]);
            let initial_selected = if matches!(projection, PointerProjection::RecordUpdate) {
                sibling_term.clone()
            } else {
                shifted.clone()
            };
            let mut definition = IndexTerm {
                term: Term::Record(vec![
                    (selected_member.clone(), initial_selected),
                    (sibling_member, sibling_term),
                ]),
                bt: aggregate_bt.clone(),
            };
            if matches!(projection, PointerProjection::RecordUpdate) {
                definition = IndexTerm {
                    term: Term::RecordUpdate {
                        target: Box::new(definition),
                        member: selected_member.clone(),
                        value: Box::new(shifted),
                    },
                    bt: aggregate_bt.clone(),
                };
            } else if matches!(projection, PointerProjection::LogicalIdentity) {
                let identity = sym("identity", 196);
                let formal = sym("identity_argument", 197);
                module.logical_functions.push(LogicalFunctionDef {
                    name: identity.clone(),
                    args: vec![(formal.clone(), aggregate_bt.clone())],
                    return_bt: aggregate_bt.clone(),
                    body: Some(FunctionBody::Def(var(&formal, aggregate_bt.clone()))),
                });
                definition = IndexTerm {
                    term: Term::Apply(identity, vec![definition]),
                    bt: aggregate_bt.clone(),
                };
            }
            let selected = IndexTerm {
                term: Term::RecordMember(Box::new(var(&aggregate, aggregate_bt)), selected_member),
                bt: pointer_bt.clone(),
            };
            (Some(definition), selected)
        }
        PointerProjection::Struct => {
            let tag = sym("PointerPair", 196);
            let selected_member = Id("selected".into());
            let sibling_member = Id("sibling".into());
            let aggregate_bt = BaseType::Struct(tag.clone());
            let field_type = CType::Pointer {
                pointee: Box::new(CType::Int {
                    bits: 32,
                    signed: true,
                }),
            };
            module.types.push(TypeDef {
                name: "PointerPair".into(),
                tag: Some(tag.clone()),
                fields: vec![
                    Field {
                        name: selected_member.0.to_string(),
                        ty: field_type.clone(),
                    },
                    Field {
                        name: sibling_member.0.to_string(),
                        ty: field_type,
                    },
                ],
            });
            let definition = IndexTerm {
                term: Term::Struct(
                    tag,
                    vec![
                        (selected_member.clone(), shifted),
                        (sibling_member, sibling_term),
                    ],
                ),
                bt: aggregate_bt.clone(),
            };
            let selected = IndexTerm {
                term: Term::StructMember(Box::new(var(&aggregate, aggregate_bt)), selected_member),
                bt: pointer_bt.clone(),
            };
            (Some(definition), selected)
        }
        PointerProjection::Map => {
            let aggregate_bt = BaseType::Map(Box::new(i32_bt()), Box::new(pointer_bt.clone()));
            let default = IndexTerm {
                term: Term::MapConst(i32_bt(), Box::new(sibling_term)),
                bt: aggregate_bt.clone(),
            };
            let definition = IndexTerm {
                term: Term::MapSet(Box::new(default), Box::new(int(0)), Box::new(shifted)),
                bt: aggregate_bt.clone(),
            };
            let selected = IndexTerm {
                term: Term::MapGet(Box::new(var(&aggregate, aggregate_bt)), Box::new(int(0))),
                bt: pointer_bt.clone(),
            };
            (Some(definition), selected)
        }
    };
    let mut body = Lat::I(());
    if independent_sibling {
        body = Lat::Resource(
            (
                sym("sibling_value", 195),
                (owned_i32(var(&sibling, pointer_bt.clone())), i32_bt()),
            ),
            Box::new(body),
        );
    }
    body = Lat::Resource(
        (sym("tail", 194), (owned_i32(selected), i32_bt())),
        Box::new(body),
    );
    body = Lat::Resource(
        (
            sym("head", 193),
            (owned_i32(var(&pointer, pointer_bt.clone())), i32_bt()),
        ),
        Box::new(body),
    );
    if let Some(definition) = definition {
        body = Lat::Define((aggregate, definition), Box::new(body));
    }
    let function = base_function(ArgType::Computational(
        (pointer.clone(), pointer_bt.clone()),
        Box::new(ArgType::Computational(
            (sibling.clone(), pointer_bt),
            Box::new(ArgType::L(body)),
        )),
    ));
    let sibling_base = PROJECTION_BASE + if independent_sibling { 16 } else { 4 };
    let memory = ModelMemory::zeroed(PROJECTION_BASE, 32);
    let regions = [MemoryRegion::heap(PROJECTION_BASE, 32)];
    let roots = [PROJECTION_BASE, sibling_base];
    let mut bindings = SymMap::new();
    bindings.insert(
        pointer,
        Value::Scalar(Scalar::heap_pointer(PROJECTION_BASE)),
    );
    bindings.insert(sibling, Value::Scalar(Scalar::heap_pointer(sibling_base)));
    let checked = check_precondition_with_allocations(
        &module,
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed, "{projection:?}");
    checked.allocations
}

#[test]
fn a_computed_projection_preserves_an_independent_sibling_allocation() {
    for projection in [
        PointerProjection::Direct,
        PointerProjection::Record,
        PointerProjection::RecordUpdate,
        PointerProjection::Struct,
        PointerProjection::LogicalIdentity,
        PointerProjection::Map,
    ] {
        assert_eq!(
            computed_projection_allocations(projection, true),
            [
                MaterializedAllocation {
                    base: PROJECTION_BASE,
                    size: 8,
                },
                MaterializedAllocation {
                    base: PROJECTION_BASE + 16,
                    size: 4,
                },
            ],
            "{projection:?}: selecting p's tail must not make it related to the sibling q"
        );
    }
}

#[test]
fn a_computed_projection_matching_another_root_still_withholds_the_prefix() {
    for projection in [
        PointerProjection::Direct,
        PointerProjection::Record,
        PointerProjection::RecordUpdate,
        PointerProjection::Struct,
        PointerProjection::LogicalIdentity,
        PointerProjection::Map,
    ] {
        assert_eq!(
            computed_projection_allocations(projection, false),
            [MaterializedAllocation {
                base: PROJECTION_BASE + 4,
                size: 4,
            }],
            "{projection:?}: selecting a p-derived tail equal to q must retain its p dependency"
        );
    }
}

#[test]
fn allocation_grouping_never_crosses_adjacent_heap_regions() {
    let (function, pointer) = split_i32_owned_function(1);
    let base = 0x28_000;
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(base)));
    let memory = ModelMemory::zeroed(base, 8);
    let regions = [MemoryRegion::heap(base, 4), MemoryRegion::heap(base + 4, 4)];
    let roots = [base];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.allocations,
        [MaterializedAllocation { base, size: 4 }],
        "physical adjacency does not merge distinct authorized heap objects"
    );
}

#[test]
fn an_unsigned_quantifier_accepts_its_type_implied_zero_lower_bound() {
    let pointer = sym("p", 25);
    let index = sym("i", 26);
    let values = sym("values", 27);
    let permission = IndexTerm {
        term: Term::Binop(
            BinOp::Lt,
            Box::new(var(&index, u32_bt())),
            Box::new(IndexTerm {
                term: Term::Const(Const::Bits((Sign::Unsigned, 32), 2.into())),
                bt: u32_bt(),
            }),
        ),
        bt: BaseType::Bool,
    };
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                values.clone(),
                (
                    Request::Q {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        q: (index, u32_bt()),
                        step: i32_ct(),
                        permission,
                        iargs: vec![],
                    },
                    BaseType::Map(Box::new(u32_bt()), Box::new(i32_bt())),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x24_000)));
    bindings.insert(
        values,
        Value::Map {
            entries: vec![
                (0, Value::Scalar(Scalar::Bits(Sign::Signed, 32, 3.into()))),
                (1, Value::Scalar(Scalar::Bits(Sign::Signed, 32, 5.into()))),
            ],
            default: None,
        },
    );
    let memory = ModelMemory::zeroed(0x24_000, 8);
    let regions = [MemoryRegion::heap(0x24_000, 8)];
    let state = CandidateState::new(
        bindings,
        vec![
            CandidateWrite {
                addr: 0x24_000,
                bytes: 3i32.to_le_bytes().to_vec(),
            },
            CandidateWrite {
                addr: 0x24_004,
                bytes: 5i32.to_le_bytes().to_vec(),
            },
        ],
        &regions,
        &memory,
    );
    assert_eq!(
        check_precondition(&SpecModule::default(), &base_function(internal), state),
        PreVerdict::Passed
    );
}

#[test]
fn a_quantified_take_over_an_inverted_range_binds_the_empty_map() {
    // memcpy.pass's precondition shape: `each (i32 j; 0 <= j && j < n)`
    // with `n` a drawn i32 — negative about half the time, so the empty
    // domain is the common case rather than a corner. It must pass with
    // no memory claimed, binding the empty map; the prior-binding
    // agreement check is what pins the bound value, since a non-empty
    // prior must be a mismatch rather than a pass.
    let pointer = sym("p", 70);
    let count = sym("n", 71);
    let index = sym("j", 72);
    let values = sym("values", 73);
    let index_term = var(&index, i32_bt());
    let permission = IndexTerm {
        term: Term::Binop(
            BinOp::And,
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Le, Box::new(int(0)), Box::new(index_term.clone())),
                bt: BaseType::Bool,
            }),
            Box::new(IndexTerm {
                term: Term::Binop(
                    BinOp::Lt,
                    Box::new(index_term),
                    Box::new(var(&count, i32_bt())),
                ),
                bt: BaseType::Bool,
            }),
        ),
        bt: BaseType::Bool,
    };
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::Computational(
            (count.clone(), i32_bt()),
            Box::new(ArgType::L(Lat::Resource(
                (
                    values.clone(),
                    (
                        Request::Q {
                            name: RequestName::Owned(i32_ct(), Init::Init),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            q: (index, i32_bt()),
                            step: i32_ct(),
                            permission,
                            iargs: vec![],
                        },
                        BaseType::Map(Box::new(i32_bt()), Box::new(i32_bt())),
                    ),
                ),
                Box::new(Lat::I(())),
            ))),
        )),
    );
    let function = base_function(internal);
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x28_000)));
    bindings.insert(
        count,
        Value::Scalar(Scalar::Bits(Sign::Signed, 32, (-1).into())),
    );
    bindings.insert(
        values.clone(),
        Value::Map {
            entries: vec![],
            default: None,
        },
    );
    let memory = ModelMemory::zeroed(0x28_000, 8);
    let regions = [MemoryRegion::heap(0x28_000, 8)];
    let state = CandidateState::new(bindings.clone(), vec![], &regions, &memory);
    assert_eq!(
        check_precondition(&SpecModule::default(), &function, state),
        PreVerdict::Passed
    );

    bindings.insert(
        values.clone(),
        Value::Map {
            entries: vec![(0, Value::Scalar(Scalar::Bits(Sign::Signed, 32, 1.into())))],
            default: None,
        },
    );
    let disagreeing = CandidateState::new(bindings, vec![], &regions, &memory);
    assert_eq!(
        check_precondition(&SpecModule::default(), &function, disagreeing),
        PreVerdict::Failed(PreFailure::ResourceValueMismatch {
            step: 0,
            symbol: values,
        })
    );
}

#[test]
fn an_explicit_trivial_ensures_is_the_true_postcondition() {
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures::assert_true(sym("return", 0)),
    };

    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(SymMap::new(), 0, &[], &FaultingMemory),
        ),
        PostVerdict::Passed
    );
}

#[test]
fn quantified_post_resources_probe_every_live_element() {
    let pointer = sym("p", 30);
    let index = sym("i", 31);
    let values = sym("values", 32);
    let ret = sym("return", 33);
    let index_term = var(&index, i32_bt());
    let permission = IndexTerm {
        term: Term::Binop(
            BinOp::And,
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Le, Box::new(int(0)), Box::new(index_term.clone())),
                bt: BaseType::Bool,
            }),
            Box::new(IndexTerm {
                term: Term::Binop(BinOp::Lt, Box::new(index_term), Box::new(int(2))),
                bt: BaseType::Bool,
            }),
        ),
        bt: BaseType::Bool,
    };
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (ret, BaseType::Unit),
            body: Lat::Resource(
                (
                    values,
                    (
                        Request::Q {
                            name: RequestName::Owned(i32_ct(), Init::Init),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            q: (index, i32_bt()),
                            step: i32_ct(),
                            permission,
                            iargs: vec![],
                        },
                        BaseType::Map(Box::new(i32_bt()), Box::new(i32_bt())),
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        },
    };
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&4i32.to_le_bytes());
    bytes.extend_from_slice(&9i32.to_le_bytes());
    let memory = ModelMemory::containing(0x28_000, bytes);
    let regions = [MemoryRegion::heap(0x28_000, 8)];
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x28_000)));

    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings.clone(), 0, &regions, &memory),
        ),
        PostVerdict::Passed
    );
    assert_eq!(
        *memory.writes_back.borrow(),
        vec![
            (0x28_000, 4i32.to_le_bytes().to_vec()),
            (0x28_004, 9i32.to_le_bytes().to_vec()),
        ]
    );
    let claims = [OwnershipExtent {
        base: 0x28_000,
        size: 8,
    }];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory)
                .with_heap_claims(&claims)
                .with_leak_check(true),
        ),
        PostVerdict::Passed,
        "both quantified element takes consume the complete claim"
    );
}

#[test]
fn post_owned_reads_and_probes_the_live_object() {
    let pointer = sym("p", 1);
    let read = sym("read", 2);
    let ret = sym("return", 3);
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Int {
            bits: 32,
            signed: true,
        },
        internal: None,
        ensures: Ensures {
            var: (ret, i32_bt()),
            body: Lat::Resource(
                (
                    read.clone(),
                    (
                        Request::P {
                            name: RequestName::Owned(i32_ct(), Init::Init),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        i32_bt(),
                    ),
                ),
                Box::new(Lat::Constraint(
                    LogicalConstraint::T(IndexTerm {
                        term: Term::Binop(
                            BinOp::Eq,
                            Box::new(var(&read, i32_bt())),
                            Box::new(int(7)),
                        ),
                        bt: BaseType::Bool,
                    }),
                    Box::new(Lat::I(())),
                )),
            ),
        },
    };
    let memory = ModelMemory::containing(0x30_000, 7i32.to_le_bytes().to_vec());
    let regions = [MemoryRegion::heap(0x30_000, 4)];
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x30_000)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory),
        ),
        PostVerdict::Passed
    );
    assert_eq!(
        *memory.writes_back.borrow(),
        vec![(0x30_000, 7i32.to_le_bytes().to_vec())]
    );
}

#[test]
fn overlapping_post_resources_remain_target_attributable() {
    let pointer = sym("p", 1);
    let a = sym("a", 2);
    let b = sym("b", 3);
    let ret = sym("return", 4);
    let take = |binder, rest| {
        Lat::Resource(
            (
                binder,
                (
                    Request::P {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(rest),
        )
    };
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Int {
            bits: 32,
            signed: true,
        },
        internal: None,
        ensures: Ensures {
            var: (ret, i32_bt()),
            body: take(a, take(b, Lat::I(()))),
        },
    };
    let memory = ModelMemory::containing(0x40_000, 1i32.to_le_bytes().to_vec());
    let regions = [MemoryRegion::heap(0x40_000, 4)];
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x40_000)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory),
        ),
        PostVerdict::Failed(PostFailure::OverlappingTake { step: 1 })
    );
}

fn one_owned_post(pointer: Sym) -> FunctionSpec {
    one_owned_post_with_init(pointer, Init::Init)
}

fn uninitialized_post_takes(pointers: &[Sym]) -> FunctionSpec {
    let mut body = Lat::I(());
    for (index, pointer) in pointers.iter().enumerate().rev() {
        body = Lat::Resource(
            (
                sym("uninitialized", 5_000 + index as u64),
                (
                    Request::P {
                        name: RequestName::Owned(i32_ct(), Init::Uninit),
                        pointer: var(pointer, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(body),
        );
    }
    FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (sym("return", 5_100), BaseType::Unit),
            body,
        },
    }
}

#[test]
fn strict_ownership_reports_every_residual_interval_in_address_order() {
    let pointers = [sym("a", 4_001), sym("b", 4_002), sym("c", 4_003)];
    let function = uninitialized_post_takes(&pointers);
    let bindings = SymMap::from([
        (
            pointers[0].clone(),
            Value::Scalar(Scalar::heap_pointer(0x5004)),
        ),
        (
            pointers[1].clone(),
            Value::Scalar(Scalar::heap_pointer(0x6004)),
        ),
        (pointers[2].clone(), Value::Scalar(Scalar::pointer(0x8000))),
    ]);
    let memory = ModelMemory::zeroed(0x5000, 0x2004);
    let regions = [MemoryRegion::heap(0x5000, 0x2004)];
    let heap_claims = [
        OwnershipExtent {
            base: 0x6000,
            size: 12,
        },
        OwnershipExtent {
            base: 0x7000,
            size: 4,
        },
        OwnershipExtent {
            base: 0x5000,
            size: 8,
        },
    ];
    let objects = [
        MaterializedAllocation {
            base: 0x7000,
            size: 4,
        }
        .tracked()
        .released(),
        TrackedObject::owned_allocation(0x8000, 8),
        TrackedObject::allocation(0x9000, 4),
        TrackedObject::owned_allocation(0xa000, 0),
    ];

    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings.clone(), 0, &regions, &memory)
                .with_objects(&objects)
                .with_heap_claims(&heap_claims),
        ),
        PostVerdict::Passed,
        "default mode does not claim knowledge of target releases"
    );
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory)
                .with_objects(&objects)
                .with_heap_claims(&heap_claims)
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::LeakedOwnership {
            intervals: vec![
                OwnershipExtent {
                    base: 0x5000,
                    size: 4,
                },
                OwnershipExtent {
                    base: 0x6000,
                    size: 4,
                },
                OwnershipExtent {
                    base: 0x6008,
                    size: 4,
                },
                OwnershipExtent {
                    base: 0x8004,
                    size: 4,
                },
            ],
        })
    );
}

#[test]
fn strict_ownership_accepts_split_and_complete_post_takes() {
    let pointers = [sym("a", 4_011), sym("b", 4_012), sym("c", 4_013)];
    let function = uninitialized_post_takes(&pointers);
    let bindings = SymMap::from([
        (
            pointers[0].clone(),
            Value::Scalar(Scalar::heap_pointer(0x5000)),
        ),
        (
            pointers[1].clone(),
            Value::Scalar(Scalar::heap_pointer(0x5004)),
        ),
        (pointers[2].clone(), Value::Scalar(Scalar::pointer(0x8000))),
    ]);
    let memory = ModelMemory::zeroed(0x5000, 8);
    let regions = [MemoryRegion::heap(0x5000, 8)];
    let heap_claims = [
        OwnershipExtent {
            base: 0x5000,
            size: 4,
        },
        OwnershipExtent {
            base: 0x5004,
            size: 4,
        },
    ];
    let objects = [TrackedObject::owned_allocation(0x8000, 4)];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory)
                .with_objects(&objects)
                .with_heap_claims(&heap_claims)
                .with_leak_check(true),
        ),
        PostVerdict::Passed
    );
}

#[test]
fn strict_ownership_checks_trivial_ensures_and_ignores_zero_size_objects() {
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures::assert_true(sym("return", 4_020)),
    };
    let heap_claims = [
        OwnershipExtent {
            base: 0x6000,
            size: 4,
        },
        OwnershipExtent {
            base: 0x5000,
            size: 4,
        },
        OwnershipExtent {
            base: 0x9000,
            size: 0,
        },
    ];
    let objects = [
        MaterializedAllocation {
            base: 0x5000,
            size: 4,
        }
        .tracked()
        .released(),
        TrackedObject::owned_allocation(0x7000, 4),
        TrackedObject::owned_allocation(0x8000, 0),
    ];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(SymMap::new(), 0, &[], &FaultingMemory)
                .with_heap_claims(&heap_claims)
                .with_objects(&objects)
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::LeakedOwnership {
            intervals: vec![
                OwnershipExtent {
                    base: 0x6000,
                    size: 4,
                },
                OwnershipExtent {
                    base: 0x7000,
                    size: 4,
                },
            ],
        })
    );
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(SymMap::new(), 0, &[], &FaultingMemory)
                .with_heap_claims(&heap_claims[..1])
                .with_objects(&objects[..1])
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::LeakedOwnership {
            intervals: vec![heap_claims[0]],
        })
    );
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(SymMap::new(), 0, &[], &FaultingMemory)
                .with_heap_claims(&heap_claims[1..])
                .with_objects(&objects[..1])
                .with_leak_check(true),
        ),
        PostVerdict::Passed,
        "an observed synthetic release discharges its exact pre-owned bytes"
    );
}

#[test]
fn strict_ownership_coalesces_adjacent_claims_and_rechecks_reused_addresses() {
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures::assert_true(sym("return", 4_021)),
    };
    let adjacent = [
        OwnershipExtent {
            base: 0x5004,
            size: 4,
        },
        OwnershipExtent {
            base: 0x5000,
            size: 4,
        },
    ];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(SymMap::new(), 0, &[], &FaultingMemory)
                .with_heap_claims(&adjacent)
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::LeakedOwnership {
            intervals: vec![OwnershipExtent {
                base: 0x5000,
                size: 8,
            }],
        })
    );

    let objects = [
        TrackedObject::owned_allocation(0x6000, 8).released(),
        TrackedObject::owned_allocation(0x6004, 4),
    ];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(SymMap::new(), 0, &[], &FaultingMemory)
                .with_objects(&objects)
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::LeakedOwnership {
            intervals: vec![OwnershipExtent {
                base: 0x6004,
                size: 4,
            }],
        }),
        "a current held allocation remains owned at a released address"
    );
}

#[test]
fn strict_ownership_preserves_earlier_failures_ahead_of_leak_checks() {
    let pointer = sym("p", 4_030);
    let function = one_owned_post(pointer.clone());
    let heap_claims = [OwnershipExtent {
        base: 0x5000,
        size: 4,
    }];
    let null = SymMap::from([(pointer.clone(), Value::Scalar(Scalar::pointer(0)))]);
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(null, 0, &[], &FaultingMemory)
                .with_heap_claims(&heap_claims)
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::NullTake { step: 0 })
    );
    let foreign = SymMap::from([(pointer, Value::Scalar(Scalar::pointer(0x9000)))]);
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(foreign, 0, &[], &FaultingMemory)
                .with_heap_claims(&heap_claims)
                .with_leak_check(true),
        ),
        PostVerdict::Failed(PostFailure::UnauthorizedTake { step: 0 })
    );
}

#[test]
fn strict_ownership_subtracts_predicate_takes() {
    let pointer = sym("p", 4_040);
    let predicate_name = sym("IntAt", 4_041);
    let module = SpecModule {
        predicates: vec![named_int_predicate(predicate_name.clone())],
        ..SpecModule::default()
    };
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (sym("return", 4_042), BaseType::Unit),
            body: Lat::Resource(
                (
                    sym("result", 4_043),
                    (
                        Request::P {
                            name: RequestName::PName(predicate_name),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        i32_bt(),
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        },
    };
    let base = 0x50_000;
    let bindings = SymMap::from([(pointer, Value::Scalar(Scalar::heap_pointer(base)))]);
    let memory = ModelMemory::zeroed(base, 4);
    let regions = [MemoryRegion::heap(base, 4)];
    let claims = [OwnershipExtent { base, size: 4 }];
    assert_eq!(
        check_postcondition(
            &module,
            &function,
            PostState::new(bindings, 0, &regions, &memory)
                .with_heap_claims(&claims)
                .with_leak_check(true),
        ),
        PostVerdict::Passed
    );
}

fn one_owned_post_with_init(pointer: Sym, init: Init) -> FunctionSpec {
    one_owned_post_at(var(&pointer, BaseType::Loc(None)), i32_ct(), init)
}

/// The verdict a bounds case expects: passed, or an out-of-bounds take at `step`.
fn bounds_verdict(valid: bool, step: usize) -> PostVerdict {
    if valid {
        PostVerdict::Passed
    } else {
        PostVerdict::Failed(PostFailure::OutOfBoundsTake { step })
    }
}

/// Make `function` return an `int *` bound to `returned` in its postcondition.
fn returns_i32_pointer(function: &mut FunctionSpec, returned: &Sym) {
    function.ret = CType::Pointer {
        pointee: Box::new(CType::Int {
            bits: 32,
            signed: true,
        }),
    };
    function.ensures.var = (returned.clone(), BaseType::Loc(None));
}

fn one_owned_post_at(pointer: IndexTerm, ct: Sctype, init: Init) -> FunctionSpec {
    let read = sym("read", 90);
    let ret = sym("return", 91);
    let expected = ct.to_base_type().unwrap();
    FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Int {
            bits: 32,
            signed: true,
        },
        internal: None,
        ensures: Ensures {
            var: (ret, i32_bt()),
            body: Lat::Resource(
                (
                    read,
                    (
                        Request::P {
                            name: RequestName::Owned(ct, init),
                            pointer,
                            iargs: vec![],
                        },
                        expected,
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        },
    }
}

#[test]
fn null_post_takes_are_structured_failures() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::containing(0x50_000, 1i32.to_le_bytes().to_vec());
    let regions = [MemoryRegion::heap(0x50_000, 4)];

    let mut null = SymMap::new();
    null.insert(pointer, Value::Scalar(Scalar::heap_pointer(0)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(null, 0, &regions, &memory),
        ),
        PostVerdict::Failed(PostFailure::NullTake { step: 0 })
    );
}

// A post-state extent no region authorizes — a callee-allocated pointee — is
// probed, not failed: authority decides how the bytes are reached, never
// whether handing them back was a violation.
#[test]
fn a_foreign_post_take_over_live_memory_is_probed_not_failed() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::containing(0x50_000, vec![1, 2, 3, 4, 5, 6, 7, 8]);
    let regions = [MemoryRegion::heap(0x50_000, 4)];

    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::pointer(0x50_004)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory),
        ),
        PostVerdict::Passed
    );
    assert_eq!(
        *memory.foreign_writes_back.borrow(),
        vec![(0x50_004, vec![5, 6, 7, 8])]
    );
    assert!(memory.writes_back.borrow().is_empty());
}

#[test]
fn ownership_check_rejects_foreign_and_bounds_only_takes_without_probing() {
    let pointer = sym("p", 80);
    let memory = ModelMemory::zeroed(0x50_000, 16);
    for init in [Init::Init, Init::Uninit] {
        let function = one_owned_post_with_init(pointer.clone(), init);
        for objects in [vec![], vec![TrackedObject::allocation(0x50_004, 4)]] {
            let bindings =
                SymMap::from([(pointer.clone(), Value::Scalar(Scalar::pointer(0x50_004)))]);
            assert_eq!(
                check_postcondition(
                    &SpecModule::default(),
                    &function,
                    PostState::new(bindings, 0, &[], &memory)
                        .with_objects(&objects)
                        .with_leak_check(true),
                ),
                PostVerdict::Failed(PostFailure::UnauthorizedTake { step: 0 }),
                "init={init:?}, objects={objects:?}"
            );
        }
    }
    assert!(memory.reads.borrow().is_empty());
    assert!(memory.writes_back.borrow().is_empty());
    assert!(memory.foreign_writes_back.borrow().is_empty());
}

fn global_region(symbol: &Sym, base: u64, size: u64) -> MemoryRegion {
    MemoryRegion {
        base,
        size,
        writable: true,
        kind: RegionKind::Global(symbol.clone()),
    }
}

fn cast_integer_to_pointer(value: IndexTerm) -> IndexTerm {
    let bt = BaseType::Loc(None);
    IndexTerm {
        term: Term::Cast(bt.clone(), Box::new(value)),
        bt,
    }
}

#[test]
fn integer_address_pre_takes_recover_heap_authority_only_inside_published_memory() {
    let address = sym("address", 214);
    let bt = BaseType::Bits(Sign::Unsigned, 64);
    let base = 0x71_020_u64;
    let regions = [MemoryRegion::heap(base, 16)];
    let mut function = one_owned_post_at(
        cast_integer_to_pointer(var(&address, bt.clone())),
        i32_ct(),
        Init::Init,
    );
    function.internal = Some(ArgType::Computational(
        (address.clone(), bt),
        Box::new(ArgType::L(function.ensures.body.clone())),
    ));
    for addr in [base, base + 12, base - 4, base + 14, base + 16, 0] {
        let memory = ModelMemory::zeroed(base - 16, 64);
        let bindings = SymMap::from([(
            address.clone(),
            Value::Scalar(Scalar::Bits(Sign::Unsigned, 64, addr.into())),
        )]);
        let valid = addr == base || addr == base + 12;
        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(bindings, vec![], &regions, &memory),
        );
        assert_eq!(
            checked.verdict,
            if valid {
                PreVerdict::Passed
            } else if addr == 0 {
                PreVerdict::Failed(PreFailure::NullTake { step: 0 })
            } else {
                PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 0 })
            },
            "address={addr:#x}"
        );
        assert_eq!(memory.reads.borrow().len(), usize::from(valid));
        assert!(
            checked.allocations.is_empty(),
            "a cast supplies access authority, not a source Loc allocation root"
        );
    }
}

#[test]
fn stored_integer_addresses_recover_heap_authority_after_scalar_or_struct_reads() {
    let parent = sym("parent", 214);
    let decoded = sym("decoded", 215);
    let tag = sym("AddressHolder", 216);
    let member = Id("address".into());
    let integer_bt = BaseType::Bits(Sign::Unsigned, 64);
    let integer_ct = Sctype::Integer(IntegerType::Unsigned(IntegerBaseType::LongLong));
    let module = SpecModule {
        types: vec![TypeDef {
            name: "AddressHolder".into(),
            tag: Some(tag.clone()),
            fields: vec![Field {
                name: member.0.to_string(),
                ty: CType::Int {
                    bits: 64,
                    signed: false,
                },
            }],
        }],
        ..SpecModule::default()
    };
    let base = 0x72_020_u64;
    let parent_base = base - 16;
    let regions = [
        MemoryRegion::heap(parent_base, 8),
        MemoryRegion::heap(base, 16),
    ];
    for aggregate in [false, true] {
        for addr in [base, base + 12, base - 4, base + 14, base + 16, 0] {
            let mut bytes = vec![0; 64];
            bytes[..8].copy_from_slice(&addr.to_le_bytes());
            let memory = ModelMemory::containing(parent_base, bytes);
            let (ct, bt, selected) = if aggregate {
                let bt = BaseType::Struct(tag.clone());
                (
                    Sctype::Struct(tag.clone()),
                    bt.clone(),
                    IndexTerm {
                        term: Term::StructMember(Box::new(var(&decoded, bt)), member.clone()),
                        bt: integer_bt.clone(),
                    },
                )
            } else {
                (
                    integer_ct.clone(),
                    integer_bt.clone(),
                    var(&decoded, integer_bt.clone()),
                )
            };
            let mut function =
                one_owned_post_at(cast_integer_to_pointer(selected), i32_ct(), Init::Init);
            function.internal = Some(ArgType::Computational(
                (parent.clone(), BaseType::Loc(None)),
                Box::new(ArgType::L(Lat::Resource(
                    (
                        decoded.clone(),
                        (owned(ct, var(&parent, BaseType::Loc(None))), bt),
                    ),
                    Box::new(function.ensures.body.clone()),
                ))),
            ));
            let bindings = SymMap::from([(
                parent.clone(),
                Value::Scalar(Scalar::heap_pointer(parent_base)),
            )]);
            let valid = addr == base || addr == base + 12;
            assert_eq!(
                check_precondition(
                    &module,
                    &function,
                    CandidateState::new(bindings, vec![], &regions, &memory),
                ),
                if valid {
                    PreVerdict::Passed
                } else if addr == 0 {
                    PreVerdict::Failed(PreFailure::NullTake { step: 1 })
                } else {
                    PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 1 })
                },
                "aggregate={aggregate}, address={addr:#x}"
            );
            assert_eq!(memory.reads.borrow().len(), 1 + usize::from(valid));
        }
    }
}

#[test]
fn integer_pointer_casts_in_logical_functions_preserve_global_bounds_after_shifts() {
    let global = sym("array", 214);
    let adjacent = sym("adjacent", 215);
    let address = sym("address", 216);
    let cast = sym("cast_address", 217);
    let formal = sym("integer", 218);
    let integer_bt = BaseType::Bits(Sign::Unsigned, 64);
    let pointer_bt = BaseType::Loc(None);
    let module = SpecModule {
        logical_functions: vec![LogicalFunctionDef {
            name: cast.clone(),
            args: vec![(formal.clone(), integer_bt.clone())],
            return_bt: pointer_bt.clone(),
            body: Some(FunctionBody::Def(cast_integer_to_pointer(var(
                &formal,
                integer_bt.clone(),
            )))),
        }],
        ..SpecModule::default()
    };
    let base = 0x74_020_u64;
    let regions = [
        global_region(&global, base, 12),
        global_region(&adjacent, base + 12, 12),
    ];
    for logical_call in [false, true] {
        for shift in [-2, -1, 0, 1, 2, 3, 8] {
            let memory = ModelMemory::zeroed(base - 16, 80);
            let integer = var(&address, integer_bt.clone());
            let pointer = if logical_call {
                IndexTerm {
                    term: Term::Apply(cast.clone(), vec![integer]),
                    bt: pointer_bt.clone(),
                }
            } else {
                cast_integer_to_pointer(integer)
            };
            let function = one_owned_post_at(
                IndexTerm::array_shift_cast(pointer, i32_ct(), int(shift)),
                i32_ct(),
                Init::Init,
            );
            let bindings = SymMap::from([(
                address.clone(),
                Value::Scalar(Scalar::Bits(Sign::Unsigned, 64, (base + 4).into())),
            )]);
            let valid = matches!(shift, -1..=1);
            assert_eq!(
                check_postcondition(
                    &module,
                    &function,
                    PostState::new(bindings, 0, &regions, &memory),
                ),
                bounds_verdict(valid, 0),
                "logical_call={logical_call}, shift={shift}"
            );
            assert_eq!(memory.reads.borrow().len(), usize::from(valid));
            assert_eq!(memory.writes_back.borrow().len(), usize::from(valid));
            assert!(memory.foreign_writes_back.borrow().is_empty());
        }
    }
}

#[test]
fn named_global_bounds_survive_negative_one_past_and_disjoint_pointer_shifts() {
    let global = sym("array", 210);
    let base = 0x70_020;
    let regions = [global_region(&global, base, 12)];
    for init in [Init::Init, Init::Uninit] {
        for elements in [0, 1, 2, -1, 3, 8] {
            // Neighboring bytes are readable, including every invalid take.
            let memory = ModelMemory::zeroed(base - 16, 64);
            let function = one_owned_post_at(shifted_i32(&global, elements), i32_ct(), init);
            let valid = (0..3).contains(&elements);
            assert_eq!(
                check_postcondition(
                    &SpecModule::default(),
                    &function,
                    PostState::new(SymMap::new(), 0, &regions, &memory),
                ),
                bounds_verdict(valid, 0),
                "init={init:?}, elements={elements}"
            );
            assert_eq!(memory.reads.borrow().len(), usize::from(valid));
            assert_eq!(memory.writes_back.borrow().len(), usize::from(valid));
            assert!(memory.foreign_writes_back.borrow().is_empty());
        }
    }
}

#[test]
fn any_overlapping_global_bounds_apply_even_to_opaque_pointers() {
    let global = sym("array", 210);
    let pointer = sym("p", 211);
    let base = 0x70_020;
    for init in [Init::Init, Init::Uninit] {
        let function = one_owned_post_with_init(pointer.clone(), init);
        for (addr, size) in [(base - 2, 12), (base + 10, 12), (base - 1, 2)] {
            let regions = [global_region(&global, base, size)];
            let memory = ModelMemory::zeroed(base - 16, 64);
            let mut bindings = SymMap::new();
            bindings.insert(pointer.clone(), Value::Scalar(Scalar::pointer(addr)));
            assert_eq!(
                check_postcondition(
                    &SpecModule::default(),
                    &function,
                    PostState::new(bindings, 0, &regions, &memory),
                ),
                PostVerdict::Failed(PostFailure::OutOfBoundsTake { step: 0 }),
                "init={init:?}, address={addr:#x}, global size={size}"
            );
            assert!(memory.reads.borrow().is_empty());
            assert!(memory.writes_back.borrow().is_empty());
            assert!(memory.foreign_writes_back.borrow().is_empty());
        }
    }
}

#[test]
fn adjacent_globals_and_covering_allocations_cannot_extend_a_globals_bounds() {
    let left = sym("left", 210);
    let right = sym("right", 211);
    let base = 0x70_020;
    let regions = [
        global_region(&left, base, 8),
        global_region(&right, base + 8, 8),
    ];
    let covering = [TrackedObject::allocation(base, 16)];
    for objects in [&[][..], &covering[..]] {
        for (pointer, ct, valid) in [
            (shifted_i32(&left, 1), i32_ct(), true),
            (shifted_i32(&right, 0), i32_ct(), true),
            (
                shifted_i32(&left, 1),
                Sctype::Array(Box::new(i32_ct()), Some(2)),
                false,
            ),
            // The address now belongs to right, but the origin is still left.
            (shifted_i32(&left, 2), i32_ct(), false),
        ] {
            let memory = ModelMemory::zeroed(base, 16);
            let function = one_owned_post_at(pointer, ct, Init::Init);
            assert_eq!(
                check_postcondition(
                    &SpecModule::default(),
                    &function,
                    PostState::new(SymMap::new(), 0, &regions, &memory).with_objects(objects),
                ),
                bounds_verdict(valid, 0)
            );
            assert_eq!(memory.reads.borrow().len(), usize::from(valid));
        }
    }
}

#[test]
fn returned_global_pointers_gain_raw_authority_and_keep_their_bounds_after_shifting() {
    let global = sym("array", 210);
    let returned = sym("return", 91);
    let base = 0x70_020;
    let regions = [global_region(&global, base, 12)];
    for (offset, shift, valid) in [
        (0, 0, true),
        (4, 0, true),
        (8, 0, true),
        (4, -1, true),
        (4, 2, false),
        (4, -2, false),
        (4, 8, false),
    ] {
        let memory = ModelMemory::zeroed(base - 16, 64);
        let mut function = one_owned_post_at(shifted_i32(&returned, shift), i32_ct(), Init::Init);
        returns_i32_pointer(&mut function, &returned);
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(SymMap::new(), i128::from(base + offset), &regions, &memory),
            ),
            bounds_verdict(valid, 0),
            "return offset={offset}, shift={shift}"
        );
        assert_eq!(memory.reads.borrow().len(), usize::from(valid));
        assert_eq!(memory.writes_back.borrow().len(), usize::from(valid));
        assert!(memory.foreign_writes_back.borrow().is_empty());
    }
}

#[test]
fn decoded_pointer_values_and_struct_fields_gain_and_preserve_global_bounds() {
    let global = sym("array", 210);
    let parent = sym("parent", 211);
    let decoded = sym("decoded", 212);
    let tag = sym("Holder", 213);
    let member = Id("pointer".into());
    let base = 0x70_020_u64;
    let parent_base = base - 16;
    let pointer_ct = Sctype::Pointer(Box::new(i32_ct()));
    let pointer_bt = BaseType::Loc(Some(Box::new(i32_ct())));
    let module = SpecModule {
        types: vec![TypeDef {
            name: "Holder".into(),
            tag: Some(tag.clone()),
            fields: vec![Field {
                name: member.0.to_string(),
                ty: CType::Pointer {
                    pointee: Box::new(CType::Int {
                        bits: 32,
                        signed: true,
                    }),
                },
            }],
        }],
        ..SpecModule::default()
    };
    let regions = [
        MemoryRegion::heap(parent_base, 8),
        global_region(&global, base, 12),
    ];
    for aggregate in [false, true] {
        for shift in [0, 1, -2, 2, 3] {
            let mut bytes = vec![0; 64];
            bytes[..8].copy_from_slice(&(base + 4).to_le_bytes());
            let memory = ModelMemory::containing(parent_base, bytes);
            let (ct, bt, selected) = if aggregate {
                let bt = BaseType::Struct(tag.clone());
                (
                    Sctype::Struct(tag.clone()),
                    bt.clone(),
                    IndexTerm {
                        term: Term::StructMember(Box::new(var(&decoded, bt)), member.clone()),
                        bt: pointer_bt.clone(),
                    },
                )
            } else {
                (
                    pointer_ct.clone(),
                    pointer_bt.clone(),
                    var(&decoded, pointer_bt.clone()),
                )
            };
            let selected = IndexTerm::array_shift_cast(selected, i32_ct(), int(shift));
            let mut function = one_owned_post_at(selected, i32_ct(), Init::Init);
            function.ensures.body = Lat::Resource(
                (
                    decoded.clone(),
                    (owned(ct, var(&parent, BaseType::Loc(None))), bt),
                ),
                Box::new(function.ensures.body),
            );
            let mut bindings = SymMap::new();
            bindings.insert(
                parent.clone(),
                Value::Scalar(Scalar::heap_pointer(parent_base)),
            );
            let valid = matches!(shift, 0 | 1);
            assert_eq!(
                check_postcondition(
                    &module,
                    &function,
                    PostState::new(bindings, 0, &regions, &memory),
                ),
                bounds_verdict(valid, 1),
                "aggregate={aggregate}, shift={shift}"
            );
            assert_eq!(memory.reads.borrow().len(), 1 + usize::from(valid));
            assert_eq!(memory.writes_back.borrow().len(), 1 + usize::from(valid));
            assert!(memory.foreign_writes_back.borrow().is_empty());
        }
    }
}

#[test]
fn a_global_pre_take_keeps_authority_failures_and_never_publishes_heap_allocations() {
    let global = sym("array", 210);
    let base = 0x70_020;
    let regions = [global_region(&global, base, 12)];
    for shift in [0, 1, 2, -1, 3, 8] {
        let memory = ModelMemory::zeroed(base - 16, 64);
        let mut function = one_owned_post_at(shifted_i32(&global, shift), i32_ct(), Init::Init);
        function.internal = Some(ArgType::L(function.ensures.body.clone()));
        let roots = [base];
        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(SymMap::new(), vec![], &regions, &memory)
                .with_allocation_roots(&roots),
        );
        let valid = (0..3).contains(&shift);
        assert_eq!(
            checked.verdict,
            if valid {
                PreVerdict::Passed
            } else {
                PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 0 })
            }
        );
        assert!(checked.allocations.is_empty());
        assert_eq!(memory.reads.borrow().len(), usize::from(valid));
    }
}

#[test]
fn a_rooted_one_past_global_pre_pointer_recovers_authority_without_an_allocation() {
    let global = sym("array", 215);
    let pointer = sym("p", 216);
    let base = 0x70_100;
    let end = base + 8;
    let regions = [global_region(&global, base, 8)];
    let memory = ModelMemory::zeroed(base, 8);
    let mut function = one_owned_post_at(shifted_i32(&pointer, -2), i32_ct(), Init::Init);
    function.internal = Some(ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(function.ensures.body.clone())),
    ));
    let mut bindings = SymMap::from([(pointer.clone(), Value::Scalar(Scalar::heap_pointer(end)))]);
    let roots = [end];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings.clone(), vec![], &regions, &memory)
            .with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert_eq!(
        checked.global_authorities,
        [GlobalPointerAuthority {
            root: end,
            global: global.num,
        }]
    );
    assert!(
        checked.allocations.is_empty(),
        "global access authority must never become free authority"
    );
    assert_eq!(*memory.reads.borrow(), [(base, 4)]);

    checked.apply_global_authorities(&mut bindings);
    let Some(Value::Scalar(value)) = bindings.get(&pointer) else {
        panic!("pointer binding is missing")
    };
    assert_eq!(
        value.as_pointer(),
        Some((end, PointerOrigin::Global(global.num)))
    );
}

#[test]
fn a_global_claim_without_its_exact_source_root_stays_unauthorized() {
    let global = sym("array", 215);
    let pointer = sym("p", 216);
    let base = 0x70_100;
    let end = base + 8;
    let regions = [global_region(&global, base, 8)];
    let mut function = one_owned_post_at(shifted_i32(&pointer, -2), i32_ct(), Init::Init);
    function.internal = Some(ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(function.ensures.body.clone())),
    ));
    let far = [end + 8];

    for roots in [&[][..], far.as_slice()] {
        let memory = ModelMemory::zeroed(base, 24);
        let bindings = SymMap::from([(pointer.clone(), Value::Scalar(Scalar::heap_pointer(end)))]);
        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(bindings, vec![], &regions, &memory).with_allocation_roots(roots),
        );
        assert_eq!(
            checked.verdict,
            PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 0 })
        );
        assert!(checked.allocations.is_empty());
        assert!(checked.heap_claims.is_empty());
        assert!(checked.global_authorities.is_empty());
        assert!(memory.reads.borrow().is_empty());
    }
}

#[test]
fn a_learned_one_past_root_cannot_hop_to_an_adjacent_global() {
    let left = sym("left", 215);
    let right = sym("right", 216);
    let pointer = sym("p", 217);
    let first = sym("first", 218);
    let second = sym("second", 219);
    let base = 0x70_100;
    let boundary = base + 8;
    let regions = [
        global_region(&left, base, 8),
        global_region(&right, boundary, 8),
    ];
    let function = base_function(ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (first, (owned_i32(shifted_i32(&pointer, -1)), i32_bt())),
            Box::new(Lat::Resource(
                (
                    second,
                    (owned_i32(var(&pointer, BaseType::Loc(None))), i32_bt()),
                ),
                Box::new(Lat::I(())),
            )),
        ))),
    ));
    let memory = ModelMemory::zeroed(base, 16);
    let bindings = SymMap::from([(pointer, Value::Scalar(Scalar::heap_pointer(boundary)))]);
    let roots = [boundary];

    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, vec![], &regions, &memory).with_allocation_roots(&roots),
    );
    assert_eq!(
        checked.verdict,
        PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 1 })
    );
    assert!(checked.allocations.is_empty());
    assert!(checked.global_authorities.is_empty());
    assert_eq!(*memory.reads.borrow(), [(base + 4, 4)]);
}

#[test]
fn a_one_past_root_cannot_split_between_an_adjacent_global_and_heap() {
    let global = sym("array", 215);
    let pointer = sym("p", 216);
    let first = sym("first", 217);
    let second = sym("second", 218);
    let base = 0x70_100;
    let boundary = base + 8;
    let regions = [
        global_region(&global, base, 8),
        MemoryRegion::heap(boundary, 8),
    ];
    let global_owned = || {
        (
            first.clone(),
            (owned_i32(shifted_i32(&pointer, -1)), i32_bt()),
        )
    };
    let heap_owned = || {
        (
            second.clone(),
            (owned_i32(var(&pointer, BaseType::Loc(None))), i32_bt()),
        )
    };

    for global_first in [false, true] {
        let (first_request, second_request) = if global_first {
            (global_owned(), heap_owned())
        } else {
            (heap_owned(), global_owned())
        };
        let function = base_function(ArgType::Computational(
            (pointer.clone(), BaseType::Loc(None)),
            Box::new(ArgType::L(Lat::Resource(
                first_request,
                Box::new(Lat::Resource(second_request, Box::new(Lat::I(())))),
            ))),
        ));
        let memory = ModelMemory::zeroed(base, 16);
        let bindings = SymMap::from([(
            pointer.clone(),
            Value::Scalar(Scalar::heap_pointer(boundary)),
        )]);
        let roots = [boundary];

        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(bindings, vec![], &regions, &memory).with_allocation_roots(&roots),
        );
        assert_eq!(
            checked.verdict,
            PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 1 }),
            "global_first={global_first}"
        );
        assert!(checked.allocations.is_empty());
        assert!(checked.global_authorities.is_empty());
        assert_eq!(
            memory.reads.borrow().len(),
            1,
            "only the first claim is read when global_first={global_first}"
        );
    }
}

#[test]
fn applying_global_authority_descends_into_aggregate_bindings() {
    let binding = sym("nested", 215);
    let root = 0x70_108;
    let other = root + 8;
    let checked = PreconditionCheck {
        verdict: PreVerdict::Passed,
        allocations: vec![],
        heap_claims: vec![],
        global_authorities: vec![GlobalPointerAuthority { root, global: 216 }],
    };
    let mut bindings = SymMap::from([(
        binding.clone(),
        Value::Record(vec![(
            Id("pointers".into()),
            Value::Map {
                entries: vec![(0, Value::Scalar(Scalar::heap_pointer(root)))],
                default: Some(Box::new(Value::Scalar(Scalar::heap_pointer(other)))),
            },
        )]),
    )]);

    checked.apply_global_authorities(&mut bindings);

    let Some(Value::Record(fields)) = bindings.get(&binding) else {
        panic!("record binding is missing")
    };
    let Value::Map { entries, default } = &fields[0].1 else {
        panic!("nested map is missing")
    };
    let Value::Scalar(repaired) = &entries[0].1 else {
        panic!("mapped pointer is missing")
    };
    assert_eq!(
        repaired.as_pointer(),
        Some((root, PointerOrigin::Global(216)))
    );
    let Some(Value::Scalar(unchanged)) = default.as_deref() else {
        panic!("default pointer is missing")
    };
    assert_eq!(
        unchanged.as_pointer(),
        Some((other, PointerOrigin::Heap)),
        "only an exact learned root is retagged"
    );
}

#[test]
fn an_opaque_global_end_is_foreign_unless_another_global_starts_there() {
    let global = sym("array", 210);
    let next = sym("next", 211);
    let returned = sym("return", 91);
    let base = 0x70_020;
    for adjacent in [false, true] {
        let mut regions = vec![global_region(&global, base, 12)];
        if adjacent {
            regions.push(global_region(&next, base + 12, 4));
        }
        let memory = ModelMemory::zeroed(base, 16);
        let mut function = one_owned_post(returned.clone());
        returns_i32_pointer(&mut function, &returned);
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(SymMap::new(), i128::from(base + 12), &regions, &memory),
            ),
            PostVerdict::Passed
        );
        assert_eq!(memory.writes_back.borrow().len(), usize::from(adjacent));
        assert_eq!(
            memory.foreign_writes_back.borrow().len(),
            usize::from(!adjacent)
        );
    }
}

#[test]
fn empty_global_takes_need_no_memory_access() {
    let global = sym("array", 210);
    let base = 0x70_020;
    let regions = [global_region(&global, base, 12)];
    for shift in [3, 4] {
        let memory = ModelMemory::zeroed(base, 32);
        let function = one_owned_post_at(
            shifted_i32(&global, shift),
            Sctype::Array(Box::new(i32_ct()), Some(0)),
            Init::Init,
        );
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(SymMap::new(), 0, &regions, &memory),
            ),
            PostVerdict::Passed
        );
        assert!(memory.reads.borrow().is_empty());
        assert!(memory.writes_back.borrow().is_empty());
        assert!(memory.foreign_writes_back.borrow().is_empty());
    }
}

#[test]
fn known_malloc_takes_use_requested_bounds_before_accessing_memory() {
    let pointer = sym("p", 80);
    // The model's accessibility is deliberately irrelevant: each take is
    // attributable from the requested allocation size alone, including an
    // uninitialized take whose contents the postcondition does not use.
    for init in [Init::Init, Init::Uninit] {
        let function = one_owned_post_with_init(pointer.clone(), init);
        for (addr, base, size) in [
            (0x50_000, 0x50_000, 3),         // allocator padding is not ownership
            (0x50_004, 0x50_000, 6),         // interior take crosses the requested end
            (0x4_fffe, 0x50_000, 8),         // take starts before the allocation
            (0x4_ffff, 0x50_000, 2),         // take surrounds the whole allocation
            (0x50_000, 0x50_000, 0),         // non-NULL malloc(0) owns no bytes
            (u64::MAX - 2, u64::MAX - 2, 2), // claim arithmetic must not wrap
        ] {
            for object in [
                TrackedObject::allocation(base, size),
                TrackedObject::owned_allocation(base, size),
            ] {
                let objects = [object];
                let mut bindings = SymMap::new();
                bindings.insert(pointer.clone(), Value::Scalar(Scalar::pointer(addr)));
                assert_eq!(
                    check_postcondition(
                        &SpecModule::default(),
                        &function,
                        PostState::new(bindings, 0, &[], &FaultingMemory).with_objects(&objects),
                    ),
                    PostVerdict::Failed(PostFailure::OutOfBoundsTake { step: 0 }),
                    "init={init:?}, address={addr:#x}, allocation={objects:?}"
                );
            }
        }
    }
}

#[test]
fn adjacent_malloc_allocations_do_not_authorize_a_combined_take() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let objects = [
        TrackedObject::allocation(0x50_000, 2),
        TrackedObject::allocation(0x50_002, 2),
    ];
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::pointer(0x50_000)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &[], &FaultingMemory).with_objects(&objects),
        ),
        PostVerdict::Failed(PostFailure::OutOfBoundsTake { step: 0 })
    );
}

#[test]
fn an_untracked_allocation_at_a_known_malloc_end_still_uses_the_foreign_probe() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::zeroed(0x50_000, 20);
    let objects = [TrackedObject::allocation(0x50_000, 16)];
    // A linked library may allocate a distinct adjacent object without its
    // malloc going through the target interposer. Address-only extents cannot
    // distinguish its base from a one-past pointer into the known allocation.
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::pointer(0x50_010)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &[], &memory).with_objects(&objects),
        ),
        PostVerdict::Passed
    );
    assert_eq!(
        *memory.foreign_writes_back.borrow(),
        vec![(0x50_010, vec![0; 4])]
    );
    assert!(memory.writes_back.borrow().is_empty());
}

#[test]
fn contained_malloc_takes_are_probed_even_when_a_region_also_covers_them() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::zeroed(0x50_000, 16);
    let regions = [MemoryRegion::heap(0x50_000, 16)];
    let objects = [TrackedObject::allocation(0x50_000, 8)];
    for addr in [0x50_000, 0x50_004] {
        let mut bindings = SymMap::new();
        bindings.insert(pointer.clone(), Value::Scalar(Scalar::heap_pointer(addr)));
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings.clone(), 0, &regions, &memory).with_objects(&objects),
            ),
            PostVerdict::Passed
        );
        // A library free or an unobserved realloc can invalidate a tracked
        // extent; bounds evidence must not turn that into a raw access.
        assert!(matches!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings, 0, &regions, &FaultingMemory).with_objects(&objects),
            ),
            PostVerdict::Unsupported(_)
        ));
    }
    assert_eq!(
        *memory.foreign_writes_back.borrow(),
        vec![(0x50_000, vec![0; 4]), (0x50_004, vec![0; 4])]
    );
    assert!(memory.writes_back.borrow().is_empty());
}

#[test]
fn initialized_owned_malloc_takes_are_copied_without_a_foreign_probe() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::zeroed(0x50_000, 16);
    let objects = [TrackedObject::owned_allocation(0x50_000, 8)];
    for addr in [0x50_000, 0x50_004] {
        let mut bindings = SymMap::new();
        bindings.insert(pointer.clone(), Value::Scalar(Scalar::pointer(addr)));
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings, 0, &[], &memory).with_objects(&objects),
            ),
            PostVerdict::Passed
        );
    }
    assert_eq!(
        *memory.writes_back.borrow(),
        vec![(0x50_000, vec![0; 4]), (0x50_004, vec![0; 4])]
    );
    assert!(memory.foreign_writes_back.borrow().is_empty());
}

#[test]
fn uninitialized_owned_malloc_takes_claim_without_reading_or_binding() {
    let pointer = sym("p", 80);
    let value = sym("read", 90);
    let mut function = one_owned_post_with_init(pointer.clone(), Init::Uninit);
    let Lat::Resource(_, rest) = &mut function.ensures.body else {
        unreachable!()
    };
    **rest = Lat::Constraint(
        LogicalConstraint::T(IndexTerm {
            term: Term::Binop(BinOp::Eq, Box::new(var(&value, i32_bt())), Box::new(int(0))),
            bt: BaseType::Bool,
        }),
        Box::new(Lat::I(())),
    );

    let objects = [TrackedObject::owned_allocation(0x50_000, 4)];
    let bindings = SymMap::from([(pointer, Value::Scalar(Scalar::pointer(0x50_000)))]);
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &[], &FaultingMemory).with_objects(&objects),
        ),
        PostVerdict::Unsupported(_)
    ));

    let unused = one_owned_post_with_init(sym("p", 80), Init::Uninit);
    let bindings = SymMap::from([(sym("p", 80), Value::Scalar(Scalar::pointer(0x50_000)))]);
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &unused,
            PostState::new(bindings, 0, &[], &FaultingMemory).with_objects(&objects),
        ),
        PostVerdict::Passed
    );
}

#[test]
fn zero_sized_take_binds_its_canonical_empty_map_without_memory() {
    let pointer = sym("p", 80);
    let value = sym("read", 90);
    let array = Sctype::Array(Box::new(i32_ct()), Some(0));
    let map_bt = array.to_base_type().unwrap();
    for init in [Init::Init, Init::Uninit] {
        let mut function =
            one_owned_post_at(var(&pointer, BaseType::Loc(None)), array.clone(), init);
        let Lat::Resource(_, rest) = &mut function.ensures.body else {
            unreachable!()
        };
        **rest = Lat::Constraint(
            LogicalConstraint::T(IndexTerm {
                term: Term::Binop(
                    BinOp::Eq,
                    Box::new(var(&value, map_bt.clone())),
                    Box::new(var(&value, map_bt.clone())),
                ),
                bt: BaseType::Bool,
            }),
            Box::new(Lat::I(())),
        );

        let bindings = SymMap::from([(pointer.clone(), Value::Scalar(Scalar::pointer(1)))]);
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings, 0, &[], &FaultingMemory),
            ),
            PostVerdict::Passed,
            "a zero-sized aggregate has a value without memory authority or access"
        );
    }
}

#[test]
fn zero_sized_pre_take_grants_no_cleanup_authority() {
    let pointer = sym("p", 80);
    let address = 1;
    let array = Sctype::Array(Box::new(i32_ct()), Some(0));
    let mut function = one_owned_post_at(var(&pointer, BaseType::Loc(None)), array, Init::Init);
    function.internal = Some(ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(function.ensures.body.clone())),
    ));
    let roots = [address];
    let bindings = SymMap::from([(
        pointer.clone(),
        Value::Scalar(Scalar::heap_pointer(address)),
    )]);
    let checked = check_precondition_with_allocations(
        &SpecModule::default(),
        &function,
        CandidateState::new(bindings, Vec::new(), &[], &FaultingMemory)
            .with_allocation_roots(&roots),
    );
    assert_eq!(checked.verdict, PreVerdict::Passed);
    assert!(
        checked.allocations.is_empty(),
        "an empty take cannot authorize target cleanup"
    );

    let null = SymMap::from([(pointer, Value::Scalar(Scalar::heap_pointer(0)))]);
    assert_eq!(
        check_precondition(
            &SpecModule::default(),
            &function,
            CandidateState::new(null, Vec::new(), &[], &FaultingMemory),
        ),
        PreVerdict::Failed(PreFailure::NullTake { step: 0 })
    );
}

#[test]
fn quantified_uninitialized_post_take_does_not_fabricate_an_empty_map() {
    let pointer = sym("p", 80);
    let index = sym("i", 81);
    let values = sym("values", 82);
    let map_bt = BaseType::Map(Box::new(i32_bt()), Box::new(i32_bt()));
    let range = |lower, upper| {
        let index_term = var(&index, i32_bt());
        IndexTerm {
            term: Term::Binop(
                BinOp::And,
                Box::new(IndexTerm {
                    term: Term::Binop(
                        BinOp::Le,
                        Box::new(int(lower)),
                        Box::new(index_term.clone()),
                    ),
                    bt: BaseType::Bool,
                }),
                Box::new(IndexTerm {
                    term: Term::Binop(BinOp::Lt, Box::new(index_term), Box::new(int(upper))),
                    bt: BaseType::Bool,
                }),
            ),
            bt: BaseType::Bool,
        }
    };
    let same_map = IndexTerm {
        term: Term::Binop(
            BinOp::Eq,
            Box::new(var(&values, map_bt.clone())),
            Box::new(var(&values, map_bt.clone())),
        ),
        bt: BaseType::Bool,
    };
    let mut function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (sym("return", 83), BaseType::Unit),
            body: Lat::Resource(
                (
                    values,
                    (
                        Request::Q {
                            name: RequestName::Owned(i32_ct(), Init::Uninit),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            q: (index.clone(), i32_bt()),
                            step: i32_ct(),
                            permission: range(0, 2),
                            iargs: vec![],
                        },
                        map_bt,
                    ),
                ),
                Box::new(Lat::Constraint(
                    LogicalConstraint::T(same_map),
                    Box::new(Lat::I(())),
                )),
            ),
        },
    };
    let objects = [TrackedObject::owned_allocation(0x50_000, 8)];
    let bindings = SymMap::from([(pointer.clone(), Value::Scalar(Scalar::pointer(0x50_000)))]);
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings.clone(), 0, &[], &FaultingMemory).with_objects(&objects),
        ),
        PostVerdict::Unsupported(_)
    ));

    let Lat::Resource((_, (Request::Q { permission, .. }, _)), _) = &mut function.ensures.body
    else {
        unreachable!()
    };
    *permission = range(2, 0);
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &[], &FaultingMemory).with_objects(&objects),
        ),
        PostVerdict::Passed,
        "an empty domain still yields the ordinary empty map"
    );
}

#[test]
fn initialized_held_struct_reads_only_fields_and_skips_padding() {
    let pointer = sym("p", 80);
    let tag = sym("Padded", 81);
    let module = SpecModule {
        types: vec![TypeDef {
            name: "Padded".into(),
            tag: Some(tag.clone()),
            fields: vec![
                Field {
                    name: "first".into(),
                    ty: CType::Int {
                        bits: 8,
                        signed: false,
                    },
                },
                Field {
                    name: "middle".into(),
                    ty: CType::Int {
                        bits: 32,
                        signed: false,
                    },
                },
                Field {
                    name: "last".into(),
                    ty: CType::Int {
                        bits: 8,
                        signed: false,
                    },
                },
            ],
        }],
        ..SpecModule::default()
    };
    let function = one_owned_post_at(
        var(&pointer, BaseType::Loc(None)),
        Sctype::Struct(tag),
        Init::Init,
    );
    let base = 0x50_000;
    let memory = ModelMemory::containing(
        base,
        vec![7, 0xa1, 0xa2, 0xa3, 42, 0, 0, 0, 9, 0xb1, 0xb2, 0xb3],
    );
    let objects = [TrackedObject::owned_allocation(base, 12)];
    let bindings = SymMap::from([(pointer, Value::Scalar(Scalar::pointer(base)))]);
    assert_eq!(
        check_postcondition(
            &module,
            &function,
            PostState::new(bindings, 0, &[], &memory).with_objects(&objects),
        ),
        PostVerdict::Passed
    );
    assert_eq!(
        *memory.reads.borrow(),
        vec![(base, 1), (base + 4, 4), (base + 8, 1)]
    );
    assert_eq!(
        *memory.writes_back.borrow(),
        vec![
            (base, vec![7]),
            (base + 4, vec![42, 0, 0, 0]),
            (base + 8, vec![9]),
        ]
    );
    assert!(memory.foreign_writes_back.borrow().is_empty());
}

// The ledger speaks the reader's own vocabulary, so a class of object the
// harness has not journaled yet is a constructor rather than a reader arm: a
// live object it holds is read raw by exactly the authority it names, and a
// heap object it kept beside the heap region reads as the region does.
#[test]
fn a_ledger_object_is_read_by_the_access_its_state_declares() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let held = [TrackedObject {
        base: 0x50_000,
        size: 4,
        state: ObjectState::Live(Access::Raw(PointerOrigin::Opaque)),
    }];
    let cases: [(Scalar, WriteLog, WriteLog); 2] = [
        (
            Scalar::pointer(0x50_000),
            vec![(0x50_000, vec![0; 4])],
            vec![],
        ),
        (
            Scalar::heap_pointer(0x50_000),
            vec![],
            vec![(0x50_000, vec![0; 4])],
        ),
    ];
    for (scalar, raw, foreign) in cases {
        let memory = ModelMemory::zeroed(0x50_000, 8);
        let mut bindings = SymMap::new();
        bindings.insert(pointer.clone(), Value::Scalar(scalar));
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings, 0, &[], &memory).with_objects(&held),
            ),
            PostVerdict::Passed
        );
        assert_eq!(*memory.writes_back.borrow(), raw);
        assert_eq!(*memory.foreign_writes_back.borrow(), foreign);
    }

    let regions = [MemoryRegion::heap(0x50_000, 8)];
    let kept = [MaterializedAllocation {
        base: 0x50_004,
        size: 4,
    }
    .tracked()];
    let memory = ModelMemory::zeroed(0x50_000, 8);
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x50_004)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory).with_objects(&kept),
        ),
        PostVerdict::Passed
    );
    assert_eq!(*memory.writes_back.borrow(), vec![(0x50_004, vec![0; 4])]);
    assert!(memory.foreign_writes_back.borrow().is_empty());
}

#[test]
fn malloc_address_reuse_only_revives_takes_contained_in_the_new_allocation() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::zeroed(0x50_000, 32);
    // Journal order: libc carved the new allocation out of the released block.
    let objects = [
        TrackedObject::allocation(0x50_000, 32).released(),
        TrackedObject::allocation(0x50_008, 6),
    ];
    for (addr, expected) in [
        (0x50_008, PostVerdict::Passed),
        (
            0x50_000,
            PostVerdict::Failed(PostFailure::FreedTake { step: 0 }),
        ),
        (
            0x50_010,
            PostVerdict::Failed(PostFailure::FreedTake { step: 0 }),
        ),
        (
            0x50_00c,
            PostVerdict::Failed(PostFailure::OutOfBoundsTake { step: 0 }),
        ),
    ] {
        let mut bindings = SymMap::new();
        bindings.insert(pointer.clone(), Value::Scalar(Scalar::pointer(addr)));
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings, 0, &[], &memory).with_objects(&objects),
            ),
            expected,
            "address={addr:#x}"
        );
    }
}

#[test]
fn released_malloc_extents_reject_initialized_and_uninitialized_takes() {
    let pointer = sym("p", 80);
    for init in [Init::Init, Init::Uninit] {
        let function = one_owned_post_with_init(pointer.clone(), init);
        for size in [0, 4] {
            let objects = [TrackedObject::allocation(0x50_000, size).released()];
            let mut bindings = SymMap::new();
            bindings.insert(pointer.clone(), Value::Scalar(Scalar::pointer(0x50_000)));
            assert_eq!(
                check_postcondition(
                    &SpecModule::default(),
                    &function,
                    PostState::new(bindings, 0, &[], &FaultingMemory).with_objects(&objects),
                ),
                PostVerdict::Failed(PostFailure::FreedTake { step: 0 }),
                "init={init:?}, size={size}"
            );
        }
    }
}

#[test]
fn an_inaccessible_foreign_post_take_is_unsupported_not_failed() {
    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let memory = ModelMemory::containing(0x50_000, 1i32.to_le_bytes().to_vec());
    let regions = [MemoryRegion::heap(0x50_000, 4)];

    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::pointer(0x60_000)));
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory),
        ),
        PostVerdict::Unsupported(_)
    ));
}

// The probe path is not an ownership exemption: a foreign take still joins
// the postcondition-wide ledger, so aliasing an already-taken extent stays a
// target-attributable violation.
#[test]
fn a_probed_foreign_take_still_joins_the_overlap_ledger() {
    let authorized = sym("p", 80);
    let foreign = sym("q", 81);
    let a = sym("a", 82);
    let b = sym("b", 83);
    let take = |binder, name: &Sym, rest| {
        Lat::Resource(
            (
                binder,
                (
                    Request::P {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(name, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(rest),
        )
    };
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Int {
            bits: 32,
            signed: true,
        },
        internal: None,
        ensures: Ensures {
            var: (sym("return", 84), i32_bt()),
            body: take(a, &authorized, take(b, &foreign, Lat::I(()))),
        },
    };
    let memory = ModelMemory::containing(0x50_000, 1i32.to_le_bytes().to_vec());
    let regions = [MemoryRegion::heap(0x50_000, 4)];

    let mut bindings = SymMap::new();
    bindings.insert(authorized, Value::Scalar(Scalar::heap_pointer(0x50_000)));
    bindings.insert(foreign, Value::Scalar(Scalar::pointer(0x50_000)));
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory),
        ),
        PostVerdict::Failed(PostFailure::OverlappingTake { step: 1 })
    );
}

// The declining trait default is the non-Linux (and non-opting model)
// behavior: a foreign take is inconclusive, never served by the raw pair and
// never a manufactured failure.
#[test]
fn a_memory_view_without_probe_support_keeps_foreign_takes_inconclusive() {
    struct RawOnlyMemory;

    impl MemoryView for RawOnlyMemory {
        fn read_into(
            &self,
            _addr: u64,
            _size: u64,
            out: &mut Vec<u8>,
        ) -> Result<(), MemoryAccessError> {
            out.clear();
            out.extend_from_slice(&1i32.to_le_bytes());
            Ok(())
        }
    }

    let pointer = sym("p", 80);
    let function = one_owned_post(pointer.clone());
    let regions = [MemoryRegion::heap(0x50_000, 4)];

    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::pointer(0x50_000)));
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &RawOnlyMemory),
        ),
        PostVerdict::Unsupported(_)
    ));
}

// The probe is a post-phase law only: the pre-state virtual walk owns no
// memory outside the published regions, so its authority miss stays a
// structured failure that keeps the input from C.
#[test]
fn a_pre_phase_authority_miss_remains_a_structured_failure() {
    let pointer = sym("p", 80);
    let read = sym("read", 81);
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                read,
                (
                    Request::P {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let memory = ModelMemory::containing(0x50_000, 1i32.to_le_bytes().to_vec());
    let regions = [MemoryRegion::heap(0x50_000, 4)];

    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::pointer(0x50_000)));
    assert_eq!(
        check_precondition(
            &SpecModule::default(),
            &base_function(internal),
            CandidateState::new(bindings, Vec::new(), &regions, &memory),
        ),
        PreVerdict::Failed(PreFailure::UnauthorizedTake { step: 0 })
    );
}

#[test]
fn uninterpreted_post_predicate_is_inconclusive_not_passed_or_failed() {
    let pointer = sym("p", 100);
    let predicate_name = sym("Opaque", 101);
    let output = sym("output", 102);
    let ret = sym("return", 103);
    let module = SpecModule {
        predicates: vec![PredicateDef {
            name: predicate_name.clone(),
            pointer: sym("formal", 104),
            iargs: vec![],
            oarg: i32_bt(),
            clauses: None,
        }],
        ..SpecModule::default()
    };
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Int {
            bits: 32,
            signed: true,
        },
        internal: None,
        ensures: Ensures {
            var: (ret, i32_bt()),
            body: Lat::Resource(
                (
                    output,
                    (
                        Request::P {
                            name: RequestName::PName(predicate_name),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        i32_bt(),
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        },
    };
    let memory = ModelMemory::zeroed(0x60_000, 8);
    let regions = [MemoryRegion::heap(0x60_000, 8)];
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x60_000)));
    assert!(matches!(
        check_postcondition(
            &module,
            &function,
            PostState::new(bindings, 0, &regions, &memory),
        ),
        PostVerdict::Unsupported(_)
    ));
}

#[test]
fn static_and_runtime_post_capability_failures_are_unsupported() {
    let pointer = sym("p", 110);
    let regions = [MemoryRegion::heap(0x70_000, 8)];
    let mut bindings = SymMap::new();
    bindings.insert(
        pointer.clone(),
        Value::Scalar(Scalar::heap_pointer(0x70_000)),
    );

    let unsized_owned = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (sym("return", 111), BaseType::Unit),
            body: Lat::Resource(
                (
                    sym("read", 112),
                    (
                        Request::P {
                            name: RequestName::Owned(Sctype::Void, Init::Init),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        BaseType::Unit,
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        },
    };
    let ordinary_memory = ModelMemory::zeroed(0x70_000, 8);
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &unsized_owned,
            PostState::new(bindings.clone(), 0, &regions, &ordinary_memory),
        ),
        PostVerdict::Unsupported(_)
    ));

    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &one_owned_post(pointer),
            PostState::new(bindings, 0, &regions, &FaultingMemory),
        ),
        PostVerdict::Unsupported(_)
    ));
}

#[test]
fn a_pre_state_memory_adapter_failure_is_framework_evidence() {
    let pointer = sym("p", 120);
    let read = sym("read", 121);
    let internal = ArgType::Computational(
        (pointer.clone(), BaseType::Loc(None)),
        Box::new(ArgType::L(Lat::Resource(
            (
                read,
                (
                    Request::P {
                        name: RequestName::Owned(i32_ct(), Init::Init),
                        pointer: var(&pointer, BaseType::Loc(None)),
                        iargs: vec![],
                    },
                    i32_bt(),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
    );
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x80_000)));
    let regions = [MemoryRegion::heap(0x80_000, 4)];

    assert!(matches!(
        check_precondition(
            &SpecModule::default(),
            &base_function(internal),
            CandidateState::new(bindings, Vec::new(), &regions, &FaultingMemory),
        ),
        PreVerdict::InternalError(_)
    ));
}

#[test]
fn oracle_safety_is_identical_for_any_parser_trust_mode() {
    // Trust is intentionally absent from CandidateState. Once either parser
    // has produced this same state, both paths encounter the same oracle
    // authorization decision.
    let function = base_function(ArgType::L(Lat::I(())));
    let memory = ModelMemory::zeroed(0x70_000, 8);
    let regions = [MemoryRegion::heap(0x70_000, 8)];
    let writes = vec![CandidateWrite {
        addr: 0x80_000,
        bytes: vec![1],
    }];
    let checked = check_precondition(
        &SpecModule::default(),
        &function,
        CandidateState::new(SymMap::new(), writes.clone(), &regions, &memory),
    );
    let trusted = check_precondition(
        &SpecModule::default(),
        &function,
        CandidateState::new(SymMap::new(), writes, &regions, &memory),
    );
    assert_eq!(checked, trusted);
    assert_eq!(
        checked,
        PreVerdict::Failed(PreFailure::UnauthorizedWrite { write: 0 })
    );
}

#[test]
fn postcondition_cannot_retake_a_released_synthetic_allocation() {
    let pointer = sym("p", 141);
    let read = sym("read", 142);
    let function = FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (sym("return", 143), BaseType::Unit),
            body: Lat::Resource(
                (
                    read,
                    (
                        Request::P {
                            name: RequestName::Owned(i32_ct(), Init::Init),
                            pointer: var(&pointer, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        i32_bt(),
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        },
    };
    let mut bindings = SymMap::new();
    bindings.insert(pointer, Value::Scalar(Scalar::heap_pointer(0x90_000)));
    let memory = ModelMemory::zeroed(0x90_000, 16);
    let regions = [MemoryRegion::heap(0x90_000, 16)];
    let released = [MaterializedAllocation {
        base: 0x90_000,
        size: 4,
    }
    .tracked()
    .released()];

    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings, 0, &regions, &memory).with_objects(&released),
        ),
        PostVerdict::Failed(PostFailure::FreedTake { step: 0 })
    );
}

/// Only 0 and 1 are `_Bool` object representations. A target that leaves any
/// other byte in a `_Bool`, alone, in an array or in a struct, fails its
/// postcondition: reading the object is undefined behaviour, not a value the
/// oracle merely cannot judge.
#[test]
fn a_bool_left_neither_zero_nor_one_fails_the_postcondition() {
    let pointer = sym("p", 6_000);
    let base = 0x50_000;
    let bool_ct = Sctype::Integer(IntegerType::Bool);
    let tag = sym("Flags", 6_001);
    let module = SpecModule {
        types: vec![TypeDef {
            name: "Flags".into(),
            tag: Some(tag.clone()),
            fields: vec![
                Field {
                    name: "count".into(),
                    ty: CType::Int {
                        bits: 32,
                        signed: true,
                    },
                },
                Field {
                    name: "set".into(),
                    ty: CType::Bool,
                },
            ],
        }],
        ..SpecModule::default()
    };
    let count = 7i32.to_le_bytes();
    let cases = [
        (bool_ct.clone(), vec![1], vec![2]),
        (
            Sctype::Array(Box::new(bool_ct), Some(2)),
            vec![1, 0],
            vec![1, 0xff],
        ),
        (
            Sctype::Struct(tag),
            [&count[..], &[1, 0, 0, 0]].concat(),
            [&count[..], &[3, 0, 0, 0]].concat(),
        ),
    ];
    for (ct, valid, invalid) in cases {
        let function =
            one_owned_post_at(var(&pointer, BaseType::Loc(None)), ct.clone(), Init::Init);
        let judge = |bytes: Vec<u8>| {
            let size = bytes.len() as u64;
            let memory = ModelMemory::containing(base, bytes);
            let regions = [MemoryRegion::heap(base, size)];
            let mut bindings = SymMap::new();
            bindings.insert(pointer.clone(), Value::Scalar(Scalar::heap_pointer(base)));
            check_postcondition(
                &module,
                &function,
                PostState::new(bindings, 0, &regions, &memory),
            )
        };
        assert_eq!(judge(valid), PostVerdict::Passed, "{ct:?}");
        assert_eq!(
            judge(invalid),
            PostVerdict::Failed(PostFailure::InvalidBoolRepresentation { step: 0 }),
            "{ct:?}"
        );
    }
}

#[test]
fn bool_representation_depends_on_phase_and_initialization() {
    let pointer = sym("p", 6_200);
    let base = 0x75_000;
    let memory = ModelMemory::containing(base, vec![2]);
    let regions = [MemoryRegion::heap(base, 1)];
    let bindings = SymMap::from([(pointer.clone(), Value::Scalar(Scalar::heap_pointer(base)))]);
    let invalid = (
        PreVerdict::Failed(PreFailure::InvalidBoolRepresentation { step: 0 }),
        PostVerdict::Failed(PostFailure::InvalidBoolRepresentation { step: 0 }),
    );
    for (init, expected) in [
        (Init::Init, invalid),
        (Init::Uninit, (PreVerdict::Passed, PostVerdict::Passed)),
    ] {
        let mut function = one_owned_post_at(
            var(&pointer, BaseType::Loc(None)),
            Sctype::Integer(IntegerType::Bool),
            init,
        );
        function.internal = Some(ArgType::L(function.ensures.body.clone()));
        let pre = check_precondition(
            &SpecModule::default(),
            &function,
            CandidateState::new(bindings.clone(), vec![], &regions, &memory),
        );
        let post = check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings.clone(), 0, &regions, &memory),
        );
        assert_eq!((pre, post), expected, "{init:?}");
    }
    assert_eq!(*memory.writes_back.borrow(), vec![(base, vec![2]); 2]);
}

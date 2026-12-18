use std::cell::RefCell;

use austen_harness::oracle::{
    CandidateState, MemoryAccessError, MemoryRegion, MemoryView, OwnershipExtent, PostFailure,
    PostState, PostVerdict, PreVerdict, RegionKind, TrackedObject, check_postcondition,
    check_precondition, check_precondition_with_allocations,
};
use austen_lib::spec::{
    ArgType, BaseType, BinOp, CType, Clause, Const, Ensures, FunctionSpec, IndexTerm, Init,
    IntegerBaseType, IntegerType, Lat, LogicalConstraint, PredicateDef, Request, RequestName,
    Scalar, Sctype, Sign, SpecModule, Sym, SymMap, Term, Value,
};

const BASE: u64 = 0x10_0000;
const LARGE: u64 = 8192;

#[derive(Default)]
struct Memory {
    inaccessible: bool,
    reads: RefCell<Vec<(u64, u64)>>,
    writes: RefCell<Vec<(u64, usize)>>,
}

impl MemoryView for Memory {
    fn read_into(&self, addr: u64, size: u64, out: &mut Vec<u8>) -> Result<(), MemoryAccessError> {
        self.reads.borrow_mut().push((addr, size));
        if self.inaccessible {
            return Err(MemoryAccessError::new("inaccessible model memory"));
        }
        // A bounded probe must never allocate an entire enormous quantified range.
        assert!(size <= 65536, "unbounded read of {size} bytes");
        out.clear();
        out.resize(size as usize, 0);
        Ok(())
    }

    fn read_foreign(
        &self,
        addr: u64,
        size: u64,
        out: &mut Vec<u8>,
    ) -> Result<(), MemoryAccessError> {
        self.read_into(addr, size, out)
    }

    fn write_back(&self, addr: u64, bytes: &[u8]) -> Result<(), MemoryAccessError> {
        self.writes.borrow_mut().push((addr, bytes.len()));
        Ok(())
    }

    fn write_back_foreign(&self, addr: u64, bytes: &[u8]) -> Result<(), MemoryAccessError> {
        self.write_back(addr, bytes)
    }
}

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn pointer() -> Sym {
    sym("p", 1)
}

fn values() -> Sym {
    sym("values", 2)
}

fn u64_bt() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 64)
}

fn byte() -> Sctype {
    Sctype::Integer(IntegerType::Unsigned(IntegerBaseType::Ichar))
}

fn int32() -> Sctype {
    Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int))
}

fn var(name: &Sym, bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Sym(name.clone()),
        bt,
    }
}

fn literal(value: i128, bt: &BaseType) -> IndexTerm {
    IndexTerm::num_lit(value.into(), bt).expect("integer literal fits its declared type")
}

fn binary(op: BinOp, left: IndexTerm, right: IndexTerm) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(left), Box::new(right)),
        bt: BaseType::Bool,
    }
}

fn range_request(ct: Sctype, init: Init, key: BaseType, lower: i128, upper: IndexTerm) -> Request {
    let index = sym("i", 3);
    Request::Q {
        name: RequestName::Owned(ct.clone(), init),
        pointer: var(&pointer(), BaseType::Loc(None)),
        q: (index.clone(), key.clone()),
        step: ct,
        permission: binary(
            BinOp::And,
            binary(BinOp::Le, literal(lower, &key), var(&index, key.clone())),
            binary(BinOp::Lt, var(&index, key), upper),
        ),
        iargs: vec![],
    }
}

fn function(request: Request, bt: BaseType) -> FunctionSpec {
    FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "quantified_subject".into(),
        params: vec![],
        ret: CType::Void,
        internal: None,
        ensures: Ensures {
            var: (sym("return", 4), BaseType::Unit),
            body: Lat::Resource((values(), (request, bt)), Box::new(Lat::I(()))),
        },
    }
}

fn array_function(ct: Sctype, init: Init, key: BaseType, lower: i128, upper: i128) -> FunctionSpec {
    let value = ct.to_base_type().unwrap();
    function(
        range_request(ct, init, key.clone(), lower, literal(upper, &key)),
        BaseType::Map(Box::new(key), Box::new(value)),
    )
}

fn byte_array(size: u64, init: Init) -> FunctionSpec {
    array_function(byte(), init, u64_bt(), 0, size.into())
}

fn bindings(base: u64) -> SymMap<Value> {
    SymMap::from([(pointer(), Value::Scalar(Scalar::pointer(base)))])
}

/// The pKVM predicate returns Unit: its large uninitialized byte map is never read.
fn cn_char_array(size: u64) -> (SpecModule, FunctionSpec) {
    let name = sym("Cn_char_array", 10);
    let size_arg = sym("size", 11);
    let request = range_request(byte(), Init::Uninit, u64_bt(), 0, var(&size_arg, u64_bt()));
    let predicate = PredicateDef {
        name: name.clone(),
        pointer: pointer(),
        iargs: vec![(size_arg, u64_bt())],
        oarg: BaseType::Unit,
        clauses: Some(vec![Clause {
            guard: IndexTerm {
                term: Term::Const(Const::Bool(true)),
                bt: BaseType::Bool,
            },
            packing_ft: Lat::Resource(
                (
                    values(),
                    (
                        request,
                        BaseType::Map(Box::new(u64_bt()), Box::new(byte().to_base_type().unwrap())),
                    ),
                ),
                Box::new(Lat::I(IndexTerm::unit())),
            ),
        }]),
    };
    (
        SpecModule {
            predicates: vec![predicate],
            ..SpecModule::default()
        },
        function(
            Request::P {
                name: RequestName::PName(name),
                pointer: var(&pointer(), BaseType::Loc(None)),
                iargs: vec![literal(size.into(), &u64_bt())],
            },
            BaseType::Unit,
        ),
    )
}

#[test]
fn pkvm_wrapped_byte_ranges_prove_a_null_take_without_enumeration() {
    for size in [u64::MAX - 31, u64::MAX - 5_111_863] {
        let (module, function) = cn_char_array(size);
        let memory = Memory::default();
        // Both modular ranges contain address zero, despite their enormous lengths.
        let verdict = check_postcondition(
            &module,
            &function,
            PostState::new(bindings(0x1000_0000), 0, &[], &memory),
        );
        assert!(
            matches!(verdict, PostVerdict::Failed(PostFailure::NullTake { .. })),
            "size={size}: {verdict:?}"
        );
        assert!(memory.reads.borrow().is_empty());
    }
}

#[test]
fn pkvm_large_gap_exceeds_the_named_global_without_accessing_memory() {
    let (module, function) = cn_char_array(1_073_072_265);
    let regions = [MemoryRegion {
        base: BASE,
        size: LARGE,
        writable: true,
        kind: RegionKind::Global(pointer()),
    }];
    let memory = Memory::default();
    let verdict = check_postcondition(
        &module,
        &function,
        PostState::new(SymMap::new(), 0, &regions, &memory),
    );
    assert!(
        matches!(
            verdict,
            PostVerdict::Failed(PostFailure::OutOfBoundsTake { .. })
        ),
        "{verdict:?}"
    );
    assert!(memory.reads.borrow().is_empty());
}

#[test]
fn large_uninitialized_held_array_discharges_ownership_without_reading() {
    let (module, function) = cn_char_array(LARGE);
    let objects = [TrackedObject::owned_allocation(BASE, LARGE)];
    let memory = Memory {
        inaccessible: true,
        ..Memory::default()
    };
    assert_eq!(
        check_postcondition(
            &module,
            &function,
            PostState::new(bindings(BASE), 0, &[], &memory)
                .with_objects(&objects)
                .with_leak_check(true)
        ),
        PostVerdict::Passed,
    );
    assert!(memory.reads.borrow().is_empty());
    assert!(memory.writes.borrow().is_empty());
}

#[test]
fn successful_large_claim_prevents_a_later_overlapping_take() {
    let mut function = byte_array(LARGE, Init::Uninit);
    let Lat::Resource(_, rest) = &mut function.ensures.body else {
        unreachable!()
    };
    **rest = Lat::Resource(
        (
            sym("again", 20),
            (
                Request::P {
                    name: RequestName::Owned(byte(), Init::Uninit),
                    pointer: var(&pointer(), BaseType::Loc(None)),
                    iargs: vec![],
                },
                byte().to_base_type().unwrap(),
            ),
        ),
        Box::new(Lat::I(())),
    );
    let objects = [TrackedObject::owned_allocation(BASE, LARGE)];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &Memory::default()).with_objects(&objects)
        ),
        PostVerdict::Failed(PostFailure::OverlappingTake { step: 1 }),
    );
}

#[test]
fn large_scalar_arrays_check_each_object_boundary_without_combining_allocations() {
    let function = array_function(int32(), Init::Uninit, u64_bt(), 0, LARGE.into());
    let memory = Memory {
        inaccessible: true,
        ..Memory::default()
    };
    for split in [LARGE * 2, LARGE * 2 + 2] {
        let objects = [
            TrackedObject::owned_allocation(BASE, split),
            TrackedObject::owned_allocation(BASE + split, LARGE * 4 - split),
        ];
        let verdict = check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &memory)
                .with_objects(&objects)
                .with_leak_check(true),
        );
        assert_eq!(
            verdict,
            if split % 4 == 0 {
                PostVerdict::Passed
            } else {
                PostVerdict::Failed(PostFailure::OutOfBoundsTake { step: 0 })
            },
            "split={split}"
        );
    }
    assert!(memory.reads.borrow().is_empty());
}

#[test]
fn released_interior_elements_fail_before_any_large_range_read() {
    for init in [Init::Init, Init::Uninit] {
        let function = byte_array(LARGE, init);
        let objects = [TrackedObject::allocation(BASE + LARGE / 2, 1).released()];
        let memory = Memory::default();
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings(BASE), 0, &[], &memory).with_objects(&objects)
            ),
            PostVerdict::Failed(PostFailure::FreedTake { step: 0 }),
        );
        assert!(memory.reads.borrow().is_empty());
    }
}

#[test]
fn signed_and_offset_indices_claim_the_shifted_extent() {
    for (key, lower, upper, base) in [
        (BaseType::Bits(Sign::Signed, 64), -4096, 4096, BASE + 4096),
        (u64_bt(), 17, 8209, BASE - 17),
    ] {
        let function = array_function(byte(), Init::Uninit, key, lower, upper);
        let objects = [TrackedObject::owned_allocation(BASE, LARGE)];
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings(base), 0, &[], &Memory::default())
                    .with_objects(&objects)
                    .with_leak_check(true)
            ),
            PostVerdict::Passed,
        );
    }
}

#[test]
fn an_uninitialized_bulk_claim_does_not_bind_or_preserve_a_stale_map() {
    let mut function = byte_array(LARGE, Init::Uninit);
    let Lat::Resource((_, (_, map_bt)), rest) = &mut function.ensures.body else {
        unreachable!()
    };
    **rest = Lat::Constraint(
        LogicalConstraint::T(binary(
            BinOp::Eq,
            var(&values(), map_bt.clone()),
            var(&values(), map_bt.clone()),
        )),
        Box::new(Lat::I(())),
    );
    let objects = [TrackedObject::owned_allocation(BASE, LARGE)];
    for stale in [false, true] {
        let mut incoming = bindings(BASE);
        if stale {
            incoming.insert(
                values(),
                Value::Map {
                    entries: vec![],
                    default: None,
                },
            );
        }
        assert!(matches!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(incoming, 0, &[], &Memory::default()).with_objects(&objects)
            ),
            PostVerdict::Unsupported(_)
        ));
    }
}

#[test]
fn large_initialized_array_falls_back_to_element_enumeration() {
    let function = byte_array(LARGE, Init::Init);
    let objects = [TrackedObject::owned_allocation(BASE, LARGE)];
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &Memory::default()).with_objects(&objects)
        ),
        PostVerdict::Passed
    );
}

#[test]
fn inaccessible_large_foreign_array_is_inconclusive_and_probes_bounded_chunks() {
    let function = byte_array(1_073_072_265, Init::Uninit);
    let memory = Memory {
        inaccessible: true,
        ..Memory::default()
    };
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &memory)
        ),
        PostVerdict::Unsupported(_)
    ));
    assert_eq!(
        memory.reads.borrow().len(),
        1,
        "must attempt a bounded accessibility probe"
    );
}

#[test]
fn raw_bulk_claims_probe_in_chunks_and_discharge_the_full_heap_extent() {
    let size = 200_000;
    let function = byte_array(size, Init::Uninit);
    let regions = [MemoryRegion::heap(BASE, size)];
    let claims = [OwnershipExtent { base: BASE, size }];
    let incoming = SymMap::from([(pointer(), Value::Scalar(Scalar::heap_pointer(BASE)))]);
    let memory = Memory::default();
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(incoming, 0, &regions, &memory)
                .with_heap_claims(&claims)
                .with_leak_check(true)
        ),
        PostVerdict::Passed,
    );
    assert_eq!(
        memory
            .reads
            .borrow()
            .iter()
            .map(|(_, size)| size)
            .sum::<u64>(),
        size
    );
    assert_eq!(
        memory
            .writes
            .borrow()
            .iter()
            .map(|(_, size)| *size as u64)
            .sum::<u64>(),
        size
    );
    assert!(
        memory.reads.borrow().len() < 100,
        "must not enumerate byte by byte"
    );
}

#[test]
fn empty_quantified_range_needs_neither_authority_nor_memory() {
    let function = array_function(byte(), Init::Uninit, u64_bt(), 9, 3);
    let memory = Memory {
        inaccessible: true,
        ..Memory::default()
    };
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(0), 0, &[], &memory)
        ),
        PostVerdict::Passed,
    );
    assert!(memory.reads.borrow().is_empty());
}

#[test]
fn large_precondition_maps_are_enumerated() {
    let mut function = byte_array(LARGE, Init::Uninit);
    function.internal = Some(ArgType::Computational(
        (pointer(), BaseType::Loc(None)),
        Box::new(ArgType::L(function.ensures.body.clone())),
    ));
    let regions = [MemoryRegion::heap(BASE, LARGE)];
    let incoming = SymMap::from([(pointer(), Value::Scalar(Scalar::heap_pointer(BASE)))]);
    assert_eq!(
        check_precondition(
            &SpecModule::default(),
            &function,
            CandidateState::new(incoming, vec![], &regions, &Memory::default())
        ),
        PreVerdict::Passed
    );
}

#[test]
fn sparse_and_zero_sized_large_requests_are_enumerated() {
    let mut sparse = byte_array(LARGE, Init::Uninit);
    let Lat::Resource((_, (Request::Q { step, .. }, _)), _) = &mut sparse.ensures.body else {
        unreachable!()
    };
    *step = int32();
    let empty = array_function(
        Sctype::Array(Box::new(byte()), Some(0)),
        Init::Uninit,
        u64_bt(),
        0,
        LARGE.into(),
    );
    for function in [sparse, empty] {
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings(BASE), 0, &[], &Memory::default())
            ),
            PostVerdict::Passed
        );
    }
}

#[test]
fn prior_interior_claim_rejects_large_initialized_array_before_reading() {
    let mut function = byte_array(LARGE, Init::Init);
    let array = std::mem::replace(&mut function.ensures.body, Lat::I(()));
    function.ensures.body = Lat::Resource(
        (
            sym("interior", 30),
            (
                Request::P {
                    name: RequestName::Owned(byte(), Init::Uninit),
                    pointer: IndexTerm {
                        term: Term::ArrayShift {
                            base: Box::new(var(&pointer(), BaseType::Loc(None))),
                            ct: byte(),
                            index: Box::new(literal((LARGE / 2).into(), &u64_bt())),
                        },
                        bt: BaseType::Loc(None),
                    },
                    iargs: vec![],
                },
                byte().to_base_type().unwrap(),
            ),
        ),
        Box::new(array),
    );
    let objects = [TrackedObject::owned_allocation(BASE, LARGE)];
    let memory = Memory::default();
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &memory).with_objects(&objects)
        ),
        PostVerdict::Failed(PostFailure::OverlappingTake { step: 1 }),
    );
    assert!(memory.reads.borrow().is_empty());
}

#[test]
fn ownership_mode_rejects_large_foreign_extents_without_probing() {
    let function = byte_array(1_073_072_265, Init::Uninit);
    for pointer_value in [Scalar::pointer(BASE), Scalar::heap_pointer(BASE)] {
        let memory = Memory::default();
        let incoming = SymMap::from([(pointer(), Value::Scalar(pointer_value))]);
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(incoming, 0, &[], &memory).with_leak_check(true)
            ),
            PostVerdict::Failed(PostFailure::UnauthorizedTake { step: 0 }),
        );
        assert!(memory.reads.borrow().is_empty());
    }
}

#[test]
fn a_byte_range_ending_at_the_address_space_end_does_not_include_null() {
    let function = byte_array(LARGE, Init::Uninit);
    let memory = Memory::default();
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(u64::MAX - LARGE + 1), 0, &[], &memory)
        ),
        PostVerdict::Passed
    );
    assert_eq!(memory.reads.borrow().len(), LARGE as usize);
}

#[test]
fn small_exact_range_with_legacy_index_annotations_reads_each_element() {
    let key = u64_bt();
    let index = sym("i", 3);
    let occurrence = var(&index, BaseType::Integer);
    let request = Request::Q {
        name: RequestName::Owned(byte(), Init::Init),
        pointer: var(&pointer(), BaseType::Loc(None)),
        q: (index, key.clone()),
        step: byte(),
        permission: binary(
            BinOp::And,
            binary(BinOp::Le, literal(0, &key), occurrence.clone()),
            binary(BinOp::Lt, occurrence, literal(2, &key)),
        ),
        iargs: vec![],
    };
    let function = function(
        request,
        BaseType::Map(Box::new(key), Box::new(byte().to_base_type().unwrap())),
    );
    let memory = Memory::default();
    assert_eq!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &memory)
        ),
        PostVerdict::Passed
    );
    assert_eq!(*memory.reads.borrow(), [(BASE, 1), (BASE + 1, 1)]);
}

#[test]
fn large_exact_permission_with_legacy_annotations_probes_in_chunks() {
    let key = u64_bt();
    let index = sym("i", 3);
    let size = sym("size", 11);
    let occurrence = var(&index, BaseType::Integer);
    let request = Request::Q {
        name: RequestName::Owned(byte(), Init::Uninit),
        pointer: var(&pointer(), BaseType::Loc(None)),
        q: (index, key.clone()),
        step: byte(),
        permission: binary(
            BinOp::And,
            binary(
                BinOp::Le,
                literal(0, &BaseType::Integer),
                occurrence.clone(),
            ),
            binary(BinOp::Lt, occurrence, var(&size, BaseType::Integer)),
        ),
        iargs: vec![],
    };
    let function = function(
        request,
        BaseType::Map(Box::new(key), Box::new(byte().to_base_type().unwrap())),
    );
    let mut incoming = bindings(BASE);
    incoming.insert(size, Value::Scalar(Scalar::Int((1i128 << 30).into())));
    let memory = Memory {
        inaccessible: true,
        ..Memory::default()
    };

    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(incoming, 0, &[], &memory)
        ),
        PostVerdict::Unsupported(_)
    ));
    assert_eq!(*memory.reads.borrow(), [(BASE, 65536)]);
}

#[test]
fn mismatched_runtime_range_type_cannot_prove_a_null_take() {
    let (module, mut function) = cn_char_array(u64::MAX - 31);
    let actual_size = sym("actual_size", 31);
    let Lat::Resource((_, (Request::P { iargs, .. }, _)), _) = &mut function.ensures.body else {
        unreachable!()
    };
    iargs[0] = var(&actual_size, u64_bt());
    let mut incoming = bindings(BASE);
    // The declaration says u64, but the runtime value is mathematical integer.
    // Numeric endpoint extraction alone must not turn this malformed input into a failure.
    incoming.insert(
        actual_size,
        Value::Scalar(Scalar::Int((u64::MAX - 31).into())),
    );
    let memory = Memory::default();
    assert!(matches!(
        check_postcondition(
            &module,
            &function,
            PostState::new(incoming, 0, &[], &memory)
        ),
        PostVerdict::Unsupported(_)
    ));
    assert!(memory.reads.borrow().is_empty());
}

#[test]
fn accessible_foreign_arrays_use_bounded_probes_and_a_total_budget() {
    let budget = 16 * 1024 * 1024;
    for size in [200_000, budget + 65536] {
        let memory = Memory::default();
        let verdict = check_postcondition(
            &SpecModule::default(),
            &byte_array(size, Init::Uninit),
            PostState::new(bindings(BASE), 0, &[], &memory),
        );
        if size <= budget {
            assert_eq!(verdict, PostVerdict::Passed);
        } else {
            assert!(matches!(verdict, PostVerdict::Unsupported(_)));
        }
        assert_eq!(
            memory
                .reads
                .borrow()
                .iter()
                .map(|(_, size)| size)
                .sum::<u64>(),
            size.min(budget)
        );
        assert_eq!(
            memory
                .writes
                .borrow()
                .iter()
                .map(|(_, size)| *size as u64)
                .sum::<u64>(),
            size.min(budget)
        );
        assert!(
            memory.reads.borrow().len() <= 256,
            "must not enumerate byte by byte"
        );
    }
}

#[test]
fn current_held_allocations_supersede_old_releases_across_element_boundaries() {
    let function = byte_array(LARGE, Init::Uninit);
    for gap in [0, 1] {
        let objects = [
            TrackedObject::allocation(BASE - 1, LARGE + 2).released(),
            TrackedObject::owned_allocation(BASE, LARGE / 2),
            TrackedObject::owned_allocation(BASE + LARGE / 2 + gap, LARGE / 2 - gap),
        ];
        let memory = Memory {
            inaccessible: true,
            ..Memory::default()
        };
        let verdict = check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &[], &memory)
                .with_objects(&objects)
                .with_leak_check(true),
        );
        assert_eq!(
            verdict,
            if gap == 0 {
                PostVerdict::Passed
            } else {
                PostVerdict::Failed(PostFailure::FreedTake { step: 0 })
            }
        );
        assert!(memory.reads.borrow().is_empty());
    }
}

fn permission_function(key: BaseType, init: Init, permission: IndexTerm) -> FunctionSpec {
    let mut function = function(
        Request::Q {
            name: RequestName::Owned(int32(), init),
            pointer: var(&pointer(), BaseType::Loc(None)),
            q: (sym("i", 3), key.clone()),
            step: int32(),
            permission,
            iargs: vec![],
        },
        BaseType::Map(Box::new(key), Box::new(int32().to_base_type().unwrap())),
    );
    function.internal = Some(ArgType::Computational(
        (pointer(), BaseType::Loc(None)),
        Box::new(ArgType::L(function.ensures.body.clone())),
    ));
    function
}

fn sparse_permission(key: &BaseType, members: &[i128]) -> IndexTerm {
    members
        .iter()
        .map(|member| {
            binary(
                BinOp::Eq,
                var(&sym("i", 3), key.clone()),
                literal(*member, key),
            )
        })
        .reduce(|left, right| binary(BinOp::Or, left, right))
        .expect("a sparse permission has at least one member")
}

fn sparse_claims(base: u64, members: &[i128]) -> Vec<OwnershipExtent> {
    members
        .iter()
        .map(|member| OwnershipExtent {
            base: base.wrapping_add((*member as u64).wrapping_mul(4)),
            size: 4,
        })
        .collect()
}

fn sparse_bindings(base: u64, members: &[i128]) -> SymMap<Value> {
    SymMap::from([
        (pointer(), Value::Scalar(Scalar::heap_pointer(base))),
        (
            values(),
            Value::Map {
                entries: members
                    .iter()
                    .map(|member| {
                        (
                            *member,
                            Value::Scalar(Scalar::bits(Sign::Signed, 32, 0).unwrap()),
                        )
                    })
                    .collect(),
                default: None,
            },
        ),
    ])
}

#[test]
fn sparse_quantified_pre_and_postconditions_touch_only_the_exact_members() {
    for key in [
        BaseType::Integer,
        BaseType::Bits(Sign::Signed, 32),
        u64_bt(),
    ] {
        let members = [1, 2, 5];
        let function =
            permission_function(key.clone(), Init::Init, sparse_permission(&key, &members));
        let regions = [MemoryRegion::heap(BASE, 24)];
        let memory = Memory::default();
        let incoming = sparse_bindings(BASE, &members);
        let expected_claims = sparse_claims(BASE, &members);
        let expected_accesses: Vec<_> = expected_claims
            .iter()
            .map(|claim| (claim.base, claim.size))
            .collect();
        // A pre-existing value for the resource binder independently checks
        // that the reader reconstructs exactly this three-entry map.
        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(incoming.clone(), vec![], &regions, &memory),
        );
        assert_eq!(checked.verdict, PreVerdict::Passed, "{key:?}");
        assert_eq!(checked.heap_claims, expected_claims, "{key:?}");
        assert_eq!(*memory.reads.borrow(), expected_accesses, "{key:?}");
        assert!(memory.writes.borrow().is_empty());

        memory.reads.borrow_mut().clear();
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(incoming, 0, &regions, &memory)
                    .with_heap_claims(&checked.heap_claims)
                    .with_leak_check(true),
            ),
            PostVerdict::Passed,
            "{key:?}"
        );
        assert_eq!(*memory.reads.borrow(), expected_accesses, "{key:?}");
        assert_eq!(
            *memory.writes.borrow(),
            expected_accesses
                .iter()
                .map(|(address, size)| (*address, *size as usize))
                .collect::<Vec<_>>(),
            "{key:?}"
        );
    }
}

#[test]
fn repeated_disjuncts_and_negative_sparse_indices_take_each_member_once() {
    for key in [BaseType::Integer, BaseType::Bits(Sign::Signed, 32)] {
        let members = [-3, -1, 2];
        let permission = sparse_permission(&key, &[-1, 2, -3, -1, 2]);
        let function = permission_function(key.clone(), Init::Init, permission);
        let base = BASE + 16;
        let regions = [MemoryRegion::heap(BASE, 32)];
        let memory = Memory::default();
        let checked = check_precondition_with_allocations(
            &SpecModule::default(),
            &function,
            CandidateState::new(sparse_bindings(base, &members), vec![], &regions, &memory),
        );
        let expected = sparse_claims(base, &members);
        assert_eq!(checked.verdict, PreVerdict::Passed, "{key:?}");
        assert_eq!(checked.heap_claims, expected, "{key:?}");
        assert_eq!(
            *memory.reads.borrow(),
            expected
                .iter()
                .map(|claim| (claim.base, claim.size))
                .collect::<Vec<_>>(),
            "{key:?}"
        );
    }
}

#[test]
fn sparse_permissions_skip_the_gap_between_distant_members() {
    let gap = 1_u64 << 32;
    for key in [BaseType::Integer, u64_bt()] {
        let members = [1, i128::from(gap) + 1];
        let function =
            permission_function(key.clone(), Init::Uninit, sparse_permission(&key, &members));
        let claims = sparse_claims(BASE, &members);
        let objects = [
            TrackedObject::owned_allocation(claims[0].base, 4),
            // This released hole is inside the enclosing span, but it is not
            // owned by either the precondition or the sparse postcondition.
            TrackedObject::allocation(BASE + gap * 2, 4).released(),
            TrackedObject::owned_allocation(claims[1].base, 4),
        ];
        let memory = Memory {
            inaccessible: true,
            ..Memory::default()
        };
        assert_eq!(
            check_postcondition(
                &SpecModule::default(),
                &function,
                PostState::new(bindings(BASE), 0, &[], &memory)
                    .with_objects(&objects)
                    .with_leak_check(true),
            ),
            PostVerdict::Passed,
            "{key:?}"
        );
        assert!(memory.reads.borrow().is_empty());
        assert!(memory.writes.borrow().is_empty());
    }
}

#[test]
fn sparse_permissions_skip_empty_branches_with_wrapping_strict_bounds() {
    let module = SpecModule::default();
    let base = BASE + 32;
    let regions = [MemoryRegion::heap(BASE, 64)];
    for (key, min, max, members) in [
        (u64_bt(), 0, i128::from(u64::MAX), [1, 3]),
        (BaseType::Bits(Sign::Signed, 4), -8, 7, [-8, 7]),
    ] {
        let index = var(&sym("i", 3), key.clone());
        let min = literal(min, &key);
        let max = literal(max, &key);
        let below_min = binary(
            BinOp::And,
            binary(BinOp::Le, min.clone(), index.clone()),
            binary(BinOp::Lt, index.clone(), min),
        );
        let above_max = binary(
            BinOp::And,
            binary(BinOp::Lt, max.clone(), index.clone()),
            binary(BinOp::Le, index, max),
        );
        let permission = binary(
            BinOp::Or,
            binary(BinOp::Or, below_min, above_max),
            sparse_permission(&key, &members),
        );
        let function = permission_function(key.clone(), Init::Init, permission);
        let incoming = sparse_bindings(base, &members);
        let memory = Memory::default();
        let claims = sparse_claims(base, &members);
        let accesses: Vec<_> = claims
            .iter()
            .map(|claim| (claim.base, claim.size))
            .collect();

        let checked = check_precondition_with_allocations(
            &module,
            &function,
            CandidateState::new(incoming.clone(), vec![], &regions, &memory),
        );
        assert_eq!(checked.verdict, PreVerdict::Passed, "{key:?}");
        assert_eq!(checked.heap_claims, claims, "{key:?}");
        assert_eq!(*memory.reads.borrow(), accesses, "{key:?}");

        memory.reads.borrow_mut().clear();
        assert_eq!(
            check_postcondition(
                &module,
                &function,
                PostState::new(incoming, 0, &regions, &memory)
                    .with_heap_claims(&checked.heap_claims)
                    .with_leak_check(true),
            ),
            PostVerdict::Passed,
            "{key:?}"
        );
        assert_eq!(*memory.reads.borrow(), accesses, "{key:?}");
    }
}

#[test]
fn an_unbounded_disjunct_remains_unsupported_without_accessing_memory() {
    let key = BaseType::Integer;
    let permission = binary(
        BinOp::Or,
        sparse_permission(&key, &[1]),
        binary(BinOp::Lt, literal(5, &key), var(&sym("i", 3), key.clone())),
    );
    let function = permission_function(key, Init::Init, permission);
    let regions = [MemoryRegion::heap(BASE, 24)];
    let memory = Memory::default();
    assert!(matches!(
        check_precondition(
            &SpecModule::default(),
            &function,
            CandidateState::new(sparse_bindings(BASE, &[]), vec![], &regions, &memory),
        ),
        PreVerdict::Unsupported(_)
    ));
    assert!(matches!(
        check_postcondition(
            &SpecModule::default(),
            &function,
            PostState::new(bindings(BASE), 0, &regions, &memory),
        ),
        PostVerdict::Unsupported(_)
    ));
    assert!(memory.reads.borrow().is_empty());
    assert!(memory.writes.borrow().is_empty());
}

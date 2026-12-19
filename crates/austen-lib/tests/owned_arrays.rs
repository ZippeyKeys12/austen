//! Whole-array ownership keeps its C shape through conversion and the wire.
//!
//! These cases start at the specification boundary: a generic map has no
//! drawable extent, while an Owned array does. Nonuniform element values make
//! reordered indices, lost nested shapes and partial object writes observable.

use austen_lib::gen_dsl::passes::{PassProfile, TransformError};
use austen_lib::gen_dsl::{
    BaseType, ChoiceTape, GenDef, IndexTerm, IntegerBaseType, IntegerType, LogicalConstraint,
    ParseOutput, ReconstructError, Region, Scalar, Sctype, Sign, Sym, Value, uintptr_bt,
};
use austen_lib::spec::{
    ArgType, CType, Conversion, ConvertError, Ensures, Field, FunctionLinkage, FunctionSpec, Init,
    Lat, Request, RequestName, SpecModule, TypeDef, transform,
};

const HEAP: Region = Region {
    base: 0x10000,
    size: 4096,
};

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn pointer() -> IndexTerm {
    IndexTerm::sym(sym("p", 10), BaseType::Loc(None))
}

fn int_ct() -> Sctype {
    Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int))
}

fn bool_ct() -> Sctype {
    Sctype::Integer(IntegerType::Bool)
}

fn array_ct(element: Sctype, length: usize) -> Sctype {
    Sctype::Array(Box::new(element), Some(length))
}

fn index(n: u64) -> IndexTerm {
    IndexTerm::num_lit(n.into(), &uintptr_bt()).unwrap()
}

fn owned(ct: &Sctype, initialization: Init) -> Request {
    Request::P {
        name: RequestName::Owned(ct.clone(), initialization),
        pointer: pointer(),
        iargs: vec![],
    }
}

fn take(request: Request, bt: BaseType) -> Lat<()> {
    Lat::Resource((sym("storage", 20), (request, bt)), Box::new(Lat::I(())))
}

fn module(lat: Lat<()>) -> SpecModule {
    SpecModule {
        filename: "owned_arrays.c".into(),
        next_sym: Some(1000),
        functions: vec![FunctionSpec {
            name: "owned_array".into(),
            generator: None,
            linkage: FunctionLinkage::External,
            params: vec![Field {
                name: "p".into(),
                ty: CType::Pointer {
                    pointee: Box::new(CType::Void),
                },
            }],
            ret: CType::Void,
            internal: Some(ArgType::Computational(
                (sym("p", 10), BaseType::Loc(None)),
                Box::new(ArgType::L(lat)),
            )),
            ensures: Ensures::assert_true(sym("return", 99)),
        }],
        ..SpecModule::default()
    }
}

fn direct_module(ct: &Sctype, init: Init) -> SpecModule {
    module(take(
        owned(ct, init),
        ct.to_base_type().expect("an array has a storage type"),
    ))
}

fn converted(module: &SpecModule) -> Conversion {
    transform(module, PassProfile::NONE).expect("convert the owned array")
}

fn wire(conversion: &Conversion) -> &GenDef {
    conversion
        .wire
        .generator(&conversion.functions[0].generator)
        .expect("the converted function has a wire definition")
}

fn tape(address: u64, draws: &[(i128, u16)]) -> ChoiceTape {
    let mut tape = ChoiceTape::new();
    tape.push(i128::from(address), 64);
    for &(value, width) in draws {
        tape.push(value, width);
    }
    tape
}

fn round_trip(conversion: &Conversion, tape: &ChoiceTape, heap: Region) -> ParseOutput {
    let def = wire(conversion);
    let tree = def
        .reconstruct_in(&conversion.wire, tape)
        .expect("the complete tape reconstructs its array tree");
    let encoded = def
        .translate_in(&conversion.wire, &tree)
        .expect("the reconstructed tree linearizes against the retained wire");
    assert_eq!(&encoded, tape, "each element keeps its position and width");
    assert_eq!(
        def.reconstruct_in(&conversion.wire, &encoded).unwrap(),
        tree,
        "replay reconstructs the identical indexed choices"
    );
    def.parse_in(&conversion.wire, Some(heap), &encoded)
        .expect("the same tape materializes the complete owned object")
}

fn scalar(value: i128) -> Value {
    Value::Scalar(Scalar::bits(Sign::Signed, 32, value).unwrap())
}

fn finite_map(values: impl IntoIterator<Item = Value>) -> Value {
    Value::Map {
        entries: values
            .into_iter()
            .enumerate()
            .map(|(index, value)| (index as i128, value))
            .collect(),
        default: None,
    }
}

fn ints(values: &[i32]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|value| value.to_le_bytes())
        .collect()
}

#[test]
fn direct_owned_arrays_preserve_values_and_one_complete_write() {
    let ct = array_ct(int_ct(), 2);
    for initialization in [Init::Init, Init::Uninit] {
        let conversion = converted(&direct_module(&ct, initialization));
        let parsed = round_trip(&conversion, &tape(HEAP.base, &[(-17, 32), (29, 32)]), HEAP);
        assert_eq!(parsed.args(), Some(vec![i128::from(HEAP.base)]));
        assert_eq!(
            parsed.env.get(&sym("storage", 20)),
            Some(&finite_map([scalar(-17), scalar(29)]))
        );
        assert_eq!(parsed.writes.len(), 1, "ownership remains whole-object");
        assert_eq!(parsed.writes[0].addr, HEAP.base);
        assert_eq!(parsed.writes[0].bytes, ints(&[-17, 29]));
    }
}

#[test]
fn nested_owned_arrays_keep_both_extents_and_row_major_values() {
    let ct = array_ct(array_ct(int_ct(), 2), 2);
    let conversion = converted(&direct_module(&ct, Init::Init));
    let parsed = round_trip(
        &conversion,
        &tape(HEAP.base, &[(3, 32), (-5, 32), (13, 32), (-17, 32)]),
        HEAP,
    );
    assert_eq!(
        parsed.env.get(&sym("storage", 20)),
        Some(&finite_map([
            finite_map([scalar(3), scalar(-5)]),
            finite_map([scalar(13), scalar(-17)]),
        ]))
    );
    assert_eq!(parsed.writes.len(), 1);
    assert_eq!(parsed.writes[0].bytes, ints(&[3, -5, 13, -17]));
}

#[test]
fn iterated_owned_arrays_keep_each_complete_element_claim() {
    let ct = array_ct(int_ct(), 2);
    let q = sym("i", 30);
    let i = IndexTerm::sym(q.clone(), uintptr_bt());
    let request = Request::Q {
        name: RequestName::Owned(ct.clone(), Init::Init),
        pointer: pointer(),
        q: (q, uintptr_bt()),
        step: ct.clone(),
        permission: IndexTerm::and2(
            IndexTerm::le(index(0), i.clone()),
            IndexTerm::lt(i, index(2)),
        ),
        iargs: vec![],
    };
    let module = module(take(
        request,
        BaseType::make_map(uintptr_bt(), ct.to_base_type().unwrap()),
    ));
    let conversion = converted(&module);
    let parsed = round_trip(
        &conversion,
        &tape(HEAP.base, &[(7, 32), (-11, 32), (19, 32), (-23, 32)]),
        HEAP,
    );
    assert_eq!(
        parsed.env.get(&sym("storage", 20)),
        Some(&finite_map([
            finite_map([scalar(7), scalar(-11)]),
            finite_map([scalar(19), scalar(-23)]),
        ]))
    );
    assert_eq!(parsed.writes.len(), 2);
    for (write, (offset, values)) in parsed.writes.iter().zip([(0, [7, -11]), (8, [19, -23])]) {
        assert_eq!(write.addr, HEAP.base + offset);
        assert_eq!(write.bytes, ints(&values));
    }
}

#[test]
fn owned_arrays_of_structs_keep_member_order_padding_and_element_stride() {
    let tag = sym("Cell", 50);
    let ct = array_ct(Sctype::Struct(tag.clone()), 2);
    let mut module = direct_module(&ct, Init::Init);
    module.types.push(TypeDef {
        name: "Cell".into(),
        tag: Some(tag.clone()),
        fields: vec![
            Field {
                name: "tag".into(),
                ty: CType::Int {
                    bits: 8,
                    signed: false,
                },
            },
            Field {
                name: "value".into(),
                ty: CType::Int {
                    bits: 32,
                    signed: true,
                },
            },
        ],
    });
    let conversion = converted(&module);
    // CN's struct recipe draws its last member first, inside each index.
    let parsed = round_trip(
        &conversion,
        &tape(HEAP.base, &[(-0x10203, 32), (7, 8), (0x40506, 32), (11, 8)]),
        HEAP,
    );
    let mut expected = vec![7, 0, 0, 0];
    expected.extend_from_slice(&(-0x10203i32).to_le_bytes());
    expected.extend_from_slice(&[11, 0, 0, 0]);
    expected.extend_from_slice(&0x40506i32.to_le_bytes());
    assert_eq!(parsed.writes.len(), 1);
    assert_eq!(parsed.writes[0].bytes, expected);
    let Value::Map { entries, default } = parsed.env.get(&sym("storage", 20)).unwrap() else {
        panic!("the standalone C array remains a map value")
    };
    assert!(default.is_none());
    assert_eq!(entries.len(), 2);
    for ((index, value), (wanted_index, wanted_tag, wanted_value)) in
        entries.iter().zip([(0, 7, -0x10203), (1, 11, 0x40506)])
    {
        assert_eq!(*index, wanted_index);
        let Value::Struct {
            tag: actual,
            fields,
        } = value
        else {
            panic!("an array element retains its struct value")
        };
        assert_eq!(actual, &tag);
        assert_eq!(fields[0].0.as_str(), "tag");
        assert_eq!(fields[0].1.as_int(), Some(wanted_tag));
        assert_eq!(fields[1].0.as_str(), "value");
        assert_eq!(fields[1].1.as_int(), Some(wanted_value));
    }
}

#[test]
fn an_empty_owned_array_spends_no_element_bytes_and_claims_no_storage() {
    let ct = array_ct(int_ct(), 0);
    let conversion = converted(&direct_module(&ct, Init::Init));
    // Existing zero-size ownership permits any non-NULL address, including
    // one outside the supplied heap; it never authorizes backing storage.
    let outside = HEAP.base + HEAP.size + 16;
    let parsed = round_trip(&conversion, &tape(outside, &[]), HEAP);
    assert_eq!(parsed.args(), Some(vec![i128::from(outside)]));
    assert!(parsed.writes.is_empty());
    assert_eq!(parsed.env.get(&sym("storage", 20)), Some(&finite_map([])));
}

#[test]
fn whole_owned_array_extents_cannot_straddle_bounds_or_overlap() {
    let ct = array_ct(int_ct(), 2);
    let conversion = converted(&direct_module(&ct, Init::Init));
    let address = HEAP.base + HEAP.size - 4;
    assert_eq!(
        wire(&conversion)
            .parse_in(
                &conversion.wire,
                Some(HEAP),
                &tape(address, &[(2, 32), (3, 32)]),
            )
            .unwrap_err(),
        ReconstructError::AsgnOutOfBounds {
            addr: address,
            size: 8
        }
    );

    let mut second = owned(&ct, Init::Init);
    let Request::P { pointer: addr, .. } = &mut second else {
        unreachable!()
    };
    *addr = IndexTerm::array_shift(pointer(), int_ct(), index(1));
    let overlapping = Lat::Resource(
        (
            sym("storage", 20),
            (owned(&ct, Init::Init), ct.to_base_type().unwrap()),
        ),
        Box::new(Lat::Resource(
            (sym("second", 21), (second, ct.to_base_type().unwrap())),
            Box::new(Lat::I(())),
        )),
    );
    let conversion = converted(&module(overlapping));
    assert_eq!(
        wire(&conversion)
            .parse_in(
                &conversion.wire,
                Some(HEAP),
                &tape(HEAP.base, &[(2, 32), (3, 32), (5, 32), (7, 32)]),
            )
            .unwrap_err(),
        ReconstructError::AsgnOverlap {
            addr: HEAP.base + 4,
            size: 8
        }
    );
}

#[test]
fn an_owned_array_without_an_extent_stays_unsupported() {
    let ct = Sctype::Array(Box::new(int_ct()), None);
    assert_eq!(
        transform(&direct_module(&ct, Init::Init), PassProfile::NONE).unwrap_err(),
        ConvertError::Transform(TransformError::UnsizedArray)
    );
}

#[test]
fn a_generic_map_draw_does_not_acquire_an_invented_array_extent() {
    let map_bt = BaseType::make_map(uintptr_bt(), int_ct().to_base_type().unwrap());
    let value = IndexTerm::sym(sym("logical_map", 20), map_bt.clone());
    let module = module(Lat::Constraint(
        LogicalConstraint::T(IndexTerm::eq(value.clone(), value)),
        Box::new(Lat::I(())),
    ));
    let conversion = transform(&module, PassProfile::NONE).unwrap();
    assert_eq!(
        wire(&conversion)
            .reconstruct_in(&conversion.wire, &[])
            .unwrap_err(),
        ReconstructError::UnsupportedBaseType { bt: map_bt }
    );
}

#[test]
fn owned_bool_arrays_draw_one_bit_elements_that_always_render() {
    let ct = array_ct(bool_ct(), 3);
    assert_eq!(
        ct.to_base_type(),
        Some(BaseType::Map(
            Box::new(uintptr_bt()),
            Box::new(BaseType::Bool)
        )),
        "a _Bool element has logical type Bool"
    );
    let conversion = converted(&direct_module(&ct, Init::Init));
    let parsed = round_trip(
        &conversion,
        &tape(HEAP.base, &[(1, 1), (0, 1), (1, 1)]),
        HEAP,
    );
    assert_eq!(
        parsed.env.get(&sym("storage", 20)),
        Some(&finite_map(
            [true, false, true].map(|b| Value::Scalar(Scalar::Bool(b)))
        ))
    );
    assert_eq!(parsed.writes.len(), 1);
    assert_eq!(parsed.writes[0].bytes, vec![1, 0, 1]);
}

/// The hand-maintained export uses boolean projections and keeps its unsigned char byte.
#[test]
fn exported_bool_members_and_elements_keep_their_wire_types() {
    let spec = SpecModule::from_json(include_str!(
        "../../../fixtures/regressions/bool_objects/spec.json"
    ))
    .unwrap();
    let staged = austen_lib::spec::transform_staged_observed_with_options(
        spec.clone(),
        None,
        PassProfile::NONE,
        austen_lib::gen_dsl::passes::PassOptions::NONE,
        &mut |_, _, _| {},
    )
    .unwrap();
    assert_eq!(staged.spec, spec);
    let parsed = round_trip(
        &staged.conversion,
        &tape(HEAP.base, &[(0xa5, 8), (1, 1), (0, 1), (1, 1)]),
        HEAP,
    );
    assert_eq!(parsed.writes.len(), 1);
    assert_eq!(parsed.writes[0].bytes, [0xa5, 1, 0, 1]);
}

#[test]
fn iterated_owned_bool_takes_bind_boolean_elements() {
    let q = sym("i", 30);
    let i = IndexTerm::sym(q.clone(), uintptr_bt());
    let map_bt = BaseType::make_map(uintptr_bt(), BaseType::Bool);
    let storage = IndexTerm::sym(sym("storage", 20), map_bt.clone());
    let request = Request::Q {
        name: RequestName::Owned(bool_ct(), Init::Init),
        pointer: pointer(),
        q: (q, uintptr_bt()),
        step: bool_ct(),
        permission: IndexTerm::and2(
            IndexTerm::le(index(0), i.clone()),
            IndexTerm::lt(i, index(3)),
        ),
        iargs: vec![],
    };
    let lat = Lat::Resource(
        (sym("storage", 20), (request, map_bt)),
        Box::new(Lat::Constraint(
            LogicalConstraint::T(IndexTerm::map_get(storage, index(1))),
            Box::new(Lat::I(())),
        )),
    );
    let conversion = converted(&module(lat));
    let parsed = round_trip(
        &conversion,
        &tape(HEAP.base, &[(0, 1), (1, 1), (1, 1)]),
        HEAP,
    );
    assert_eq!(
        parsed.env.get(&sym("storage", 20)),
        Some(&finite_map(
            [false, true, true].map(|b| Value::Scalar(Scalar::Bool(b)))
        ))
    );
    let bytes: Vec<_> = parsed.writes.iter().map(|w| w.bytes.clone()).collect();
    assert_eq!(bytes, [vec![0], vec![1], vec![1]]);
}

#[test]
fn stale_byte_annotations_on_bool_takes_are_rejected() {
    let byte = BaseType::Bits(Sign::Unsigned, 8);
    for (ct, actual) in [
        (bool_ct(), byte.clone()),
        (
            array_ct(bool_ct(), 3),
            BaseType::make_map(uintptr_bt(), byte),
        ),
    ] {
        let error = transform(
            &module(take(owned(&ct, Init::Init), actual.clone())),
            PassProfile::NONE,
        )
        .unwrap_err();
        assert_eq!(
            error,
            ConvertError::BoolBindingType {
                binder: sym("storage", 20),
                expected: ct.to_base_type().unwrap(),
                actual,
            }
        );
    }
}

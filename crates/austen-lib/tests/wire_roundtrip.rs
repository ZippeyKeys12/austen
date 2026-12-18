//! The encoded input is a function selector, size selector, then choice tape,
//! with no metadata frame around them. LibAFL must ship already-encoded bytes
//! unchanged.

use austen_lib::wire::{AustenInput, InputParts, TestCaseSize};
use libafl::inputs::HasTargetBytes;
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;

proptest! {
    // Both Cargo workspaces run this integration test from the same source.
    // Look beside it for seeds instead of searching ancestors for a crate root.
    #![proptest_config(ProptestConfig::with_failure_persistence(
        FileFailurePersistence::WithSource("proptest-regressions")
    ))]

    /// Raw external/replay bytes cross with no added header, padding, or
    /// reordering.
    #[test]
    fn raw_target_bytes_cross_unchanged(bytes in prop::collection::vec(any::<u8>(), 0..256)) {
        let input = AustenInput::from_bytes(bytes.clone());
        prop_assert_eq!(input.as_bytes(), &bytes[..]);
        prop_assert_eq!(&*input.target_bytes(), &bytes[..]);
    }

    /// Internal construction round-trips all three public input parts.
    #[test]
    fn structured_target_bytes_round_trip(
        function in any::<u8>(),
        size in TestCaseSize::MIN.get()..=TestCaseSize::MAX.get(),
        tape in prop::collection::vec(any::<u8>(), 0..256),
    ) {
        let size = TestCaseSize::new(size).unwrap();
        let input = AustenInput::from_parts(function, size, tape.clone());
        let mut expected = vec![function];
        expected.extend_from_slice(&u32::try_from(size.get() - 1).unwrap().to_le_bytes());
        expected.extend_from_slice(&tape);
        prop_assert_eq!(input.as_bytes(), &expected[..]);
        prop_assert_eq!(&*input.target_bytes(), &expected[..]);
        prop_assert_eq!(
            input.parts(),
            Ok(InputParts {
                function_id: function,
                test_case_size: size,
                choice_tape: tape.as_slice(),
            })
        );
    }
}

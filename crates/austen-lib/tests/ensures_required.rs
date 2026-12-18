//! The input schema has one spelling for a postcondition: an explicit
//! `ensures` chain. Exporters represent a missing source clause as `assert
//! true`; omission and JSON null are malformed rather than alternate runtime
//! states.

use austen_lib::spec::SpecModule;

const PREFIX: &str = r#"{
  "functions": [{
    "name": "subject",
    "return": { "kind": "void" }"#;

#[test]
fn a_missing_ensures_is_rejected_at_the_spec_input_boundary() {
    let json = format!("{PREFIX}}}]}}");
    assert!(SpecModule::from_json(&json).is_err());
}

#[test]
fn a_null_ensures_is_rejected_at_the_spec_input_boundary() {
    let json = format!("{PREFIX}, \"ensures\": null}}]}}");
    assert!(SpecModule::from_json(&json).is_err());
}

#[test]
fn an_explicit_trivial_ensures_is_accepted() {
    let json = format!(
        r#"{PREFIX},
    "ensures": {{
      "var": [{{ "name": "return", "num": 0 }}, "Unit"],
      "body": {{
        "Constraint": [
          {{ "T": {{ "term": {{ "Const": {{ "Bool": true }} }}, "bt": "Bool" }} }},
          {{ "I": null }}
        ]
      }}
    }}
  }}]
}}"#
    );
    let module = SpecModule::from_json(&json).expect("explicit assert true parses");
    assert!(module.functions[0].ensures.is_assert_true());
}

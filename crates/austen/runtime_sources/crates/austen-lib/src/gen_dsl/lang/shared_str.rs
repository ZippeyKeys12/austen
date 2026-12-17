use std::sync::Arc;

use serde::{Deserialize, Deserializer, de};

pub(super) fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Arc<str>, D::Error> {
    struct Name;

    impl de::Visitor<'_> for Name {
        type Value = Arc<str>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a string")
        }

        fn visit_str<E: de::Error>(self, name: &str) -> Result<Self::Value, E> {
            Ok(Arc::from(name))
        }

        fn visit_bytes<E: de::Error>(self, bytes: &[u8]) -> Result<Self::Value, E> {
            let name = std::str::from_utf8(bytes)
                .map_err(|_| E::invalid_value(de::Unexpected::Bytes(bytes), &self))?;
            self.visit_str(name)
        }
    }

    d.deserialize_str(Name)
}

pub(super) fn optional<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Arc<str>>, D::Error> {
    #[derive(Deserialize)]
    #[serde(transparent)]
    struct Name(#[serde(deserialize_with = "deserialize")] Arc<str>);

    Ok(Option::<Name>::deserialize(d)?.map(|name| name.0))
}

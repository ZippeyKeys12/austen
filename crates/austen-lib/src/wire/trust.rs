pub const TRUST_ENV: &str = "AUSTEN_TRUST";

stable_tokens! {
    #[derive(Default)]
    pub enum Trust {
        #[default]
        Checked => "checked",
        Producer => "producer",
    }
    no serde;
}

impl Trust {
    pub fn parse(name: &str) -> Result<Trust, UnknownTrust> {
        Self::from_token(name).ok_or_else(|| UnknownTrust {
            given: name.to_owned(),
        })
    }

    pub fn from_env() -> Result<Trust, UnknownTrust> {
        match std::env::var(TRUST_ENV) {
            Ok(name) => Trust::parse(&name),
            Err(_) => Ok(Trust::default()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error(
    "unknown {TRUST_ENV} `{given}`: expected one of {}",
    Trust::TOKENS.join(", ")
)]
pub struct UnknownTrust {
    pub given: String,
}

use std::sync::Arc;

use serde::{Deserialize, Serialize};

use crate::gen_dsl::lang::sym::Sym;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Id(#[serde(deserialize_with = "super::shared_str::deserialize")] pub Arc<str>);

impl Id {
    pub fn new(name: impl AsRef<str>) -> Self {
        Id(Arc::from(name.as_ref()))
    }

    pub fn of_sym(sym: &Sym) -> Self {
        Id(sym.pp_arc())
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

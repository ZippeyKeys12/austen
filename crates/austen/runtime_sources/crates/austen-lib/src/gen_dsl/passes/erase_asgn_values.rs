use super::TransformError;
use crate::gen_dsl::{DefaultChoice, GenTerm, GenTermKind, IndexTerm};

pub(super) fn erase_asgn_values(body: GenTerm) -> Result<GenTerm, TransformError> {
    body.map_pre(&mut |mut node| {
        if let GenTermKind::Asgn { ct, value, .. } = &mut node.term
            && let Some(ty) = ct.to_base_type()
            && DefaultChoice::validate_type(&ty).is_ok()
        {
            *value = IndexTerm::input_default(ty);
        }
        Ok(node)
    })
}

pub trait OwnershipLogic {
    type Address: Clone;
    type Owner;
    type Condition;

    fn le(&self, left: Self::Address, right: Self::Address) -> Self::Condition;
    fn lt(&self, left: Self::Address, right: Self::Address) -> Self::Condition;
    fn same_owner(&self, left: Self::Owner, right: Self::Owner) -> Self::Condition;
    fn and(&self, left: Self::Condition, right: Self::Condition) -> Self::Condition;
    fn or(&self, left: Self::Condition, right: Self::Condition) -> Self::Condition;
}

pub fn extent_fits<L: OwnershipLogic>(
    logic: &L,
    first: L::Address,
    end: L::Address,
    object_base: L::Address,
    object_end: L::Address,
) -> L::Condition {
    logic.and(logic.le(object_base, first), logic.le(end, object_end))
}

pub fn root_fits<L: OwnershipLogic>(
    logic: &L,
    root: L::Address,
    object_base: L::Address,
    object_end: L::Address,
    allow_one_past: bool,
) -> L::Condition {
    let lower = logic.le(object_base, root.clone());
    let upper = if allow_one_past {
        logic.le(root, object_end)
    } else {
        logic.lt(root, object_end)
    };
    logic.and(lower, upper)
}

pub fn owners_agree<L: OwnershipLogic>(
    logic: &L,
    prior_unclaimed: L::Condition,
    prior: L::Owner,
    owner: L::Owner,
) -> L::Condition {
    logic.or(prior_unclaimed, logic.same_owner(prior, owner))
}

pub struct Concrete;

impl OwnershipLogic for Concrete {
    type Address = u64;
    type Owner = u64;
    type Condition = bool;

    fn le(&self, left: u64, right: u64) -> bool {
        left <= right
    }

    fn lt(&self, left: u64, right: u64) -> bool {
        left < right
    }

    fn same_owner(&self, left: u64, right: u64) -> bool {
        left == right
    }

    fn and(&self, left: bool, right: bool) -> bool {
        left && right
    }

    fn or(&self, left: bool, right: bool) -> bool {
        left || right
    }
}

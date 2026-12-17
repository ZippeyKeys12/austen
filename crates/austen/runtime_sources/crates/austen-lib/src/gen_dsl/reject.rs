use strum::IntoEnumIterator;

stable_tokens! {
    pub enum RejectReason {
        AssertFailed => "assert-failed",
        AssertUnevaluatable => "assert-unevaluatable",
        AssertForall => "assert-forall",
        ScopeKey => "scope-key",
        IteCond => "ite-cond",
        CallDepth => "call-depth",
        RecursionBudget => "recursion-budget",
        CallArg => "call-arg",
        MapBound => "map-bound",
        AsgnUnevaluatable => "asgn-unevaluatable",
        AsgnOutOfBounds => "asgn-out-of-bounds",
        AsgnOverlap => "asgn-overlap",
        PointerCapacity => "pointer-capacity",
        GeneratorTimeout => "generator-timeout",
        LetExhausted => "let-exhausted",
        RepairCapacity => "repair-capacity",
        SearchBudget => "search-budget",
        PathUnsat => "path-unsat",
        SolverUnknown => "solver-unknown",
        SolverUnsupported => "solver-unsupported",
        ModelInvalid => "model-invalid",
    }
    no serde;
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RejectTally([u64; RejectReason::COUNT]);

impl RejectTally {
    pub fn bump(&mut self, reason: RejectReason) {
        self.0[reason as usize] += 1;
    }

    pub fn get(&self, reason: RejectReason) -> u64 {
        self.0[reason as usize]
    }

    pub fn total(&self) -> u64 {
        self.0.iter().sum()
    }

    pub fn since(&self, before: &Self) -> Self {
        let mut delta = *self;
        for (into, from) in delta.0.iter_mut().zip(before.0) {
            *into = into.saturating_sub(from);
        }
        delta
    }

    pub fn nonzero(&self) -> Vec<(&'static str, u64)> {
        RejectReason::iter()
            .filter(|r| self.get(*r) > 0)
            .map(|r| (r.token(), self.get(r)))
            .collect()
    }
}

impl std::ops::AddAssign for RejectTally {
    fn add_assign(&mut self, other: Self) {
        for (into, from) in self.0.iter_mut().zip(other.0) {
            *into += from;
        }
    }
}

use austen_lib::gen_dsl::choice::translate::{ConstraintError, check_constraint_with_evaluator};
use austen_lib::gen_dsl::{
    Env, EnvMark, Evaluator, GenModule, HeapMark, IndexTerm, LogicalConstraint, MarkedHeap, Scalar,
    Sym, Value, WriteSpans,
};

use super::ResourceClaim;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Precheck {
    #[default]
    Passed,
    Failed,
    AssertUnevaluatable,
}

impl Precheck {
    pub(crate) fn passed(self) -> bool {
        self == Self::Passed
    }
}

#[derive(Default)]
pub(super) struct SkewCheck {
    env: Env,
    writes: MarkedHeap,
    verdict: Precheck,
}

#[derive(Clone, Copy)]
pub(super) struct Mark {
    env: EnvMark,
    writes: HeapMark,
    verdict: Precheck,
}

impl SkewCheck {
    pub(super) fn passed(&self) -> bool {
        self.verdict.passed()
    }

    pub(super) fn verdict(&self) -> Precheck {
        self.verdict
    }

    pub(super) fn mark(&self) -> Mark {
        Mark {
            env: self.env.mark(),
            writes: self.writes.save(),
            verdict: self.verdict,
        }
    }

    pub(super) fn rewind(&mut self, mark: Mark) {
        self.env.rewind(mark.env);
        self.writes.restore(mark.writes);
        self.verdict = mark.verdict;
    }

    pub(super) fn bind(&mut self, sym: &Sym, value: Option<&Value>) {
        if self.passed() {
            match value {
                Some(value) => self.env.insert(sym, value.clone()),
                None => self.verdict = Precheck::Failed,
            }
        }
    }

    pub(super) fn define(&mut self, sym: &Sym, term: &IndexTerm, evaluator: &Evaluator<'_>) {
        if self.passed() {
            match evaluator.eval(term, &self.env) {
                Some(value) => self.env.insert(sym, value),
                None => self.verdict = Precheck::Failed,
            }
        }
    }

    pub(super) fn constraint_with_evaluator(
        &mut self,
        constraint: &LogicalConstraint,
        ctx: &GenModule,
        evaluator: &Evaluator<'_>,
    ) {
        if self.passed() {
            self.verdict =
                match check_constraint_with_evaluator(constraint, &self.env, ctx, evaluator) {
                    Ok(()) => Precheck::Passed,
                    Err(ConstraintError::Failed) => Precheck::Failed,
                    Err(ConstraintError::Unevaluatable) => Precheck::AssertUnevaluatable,
                };
        }
    }

    pub(super) fn pin_with_evaluator(
        &mut self,
        pin: &IndexTerm,
        _ctx: &GenModule,
        evaluator: &Evaluator<'_>,
    ) {
        if self.passed() && evaluator.eval(pin, &self.env).and_then(|v| v.as_bool()) != Some(true) {
            self.verdict = Precheck::Failed;
        }
    }

    pub(super) fn resource_with_evaluator(
        &mut self,
        claim: &ResourceClaim,
        write_spans: &WriteSpans,
        evaluator: &Evaluator<'_>,
    ) {
        if self.passed() && self.check_resource(claim, write_spans, evaluator).is_none() {
            self.verdict = Precheck::Failed;
        }
    }

    fn check_resource(
        &mut self,
        claim: &ResourceClaim,
        write_spans: &WriteSpans,
        evaluator: &Evaluator<'_>,
    ) -> Option<()> {
        if !evaluator.eval(&claim.active, &self.env)?.as_bool()? {
            return Some(());
        }
        let address = |term| match evaluator.eval(term, &self.env)?.as_scalar()? {
            Scalar::Pointer { addr, .. } => Some(addr),
            _ => None,
        };
        let first = address(&claim.first_addr)?;
        let last = address(&claim.last_addr)?;
        let extent = write_spans.admit(first, last, claim.tail_bytes)?;
        if extent.size == 0 {
            return Some(());
        }
        self.writes.mark(extent).ok()?;
        Some(())
    }
}

use std::slice::Iter;

use austen_lib::gen_dsl::{
    BinOp, GenModule, Id, IndexTerm, LazyEvaluator, LogicalConstraint, Sym, Term,
};
use z3::ast::{Ast, Bool};

use crate::smt::{Env, SmtError, SmtExpr, Translator};

const WORK_LIMIT: usize = 100_000;
const REPLACEMENT_LIMIT: usize = 256;

enum ScanFrame<'a> {
    Terms(Iter<'a, IndexTerm>),
    Fields(Iter<'a, (Id, IndexTerm)>),
}

impl<'a> ScanFrame<'a> {
    fn next_term(pending: &mut Vec<Self>) -> Option<&'a IndexTerm> {
        while let Some(frame) = pending.last_mut() {
            let term = match frame {
                Self::Terms(terms) => terms.next_back(),
                Self::Fields(fields) => fields.next_back().map(|(_, term)| term),
            };
            if term.is_some() {
                return term;
            }
            pending.pop();
        }
        None
    }
}

pub(super) struct Reducer<'a> {
    evaluator: LazyEvaluator<'a>,
    scan_work: usize,
    replacements_left: usize,
}

impl<'a> Reducer<'a> {
    pub(super) fn new(module: &'a GenModule) -> Self {
        Self {
            evaluator: LazyEvaluator::new(module.declarations(), WORK_LIMIT),
            scan_work: WORK_LIMIT,
            replacements_left: REPLACEMENT_LIMIT,
        }
    }

    pub(super) fn translate_constraint(
        &mut self,
        translator: &mut Translator<'_>,
        env: &Env<'_>,
        constraint: &'a LogicalConstraint,
    ) -> Result<Bool, SmtError> {
        let LogicalConstraint::T(term) = constraint else {
            return translator.constraint(env, constraint);
        };
        self.translate_term(translator, env, term)?.expect_bool()
    }

    fn active(&self) -> bool {
        self.evaluator.has_work() && self.scan_work > 0 && self.replacements_left > 0
    }

    pub(super) fn bind_definition(&mut self, sym: &Sym, value: &'a IndexTerm) {
        if self.active() {
            self.evaluator.bind_root(sym, value);
        }
    }

    pub(super) fn translate_term(
        &mut self,
        translator: &mut Translator<'_>,
        env: &Env<'_>,
        term: &'a IndexTerm,
    ) -> Result<SmtExpr, SmtError> {
        if !self.active() {
            return translator.term(env, term);
        }
        let (translated, mut observed) = translator.term_with_root_applications(
            env,
            term,
            self.scan_work,
            LazyEvaluator::supports_scalar,
        )?;
        let remaining = self.scan_work - observed.len().max(1);
        let mut replacements = Vec::new();
        if !observed.is_empty() {
            for term in self.applications(term) {
                if !self.evaluator.has_work() || observed.is_empty() || self.replacements_left == 0
                {
                    break;
                }
                if let Some(expr) = observed.take(term)
                    && let Some(value) = self.evaluator.reduce(term)
                    && let Ok(value) = translator.term(env, &value)
                    && expr.bt() == value.bt()
                    && expr.ast().get_sort() == value.ast().get_sort()
                {
                    replacements.push((expr.into_ast(), value.into_ast()));
                    self.replacements_left -= 1;
                }
            }
        }
        self.scan_work = self.scan_work.min(remaining);
        if replacements.is_empty() {
            return Ok(translated);
        }
        let pairs: Vec<_> = replacements
            .iter()
            .map(|(call, value)| (call, value))
            .collect();
        Ok(SmtExpr::new(
            translated.ast().substitute(&pairs),
            translated.bt().clone(),
        ))
    }

    fn applications(&mut self, term: &'a IndexTerm) -> Vec<&'a IndexTerm> {
        use ScanFrame::{Fields, Terms};
        let one = |term| Terms(std::slice::from_ref(term).iter());

        let mut applications = Vec::new();
        let mut pending = vec![one(term)];
        while self.evaluator.has_work()
            && self.scan_work > 0
            && let Some(term) = ScanFrame::next_term(&mut pending)
        {
            self.scan_work -= 1;
            match &term.term {
                Term::Apply(name, args) => {
                    if !self.evaluator.has_function_body(name, args.len()) {
                        continue;
                    }
                    if LazyEvaluator::supports_scalar(&term.bt) {
                        applications.push(term);
                    }
                    pending.push(Terms(args.iter()));
                }
                Term::Tuple(args) => pending.push(Terms(args.iter())),
                Term::Constructor(_, fields) | Term::Struct(_, fields) | Term::Record(fields) => {
                    pending.push(Fields(fields.iter()));
                }
                Term::Unop(_, t)
                | Term::Cast(_, t)
                | Term::WrapI(_, t)
                | Term::NthTuple(_, t)
                | Term::RecordMember(t, _)
                | Term::StructMember(t, _) => pending.push(one(t)),
                Term::Binop(BinOp::And | BinOp::Or | BinOp::Implies, condition, _)
                | Term::Ite(condition, _, _) => {
                    pending.push(one(condition));
                }
                Term::Binop(_, a, b) => pending.extend([one(a), one(b)]),
                Term::Let((_, value), _) => pending.push(one(value)),
                Term::Match(scrutinee, _) => pending.push(one(scrutinee)),
                _ => {}
            }
        }
        applications
    }
}

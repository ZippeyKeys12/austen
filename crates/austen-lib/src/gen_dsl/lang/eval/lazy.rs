use std::cell::RefCell;
use std::collections::{BTreeMap, btree_map::Entry};
use std::rc::Rc;

use super::MAX_EVAL_DEPTH;
use super::{BaseType, BinOp, Const, Evaluator, GenDeclarations, Id, IndexTerm, Sym, SymMap, Term};
use crate::gen_dsl::lang::index_term::{Pattern, PatternKind};
use crate::gen_dsl::lang::logical_function::LogicalFunctionDef;

const SCALAR_BITS: u64 = 4096;

type Thunk<'a> = Rc<Suspended<'a>>;

struct Suspended<'a> {
    term: &'a IndexTerm,
    scope: Rc<Scope<'a>>,
    memo: RefCell<Memo>,
}

enum Memo {
    Fresh,
    Active,
    Done(Option<Reduced>),
}

fn suspend<'a>(term: &'a IndexTerm, scope: &Rc<Scope<'a>>) -> Thunk<'a> {
    Rc::new(Suspended {
        term,
        scope: Rc::clone(scope),
        memo: RefCell::new(Memo::Fresh),
    })
}

struct Scope<'a> {
    parent: Option<Rc<Scope<'a>>>,
    bindings: BTreeMap<&'a Sym, Thunk<'a>>,
    root_bindings: bool,
}

impl<'a> Scope<'a> {
    fn root() -> Self {
        Self {
            parent: None,
            bindings: BTreeMap::new(),
            root_bindings: true,
        }
    }

    fn lookup(&self, sym: &Sym) -> Option<Thunk<'a>> {
        let mut scope = Some(self);
        while let Some(frame) = scope {
            if let Some(value) = frame.bindings.get(sym) {
                return Some(Rc::clone(value));
            }
            scope = frame.parent.as_deref();
        }
        None
    }

    fn extend(parent: &Rc<Self>, bindings: BTreeMap<&'a Sym, Thunk<'a>>) -> Rc<Self> {
        Rc::new(Self {
            parent: Some(Rc::clone(parent)),
            bindings,
            root_bindings: parent.root_bindings,
        })
    }
}

#[derive(Clone)]
enum Reduced {
    Literal(IndexTerm),
    Constructor(usize),
}

impl Reduced {
    fn into_literal(self) -> Option<IndexTerm> {
        match self {
            Self::Literal(value) => Some(value),
            Self::Constructor(_) => None,
        }
    }
}

struct Constructor<'a> {
    name: &'a Sym,
    fields: BTreeMap<&'a Id, Thunk<'a>>,
}

pub struct LazyEvaluator<'a> {
    declarations: GenDeclarations<'a>,
    functions: BTreeMap<&'a Sym, Option<&'a LogicalFunctionDef>>,
    evaluator: Evaluator<'a>,
    root: Rc<Scope<'a>>,
    bindings: SymMap<Thunk<'a>>,
    constructors: Vec<Constructor<'a>>,
    work: usize,
    depth_limit_hits: usize,
}

impl Drop for LazyEvaluator<'_> {
    fn drop(&mut self) {
        while self.constructors.pop().is_some() {}
    }
}

impl<'a> LazyEvaluator<'a> {
    pub fn new(declarations: GenDeclarations<'a>, work: usize) -> Self {
        Self {
            declarations,
            functions: BTreeMap::new(),
            evaluator: Evaluator::from_declarations(declarations),
            root: Rc::new(Scope::root()),
            bindings: SymMap::new(),
            constructors: Vec::new(),
            work,
            depth_limit_hits: 0,
        }
    }

    pub fn supports_scalar(bt: &BaseType) -> bool {
        match bt {
            BaseType::Bool | BaseType::Integer => true,
            BaseType::Bits(_, width) => (1..=SCALAR_BITS).contains(&u64::from(*width)),
            _ => false,
        }
    }

    pub fn has_work(&self) -> bool {
        self.work > 0
    }

    pub fn has_function_body(&mut self, name: &'a Sym, arity: usize) -> bool {
        self.function_body(name, arity).is_some()
    }

    pub fn bind_root(&mut self, sym: &Sym, value: &'a IndexTerm) {
        self.bindings
            .entry(sym.clone())
            .or_insert_with(|| suspend(value, &self.root));
    }

    pub fn reduce(&mut self, term: &'a IndexTerm) -> Option<IndexTerm> {
        let root = Rc::clone(&self.root);
        let value = self.literal_now(term, &root, 0)?;
        (value.bt == term.bt).then_some(value)
    }

    fn function_body(
        &mut self,
        name: &'a Sym,
        arity: usize,
    ) -> Option<(&'a LogicalFunctionDef, &'a IndexTerm)> {
        let function = (*self
            .functions
            .entry(name)
            .or_insert_with(|| self.declarations.find_function(name)))?;
        if function.args.len() != arity {
            return None;
        }
        Some((function, function.body.as_ref()?.term()))
    }

    fn enter(&mut self, depth: usize) -> Option<()> {
        if depth >= MAX_EVAL_DEPTH {
            self.depth_limit_hits += 1;
            return None;
        }
        self.work = self.work.checked_sub(1)?;
        Some(())
    }

    fn eval(&mut self, thunk: &Thunk<'a>, depth: usize) -> Option<Reduced> {
        self.enter(depth)?;
        match &*thunk.memo.borrow() {
            Memo::Done(value) => return value.clone(),
            Memo::Active => return None,
            Memo::Fresh => {}
        }
        *thunk.memo.borrow_mut() = Memo::Active;
        let depth_limit_hits = self.depth_limit_hits;
        let value = self.eval_term(thunk.term, &thunk.scope, depth + 1);
        *thunk.memo.borrow_mut() = if value.is_none() && self.depth_limit_hits != depth_limit_hits {
            Memo::Fresh
        } else {
            Memo::Done(value.clone())
        };
        value
    }

    fn eval_now(
        &mut self,
        term: &'a IndexTerm,
        scope: &Rc<Scope<'a>>,
        depth: usize,
    ) -> Option<Reduced> {
        self.enter(depth)?;
        self.eval_term(term, scope, depth + 1)
    }

    fn literal_now(
        &mut self,
        term: &'a IndexTerm,
        scope: &Rc<Scope<'a>>,
        depth: usize,
    ) -> Option<IndexTerm> {
        self.eval_now(term, scope, depth)?.into_literal()
    }

    fn scalar(&self, term: &IndexTerm) -> Option<Reduced> {
        if !Self::supports_scalar(&term.bt) {
            return None;
        }
        let literal = self.evaluator.eval(term, &SymMap::new())?.to_literal()?;
        if matches!(&literal.term, Term::Const(Const::Z(n) | Const::Bits(_, n)) if n.bits() > SCALAR_BITS)
        {
            return None;
        }
        (literal.bt == term.bt).then_some(Reduced::Literal(literal))
    }

    fn rebuilt(&self, original: &IndexTerm, term: Term) -> Option<Reduced> {
        self.scalar(&IndexTerm {
            term,
            bt: original.bt.clone(),
        })
    }

    fn unary(
        &mut self,
        term: &IndexTerm,
        operand: &'a IndexTerm,
        scope: &Rc<Scope<'a>>,
        depth: usize,
        rebuild: impl FnOnce(Box<IndexTerm>) -> Term,
    ) -> Option<Reduced> {
        let value = self.literal_now(operand, scope, depth)?;
        self.rebuilt(term, rebuild(Box::new(value)))
    }

    fn eval_term(
        &mut self,
        term: &'a IndexTerm,
        scope: &Rc<Scope<'a>>,
        depth: usize,
    ) -> Option<Reduced> {
        let deeper = |it| suspend(it, scope);
        match &term.term {
            Term::Const(Const::Z(n) | Const::Bits(_, n)) if n.bits() > SCALAR_BITS => None,
            Term::Const(Const::Bool(_) | Const::Z(_) | Const::Bits(_, _)) => self.scalar(term),
            Term::Sym(sym) => {
                let value = scope.lookup(sym).or_else(|| {
                    scope
                        .root_bindings
                        .then(|| self.bindings.get(sym).cloned())
                        .flatten()
                })?;
                self.eval(&value, depth)
            }
            Term::Let((sym, value), body) => {
                let scope = Scope::extend(scope, BTreeMap::from([(sym, deeper(value))]));
                self.eval_now(body, &scope, depth)
            }
            Term::Ite(condition, yes, no) => {
                let c = self.literal_now(condition, scope, depth)?;
                let branch = match c.term {
                    Term::Const(Const::Bool(true)) => yes,
                    Term::Const(Const::Bool(false)) => no,
                    _ => return None,
                };
                self.eval_now(branch, scope, depth)
            }
            Term::Apply(name, args) => {
                let (function, body) = self.function_body(name, args.len())?;
                if function.return_bt != term.bt {
                    return None;
                }
                self.work = self.work.checked_sub(args.len())?;
                let mut bindings = BTreeMap::new();
                for ((sym, bt), arg) in function.args.iter().zip(args) {
                    if bt != &arg.bt {
                        return None;
                    }
                    bindings.insert(sym, deeper(arg));
                }
                let scope = Rc::new(Scope {
                    parent: None,
                    bindings,
                    root_bindings: false,
                });
                self.eval_now(body, &scope, depth)
            }
            Term::Constructor(name, fields) => {
                self.work = self.work.checked_sub(fields.len())?;
                let BaseType::Datatype(tag) = &term.bt else {
                    return None;
                };
                let datatype = &self
                    .declarations
                    .datatypes()
                    .iter()
                    .find(|(s, _)| s == tag)?
                    .1;
                let constructor = datatype.constructor(name)?;
                let field_count = fields.len();
                if constructor.params.len() != field_count {
                    return None;
                }
                let fields: BTreeMap<_, _> = fields
                    .iter()
                    .map(|(id, value)| (id, deeper(value)))
                    .collect();
                if fields.len() != field_count
                    || !constructor
                        .params
                        .iter()
                        .all(|(id, bt)| fields.get(id).is_some_and(|field| &field.term.bt == bt))
                {
                    return None;
                }
                let index = self.constructors.len();
                self.constructors.push(Constructor { name, fields });
                Some(Reduced::Constructor(index))
            }
            Term::RecordMember(record, field) => {
                let Term::Record(fields) = &record.term else {
                    return None;
                };
                for (id, value) in fields {
                    self.work = self.work.checked_sub(1)?;
                    if id == field {
                        return self.eval_now(value, scope, depth);
                    }
                }
                None
            }
            Term::Match(scrutinee, arms) => {
                let scrutinee = deeper(scrutinee);
                for (pattern, body) in arms {
                    let mut bindings = BTreeMap::new();
                    match self.bind_pattern(pattern, &scrutinee, &mut bindings, depth)? {
                        false => continue,
                        true => {
                            let scope = Scope::extend(scope, bindings);
                            return self.eval_now(body, &scope, depth);
                        }
                    }
                }
                None
            }
            Term::Unop(op, value) => self.unary(term, value, scope, depth, |v| Term::Unop(*op, v)),
            Term::Binop(op, lhs, rhs) => {
                if !matches!(
                    op,
                    BinOp::And
                        | BinOp::Or
                        | BinOp::Implies
                        | BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Rem
                        | BinOp::Mod
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Min
                        | BinOp::Max
                        | BinOp::Eq
                ) {
                    return None;
                }
                let lhs = self.literal_now(lhs, scope, depth)?;
                let rhs = self.literal_now(rhs, scope, depth)?;
                self.rebuilt(term, Term::Binop(*op, Box::new(lhs), Box::new(rhs)))
            }
            Term::Cast(bt, value) => {
                self.unary(term, value, scope, depth, |v| Term::Cast(bt.clone(), v))
            }
            Term::WrapI(ct, value) => {
                self.unary(term, value, scope, depth, |v| Term::WrapI(ct.clone(), v))
            }
            _ => None,
        }
    }

    fn bind_pattern(
        &mut self,
        pattern: &'a Pattern,
        value: &Thunk<'a>,
        bindings: &mut BTreeMap<&'a Sym, Thunk<'a>>,
        depth: usize,
    ) -> Option<bool> {
        if pattern.bt != value.term.bt {
            return None;
        }
        self.enter(depth)?;
        match &pattern.pattern {
            PatternKind::Wild => Some(true),
            PatternKind::Sym(sym) => {
                let Entry::Vacant(binding) = bindings.entry(sym) else {
                    return None;
                };
                binding.insert(Rc::clone(value));
                Some(true)
            }
            PatternKind::Constructor(name, patterns) => {
                let Reduced::Constructor(index) = self.eval(value, depth + 1)? else {
                    return None;
                };
                if name != self.constructors[index].name {
                    return Some(false);
                }
                for (id, pattern) in patterns {
                    let value = self.constructors[index].fields.get(id)?;
                    let value = Rc::clone(value);
                    if !self.bind_pattern(pattern, &value, bindings, depth + 1)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
        }
    }
}

use std::cell::RefCell;
use std::fmt;

use super::{
    DefaultChoice, DefaultError, MAX_EVAL_DEPTH, declared_constructor, eval_const, offset_of,
};
use crate::gen_dsl::dsl::{binop_text, c_type_text, sym_text};
use crate::gen_dsl::lang::base_type::BaseType;
use crate::gen_dsl::lang::free_vars::pattern_binders;
use crate::gen_dsl::lang::gen_module::GenDeclarations;
use crate::gen_dsl::lang::id::Id;
use crate::gen_dsl::lang::index_term::{BinOp, Const, IndexTerm, Pattern, Term};
use crate::gen_dsl::lang::sctype::Sctype;
use crate::gen_dsl::lang::sym::{Sym, SymMap};
use crate::gen_dsl::lang::value_check::{self, ValueCheckError};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unsupported {
    Term(&'static str),
    Const(&'static str),
    Unknown(BaseType),
    UndrawableDefault(DefaultError),
    Operator(BinOp),
    ZeroDivisor(BinOp),
    Uninterpreted(Sym),
    UndeclaredFunction(Sym),
    Arity {
        function: Sym,
        expected: usize,
        actual: usize,
    },
    UndeclaredConstructor(Sym),
    Layout(Sctype),
    ValueCheck(ValueCheckError),
    Member {
        tag: Sym,
        member: Id,
    },
    EmptyMatch,
}

impl Unsupported {
    pub fn token(&self) -> &'static str {
        match self {
            Unsupported::Term(_) => "term",
            Unsupported::Const(_) => "constant",
            Unsupported::Unknown(_) => "unknown-value",
            Unsupported::UndrawableDefault(_) => "undrawable-default",
            Unsupported::Operator(_) => "set-operator",
            Unsupported::ZeroDivisor(_) => "zero-divisor",
            Unsupported::Uninterpreted(_) => "uninterpreted-function",
            Unsupported::UndeclaredFunction(_) => "undeclared-function",
            Unsupported::Arity { .. } => "function-arity",
            Unsupported::UndeclaredConstructor(_) => "undeclared-constructor",
            Unsupported::Layout(_) => "unsized-type",
            Unsupported::ValueCheck(error) => match error {
                ValueCheckError::UnsizedCtype(_) => "unsized-type",
                ValueCheckError::UnknownStruct { .. } => "unknown-struct",
                ValueCheckError::TypeMismatch { .. } => "value-check-type-mismatch",
                ValueCheckError::UnsupportedBaseType(_) => "value-check-base-type",
                ValueCheckError::TooDeep { .. } => "value-check-depth",
            },
            Unsupported::Member { .. } => "unknown-member",
            Unsupported::EmptyMatch => "empty-match",
        }
    }
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unsupported::Term(head) => write!(f, "a `{head}` term, which has no value"),
            Unsupported::Const(head) => write!(f, "a `{head}` constant, which has no value"),
            Unsupported::Unknown(_) => f.write_str("a value no input can carry"),
            Unsupported::UndrawableDefault(error) => fmt::Display::fmt(error, f),
            Unsupported::Operator(op) => write!(f, "the set operator `{}`", binop_text(*op)),
            Unsupported::ZeroDivisor(op) => write!(f, "`{}` with a zero divisor", binop_text(*op)),
            Unsupported::Uninterpreted(function) => {
                write!(f, "the uninterpreted function `{}`", sym_text(function))
            }
            Unsupported::UndeclaredFunction(function) => {
                write!(f, "the undeclared function `{}`", sym_text(function))
            }
            Unsupported::Arity {
                function,
                expected,
                actual,
            } => write!(
                f,
                "`{}` applied to {actual} arguments where it declares {expected}",
                sym_text(function)
            ),
            Unsupported::UndeclaredConstructor(constructor) => write!(
                f,
                "the constructor `{}`, which no datatype declares with those members",
                sym_text(constructor)
            ),
            Unsupported::Layout(ct) => {
                write!(f, "the C type `{}`, which has no layout", c_type_text(ct))
            }
            Unsupported::ValueCheck(error) => write!(f, "a value check ({error})"),
            Unsupported::Member { tag, member } => write!(
                f,
                "member `{}` of struct `{}`, which has no layout",
                member.0,
                sym_text(tag)
            ),
            Unsupported::EmptyMatch => f.write_str("a `match` with no arms"),
        }
    }
}

struct Scope<'s> {
    absent: &'s SymMap<Unsupported>,
    rebound: Vec<&'s Sym>,
}

impl<'s> Scope<'s> {
    fn lookup(&self, sym: &Sym) -> Option<Unsupported> {
        let cause = self.absent.get(sym)?;
        (!self.rebound.contains(&sym)).then(|| cause.clone())
    }
}

pub struct CertainDeclines<'a> {
    declarations: GenDeclarations<'a>,
    functions: RefCell<SymMap<Option<Unsupported>>>,
}

impl<'a> CertainDeclines<'a> {
    pub fn new(declarations: GenDeclarations<'a>) -> Self {
        Self {
            declarations,
            functions: RefCell::new(SymMap::new()),
        }
    }

    pub fn certain(&self, it: &IndexTerm, absent: &SymMap<Unsupported>) -> Option<Unsupported> {
        self.certain_with_binders(it, absent, Vec::new())
    }

    pub(in crate::gen_dsl) fn certain_under(
        &self,
        it: &IndexTerm,
        absent: &SymMap<Unsupported>,
        binder: &Sym,
    ) -> Option<Unsupported> {
        self.certain_with_binders(it, absent, vec![binder])
    }

    fn certain_with_binders<'s>(
        &self,
        it: &'s IndexTerm,
        absent: &'s SymMap<Unsupported>,
        rebound: Vec<&'s Sym>,
    ) -> Option<Unsupported> {
        let mut scope = Scope { absent, rebound };
        self.at(it, &mut scope, 0)
    }

    pub(in crate::gen_dsl) fn certain_default_error(&self, it: &IndexTerm) -> Option<DefaultError> {
        self.default_error_at(it, &[], 0)
    }

    fn default_error_at(
        &self,
        it: &IndexTerm,
        formals: &[(Sym, BaseType)],
        depth: usize,
    ) -> Option<DefaultError> {
        if depth >= MAX_EVAL_DEPTH {
            return None;
        }
        let visit = |term| self.default_error_at(term, formals, depth + 1);
        match &it.term {
            Term::Const(Const::InputDefault(bt)) => DefaultChoice::validate_type(bt).err(),
            Term::Unop(_, operand)
            | Term::Cast(_, operand)
            | Term::Let((_, operand), _)
            | Term::StructMember(operand, _)
            | Term::RecordMember(operand, _)
            | Term::MemberShift(operand, _, _)
            | Term::ArrayShift { base: operand, .. }
            | Term::StructUpdate {
                target: operand, ..
            }
            | Term::RecordUpdate {
                target: operand, ..
            }
            | Term::Match(operand, _)
            | Term::MapConst(_, operand)
            | Term::MapSet(operand, _, _)
            | Term::MapGet(_, operand) => visit(operand),
            Term::Binop(op, left, right) => visit(left).or_else(|| {
                let Term::Const(constant) = &left.term else {
                    return None;
                };
                let value = eval_const(constant)?;
                let reads_right = match op {
                    BinOp::And | BinOp::Implies => value.as_bool()?,
                    BinOp::Or => !value.as_bool()?,
                    BinOp::Eq => true,
                    _ => value.as_scalar().is_some(),
                };
                reads_right.then(|| visit(right)).flatten()
            }),
            Term::Ite(cond, then_, else_) => visit(cond).or_else(|| match &cond.term {
                Term::Const(Const::Bool(taken)) => visit(if *taken { then_ } else { else_ }),
                _ => None,
            }),
            Term::Struct(_, fields) | Term::Record(fields) => {
                fields.first().and_then(|(_, term)| visit(term))
            }
            Term::Apply(function, args) => {
                let declared = self.declarations.find_function(function)?;
                let body = declared.body.as_ref()?;
                if args.len() != declared.args.len() {
                    return None;
                }
                for arg in args {
                    if let Some(error) = visit(arg) {
                        return Some(error);
                    }
                    match &arg.term {
                        Term::Const(constant) if eval_const(constant).is_some() => {}
                        Term::Sym(sym) if formals.iter().any(|(formal, _)| formal == sym) => {}
                        _ => return None,
                    }
                }
                self.default_error_at(body.term(), &declared.args, depth + 1)
            }
            _ => None,
        }
    }

    fn any<'s>(
        &self,
        terms: impl IntoIterator<Item = &'s IndexTerm>,
        scope: &mut Scope<'s>,
        depth: usize,
    ) -> Option<Unsupported> {
        terms
            .into_iter()
            .find_map(|term| self.at(term, scope, depth))
    }

    fn under<'s>(
        &self,
        bound: impl IntoIterator<Item = &'s Sym>,
        body: &'s IndexTerm,
        scope: &mut Scope<'s>,
        depth: usize,
    ) -> Option<Unsupported> {
        let mark = scope.rebound.len();
        scope.rebound.extend(bound);
        let verdict = self.at(body, scope, depth);
        scope.rebound.truncate(mark);
        verdict
    }

    fn at<'s>(
        &self,
        it: &'s IndexTerm,
        scope: &mut Scope<'s>,
        depth: usize,
    ) -> Option<Unsupported> {
        if depth >= MAX_EVAL_DEPTH {
            return None;
        }
        let deeper = depth + 1;
        match &it.term {
            Term::Const(constant) => match constant {
                Const::Unit | Const::Z(_) | Const::Bits(_, _) | Const::Bool(_) | Const::Null => {
                    None
                }
                Const::Pointer { addr, .. } => u64::try_from(addr)
                    .is_err()
                    .then_some(Unsupported::Const("Pointer")),
                Const::InputDefault(bt) => DefaultChoice::validate_type(bt)
                    .err()
                    .map(Unsupported::UndrawableDefault),
                Const::Unknown(bt) => Some(Unsupported::Unknown(bt.clone())),
                Const::Q(_) => Some(Unsupported::Const("Q")),
                Const::MemByte { .. } => Some(Unsupported::Const("MemByte")),
                Const::AllocId(_) => Some(Unsupported::Const("AllocId")),
                Const::CTypeConst(_) => Some(Unsupported::Const("CTypeConst")),
            },
            Term::Sym(sym) => scope.lookup(sym),
            Term::Unop(_, operand) => self.at(operand, scope, deeper),
            Term::Binop(op, left, right) => match op {
                BinOp::And | BinOp::Or | BinOp::Implies => {
                    self.at(left, scope, deeper).or_else(|| {
                        let reads_right = if *op == BinOp::Or {
                            left.is_false()
                        } else {
                            left.is_true()
                        };
                        reads_right.then(|| self.at(right, scope, deeper)).flatten()
                    })
                }
                BinOp::SetUnion
                | BinOp::SetIntersection
                | BinOp::SetDifference
                | BinOp::SetMember
                | BinOp::Subset => Some(Unsupported::Operator(*op)),
                BinOp::Div | BinOp::Rem | BinOp::Mod => {
                    self.any([&**left, &**right], scope, deeper).or_else(|| {
                        let Term::Const(constant @ (Const::Z(_) | Const::Bits(_, _))) = &right.term
                        else {
                            return None;
                        };
                        (eval_const(constant)?.as_int() == Some(0))
                            .then_some(Unsupported::ZeroDivisor(*op))
                    })
                }
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Exp
                | BinOp::BwXor
                | BinOp::BwAnd
                | BinOp::BwOr
                | BinOp::ShiftLeft
                | BinOp::ShiftRight
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Min
                | BinOp::Max
                | BinOp::Eq
                | BinOp::LtPointer
                | BinOp::LePointer => self.any([&**left, &**right], scope, deeper),
            },
            Term::Ite(cond, then_, else_) => self.at(cond, scope, deeper).or_else(|| {
                if cond.is_true() {
                    return self.at(then_, scope, deeper);
                }
                if cond.is_false() {
                    return self.at(else_, scope, deeper);
                }
                let then_ = self.at(then_, scope, deeper)?;
                self.at(else_, scope, deeper).map(|_| then_)
            }),
            Term::EachI {
                start,
                var,
                end,
                body,
            } => (start <= end)
                .then(|| self.under([&var.0], body, scope, deeper))
                .flatten(),
            Term::Let((sym, bound), body) => self
                .at(bound, scope, deeper)
                .or_else(|| self.under([sym], body, scope, deeper)),
            Term::Struct(_, fields) | Term::Record(fields) => {
                self.any(fields.iter().map(|(_, field)| field), scope, deeper)
            }
            Term::StructMember(aggregate, _) | Term::RecordMember(aggregate, _) => {
                self.at(aggregate, scope, deeper)
            }
            Term::StructUpdate { target, value, .. } | Term::RecordUpdate { target, value, .. } => {
                self.any([&**target, &**value], scope, deeper)
            }
            Term::Cast(_, operand) => self.at(operand, scope, deeper),
            Term::SizeOf(ct) => self.unsized_type(ct),
            Term::OffsetOf(tag, member) => self.unplaced_member(tag, member),
            Term::MemberShift(base, tag, member) => self
                .at(base, scope, deeper)
                .or_else(|| self.unplaced_member(tag, member)),
            Term::ArrayShift { base, ct, index } => self
                .at(base, scope, deeper)
                .or_else(|| self.unsized_type(ct))
                .or_else(|| self.at(index, scope, deeper)),
            Term::Representable(ct, about) => self.value_checked(
                value_check::representable(ct, about, self.declarations.structs()),
                scope,
                deeper,
            ),
            Term::Good(ct, about) => self.value_checked(
                value_check::good(ct, about, self.declarations.structs()),
                scope,
                deeper,
            ),
            Term::Aligned { t, align } => self.any([&**t, &**align], scope, deeper),
            Term::Apply(function, args) => self.apply(function, args, scope, deeper),
            Term::Constructor(constructor, members) => {
                let Some(declared) = declared_constructor(self.declarations, constructor, members)
                else {
                    return Some(Unsupported::UndeclaredConstructor(constructor.clone()));
                };
                declared.params.iter().find_map(|(id, _)| {
                    let (_, member) = members.iter().find(|(spelled, _)| spelled == id)?;
                    self.at(member, scope, deeper)
                })
            }
            Term::Match(scrutinee, arms) => self.at(scrutinee, scope, deeper).or_else(|| {
                let Some(((first_pattern, first_body), rest)) = arms.split_first() else {
                    return Some(Unsupported::EmptyMatch);
                };
                let first = self.arm(first_pattern, first_body, scope, deeper)?;
                rest.iter()
                    .all(|(pattern, body)| self.arm(pattern, body, scope, deeper).is_some())
                    .then_some(first)
            }),
            Term::MapConst(_, body) => self.at(body, scope, deeper),
            Term::MapSet(map, key, value) => self.any([&**map, &**key, &**value], scope, deeper),
            Term::MapGet(map, key) => self.any([&**key, &**map], scope, deeper),
            Term::Tuple(_)
            | Term::NthTuple(_, _)
            | Term::CopyAllocId { .. }
            | Term::HasAllocId(_)
            | Term::Nil(_)
            | Term::Cons(_, _)
            | Term::Head(_)
            | Term::Tail(_)
            | Term::WrapI(_, _)
            | Term::MapDef(_, _)
            | Term::CnNone(_)
            | Term::CnSome(_)
            | Term::IsSome(_)
            | Term::GetOpt(_) => Some(Unsupported::Term((&it.term).into())),
        }
    }

    fn unsized_type(&self, ct: &Sctype) -> Option<Unsupported> {
        ct.byte_size_in(self.declarations.structs())
            .is_none()
            .then(|| Unsupported::Layout(ct.clone()))
    }

    fn unplaced_member(&self, tag: &Sym, member: &Id) -> Option<Unsupported> {
        offset_of(self.declarations, tag, member)
            .is_none()
            .then(|| Unsupported::Member {
                tag: tag.clone(),
                member: member.clone(),
            })
    }

    fn value_checked(
        &self,
        desugared: Result<IndexTerm, ValueCheckError>,
        scope: &Scope<'_>,
        depth: usize,
    ) -> Option<Unsupported> {
        let desugared = match desugared {
            Ok(term) => term,
            Err(error) => return Some(Unsupported::ValueCheck(error)),
        };
        let mut inner = Scope {
            absent: scope.absent,
            rebound: scope.rebound.clone(),
        };
        self.at(&desugared, &mut inner, depth)
    }

    fn arm<'s>(
        &self,
        pattern: &'s Pattern,
        body: &'s IndexTerm,
        scope: &mut Scope<'s>,
        depth: usize,
    ) -> Option<Unsupported> {
        let mut bound = Vec::new();
        pattern_binders(pattern, &mut bound);
        self.under(bound, body, scope, depth)
    }

    fn apply<'s>(
        &self,
        function: &Sym,
        args: &'s [IndexTerm],
        scope: &mut Scope<'s>,
        depth: usize,
    ) -> Option<Unsupported> {
        let Some(declared) = self.declarations.find_function(function) else {
            return Some(Unsupported::UndeclaredFunction(function.clone()));
        };
        let Some(body) = &declared.body else {
            return Some(Unsupported::Uninterpreted(function.clone()));
        };
        if args.len() != declared.args.len() {
            return Some(Unsupported::Arity {
                function: function.clone(),
                expected: declared.args.len(),
                actual: args.len(),
            });
        }
        if let Some(cause) = self.any(args, scope, depth) {
            return Some(cause);
        }
        if let Some(known) = self.functions.borrow().get(function) {
            return known.clone();
        }
        self.functions.borrow_mut().insert(function.clone(), None);
        let none = SymMap::new();
        let mut callee = Scope {
            absent: &none,
            rebound: Vec::new(),
        };
        let verdict = self.at(body.term(), &mut callee, depth);
        self.functions
            .borrow_mut()
            .insert(function.clone(), verdict.clone());
        verdict
    }
}

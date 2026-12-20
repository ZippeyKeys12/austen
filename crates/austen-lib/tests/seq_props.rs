//! Property tests for the tree→tape translator and its tape→tree
//! reconstruction.

use austen_lib::gen_dsl::{
    BaseType, BinOp, Bv, ChoiceTape, ChoiceTree, Const, GenDef, GenModule, GenTerm, IndexTerm,
    Label, LogicalConstraint, ReconstructError, Scope, ScopeKey, Sign, Sym, Term, TranslateError,
    scope_choices,
};
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;

/// The tape a list of drawn values encodes — how the expectations below are
/// written, since a tape carries bytes and the widths belong to the term.
fn tape_of(draws: &[Bv]) -> ChoiceTape {
    let mut out = ChoiceTape::new();
    for d in draws {
        out.push(d.value, d.bits);
    }
    out
}

/// The unsigned masked view a producer stores for a `bits`-wide draw (the
/// view `austen_lib::gen_dsl::rand_like::sized_bits` hands a producer, and the one
/// `Draw::at` masks a tape's bits to).
fn masked(raw: u64, bits: u8) -> i128 {
    if bits >= 64 {
        return raw as i128;
    }
    (raw & ((1u64 << bits) - 1)) as i128
}

/// A boundary-minted key by number — identity ignores the tag, and
/// `scope_choices` numbers materialized sites pre-order from zero per call.
fn sidk(num: u32) -> ScopeKey {
    ScopeKey::Sid(austen_lib::gen_dsl::ScopeId { tag: None, num })
}

fn ret_unit() -> GenTerm {
    GenTerm::return_(IndexTerm {
        term: Term::Const(Const::Unit),
        bt: BaseType::Unit,
    })
}

fn bind_choice(var: Sym, label: Label, bt: BaseType, rest: GenTerm) -> GenTerm {
    GenTerm::recorded_arbitrary(label, var, bt, rest)
}

/// `let* x = arbitrary(Label(order[0])); …; tail` — reads the labels in
/// `order`'s sequence, each `widths[label]` wide, ending in `tail`.
fn chain_with_tail(widths: &[u8], order: &[usize], tail: GenTerm) -> GenTerm {
    order.iter().rev().fold(tail, |rest, &i| {
        bind_choice(
            Sym {
                name: None,
                num: i as u64,
            },
            Label(i as u32),
            BaseType::Bits(Sign::Unsigned, u16::from(widths[i])),
            rest,
        )
    })
}

/// [`chain_with_tail`] ending in `return ()`.
fn chain_in_order(widths: &[u8], order: &[usize]) -> GenTerm {
    chain_with_tail(widths, order, ret_unit())
}

/// Up to a dozen `(raw, bits)` draws.
fn some_draws() -> impl Strategy<Value = Vec<(u64, u8)>> {
    prop::collection::vec((any::<u64>(), 1u8..=64), 0..12)
}

/// `(raw, bits)` draws plus a shuffled arrangement to read them in a term.
fn shuffled_draws() -> impl Strategy<Value = (Vec<(u64, u8)>, Vec<usize>)> {
    some_draws().prop_flat_map(|draws| {
        let indices: Vec<usize> = (0..draws.len()).collect();
        (Just(draws), Just(indices).prop_shuffle())
    })
}

/// The root-scope bag holding every draw, keyed by label.
fn bag(draws: &[(u64, u8)]) -> ChoiceTree {
    let root = draws
        .iter()
        .enumerate()
        .fold(Scope::new(), |scope, (i, &(raw, bits))| {
            scope.with_choice(Label(i as u32), masked(raw, bits), bits)
        });
    ChoiceTree::new(root)
}

/// Deal the draws round-robin into `k` sibling scopes — even slots get
/// string keys, odd slots integer keys, and every scope restarts its labels
/// at 0 (guaranteed cross-scope label reuse). Returns the term entering the
/// scopes in order, the matching tree, and the expected seq. Scopes left
/// empty by short deals exercise dense input versus sparse reconstruction.
fn scoped_setup(draws: &[(u64, u8)], k: usize) -> (GenTerm, ChoiceTree, Vec<Bv>) {
    let mut per: Vec<Vec<(u64, u8)>> = vec![Vec::new(); k];
    for (i, &d) in draws.iter().enumerate() {
        per[i % k].push(d);
    }

    let key_of = |j: usize| -> ScopeKey {
        if j.is_multiple_of(2) {
            format!("s{j}").into()
        } else {
            (j as i128).into()
        }
    };

    let term =
        per.iter()
            .enumerate()
            .rev()
            .fold(ret_unit(), |rest, (j, scope_draws)| {
                let body = scope_draws.iter().enumerate().rev().fold(
                    ret_unit(),
                    |rest, (l, &(_, bits))| {
                        bind_choice(
                            Sym {
                                name: None,
                                num: l as u64,
                            },
                            Label(l as u32),
                            BaseType::Bits(Sign::Unsigned, u16::from(bits)),
                            rest,
                        )
                    },
                );
                let scope_term = match key_of(j) {
                    ScopeKey::Str(s) => GenTerm::scope(s, body),
                    ScopeKey::Index(i) => GenTerm::scope(
                        IndexTerm {
                            term: Term::Const(Const::Z(i.into())),
                            bt: BaseType::Integer,
                        },
                        body,
                    ),
                    // The property's own keys are strings and indices; a
                    // minted identity only ever comes out of `reify_tree`.
                    ScopeKey::Sid(_) => unreachable!("key_of yields Str or Index"),
                };
                GenTerm::let_star(
                    (
                        Sym {
                            name: None,
                            num: 100 + j as u64,
                        },
                        scope_term,
                    ),
                    rest,
                )
            });

    let mut root = Scope::new();
    let mut expected = Vec::new();
    for (j, scope_draws) in per.iter().enumerate() {
        let child = scope_draws
            .iter()
            .enumerate()
            .fold(Scope::new(), |scope, (l, &(raw, bits))| {
                scope.with_choice(Label(l as u32), masked(raw, bits), bits)
            });
        root = root.with_scope(key_of(j), child);
        for &(raw, bits) in scope_draws {
            expected.push(Bv {
                value: masked(raw, bits),
                bits: u16::from(bits),
            });
        }
    }
    (term, ChoiceTree::new(root), expected)
}

fn int_it(n: i128) -> IndexTerm {
    IndexTerm {
        term: Term::Const(Const::Z(n.into())),
        bt: BaseType::Integer,
    }
}

fn sym_it(num: u64) -> IndexTerm {
    IndexTerm {
        term: Term::Sym(Sym { name: None, num }),
        bt: BaseType::Integer,
    }
}

fn binop_it(op: BinOp, a: IndexTerm, b: IndexTerm, bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(a), Box::new(b)),
        bt,
    }
}

proptest! {
    // The checks workspace builds this test from outside its crate. Look beside
    // the source for seeds instead of searching ancestors for a crate root.
    #![proptest_config(ProptestConfig::with_failure_persistence(
        FileFailurePersistence::WithSource("proptest-regressions")
    ))]

    /// The headline property: the tree is an orderless bag by construction,
    /// so however the term orders its reads, the seq follows the term.
    #[test]
    fn shuffled_terms_translate_in_term_order((draws, order) in shuffled_draws()) {
        let widths: Vec<u8> = draws.iter().map(|&(_, bits)| bits).collect();
        let values: Vec<i128> = draws.iter().map(|&(raw, bits)| masked(raw, bits)).collect();
        let seq = chain_in_order(&widths, &order).translate(&bag(&draws)).unwrap();
        let expected: Vec<Bv> = order
            .iter()
            .map(|&i| Bv { value: values[i], bits: u16::from(widths[i]) })
            .collect();
        prop_assert_eq!(seq, tape_of(&expected));
    }

    /// Translate and reconstruct are mutually inverse for trees with no scope
    /// shells (this root-only generator always builds such a canonical tree).
    #[test]
    fn translate_reconstruct_round_trips((draws, order) in shuffled_draws()) {
        let widths: Vec<u8> = draws.iter().map(|&(_, bits)| bits).collect();
        let term = chain_in_order(&widths, &order);
        let tree = bag(&draws);

        let seq = term.translate(&tree).unwrap();
        let rebuilt = term.reconstruct(&seq).unwrap();

        prop_assert_eq!(&rebuilt, &tree);
        prop_assert_eq!(term.translate(&rebuilt).unwrap(), seq);
    }

    /// Pointer (`Loc`) draws are ordinary 64-bit values on the wire: any
    /// bag of absolute addresses round-trips through both directions, and
    /// an assert-free pointer chain validates (each draw binds its address
    /// as a provenance-free pointer value, but nothing here consumes it).
    #[test]
    fn loc_draws_round_trip_as_64_bit_addresses(addrs in prop::collection::vec(any::<u64>(), 0..8)) {
        let term = addrs.iter().enumerate().rev().fold(ret_unit(), |rest, (i, _)| {
            bind_choice(
                Sym { name: None, num: i as u64 },
                Label(i as u32),
                BaseType::Loc(None),
                rest,
            )
        });
        let root = addrs
            .iter()
            .enumerate()
            .fold(Scope::new(), |scope, (i, &addr)| {
                scope.with_choice(Label(i as u32), i128::from(addr), 64)
            });
        let tree = ChoiceTree::new(root);

        let seq = term.translate(&tree).unwrap();
        let expected: Vec<Bv> = addrs
            .iter()
            .map(|&addr| Bv { value: i128::from(addr), bits: 64 })
            .collect();
        prop_assert_eq!(&seq, &tape_of(&expected));

        let rebuilt = term.reconstruct(&seq).unwrap();
        prop_assert_eq!(&rebuilt, &tree);
        prop_assert_eq!(term.translate(&rebuilt).unwrap(), seq);
        prop_assert_eq!(term.validate(&tree), Ok(()));
    }

    /// Sibling scopes (string- and integer-keyed) reuse labels freely — the
    /// Map/Call shape scoping exists for — and both inverse laws hold on the
    /// scoped tree modulo recursively empty scope shells.
    #[test]
    fn scoped_label_reuse_round_trips(draws in some_draws(), k in 1usize..=4) {
        let (term, tree, expected) = scoped_setup(&draws, k);

        let seq = term.translate(&tree).unwrap();
        prop_assert_eq!(&seq, &tape_of(&expected));

        let rebuilt = term.reconstruct(&seq).unwrap();
        prop_assert_eq!(&rebuilt, &tree.sparse());
        prop_assert_eq!(term.translate(&rebuilt).unwrap(), seq);
    }

    /// The scoping pass gives each map iteration an explicit integer-keyed
    /// scope: every iteration reuses the body's label, the seq ascends the
    /// domain, and both inverse laws hold.
    #[test]
    fn map_label_reuse_round_trips_over_random_domains(
        lo in -8i128..8,
        raws in prop::collection::vec(any::<u64>(), 0..=6),
        width in 1u8..=64,
    ) {
        let hi = lo + raws.len() as i128;
        let perm = binop_it(
            BinOp::And,
            binop_it(BinOp::Le, int_it(lo), sym_it(500), BaseType::Bool),
            binop_it(BinOp::Lt, sym_it(500), int_it(hi), BaseType::Bool),
            BaseType::Bool,
        );
        let body = bind_choice(
            Sym { name: None, num: 0 },
            Label(0),
            BaseType::Bits(Sign::Unsigned, u16::from(width)),
            ret_unit(),
        );
        let term = scope_choices(GenTerm::map(
            (Sym { name: None, num: 500 }, BaseType::Integer, perm),
            body,
        ));

        let mut iterations = Scope::new();
        let mut expected = Vec::new();
        for (k, &raw) in raws.iter().enumerate() {
            let v = masked(raw, width);
            iterations = iterations
                .with_scope(lo + k as i128, Scope::new().with_choice(Label(0), v, width));
            expected.push(Bv { value: v, bits: u16::from(width) });
        }
        // The map site's minted scope (#0 of this reification) holds the
        // computed iteration keys.
        let tree = ChoiceTree::new(Scope::new().with_scope(sidk(0), iterations));

        let seq = term.translate(&tree).unwrap();
        prop_assert_eq!(&seq, &tape_of(&expected));
        let rebuilt = term.reconstruct(&seq).unwrap();
        prop_assert_eq!(&rebuilt, &tree.sparse());
        prop_assert_eq!(term.translate(&rebuilt).unwrap(), seq);
    }

    /// After `scope_choices`, recursion nests explicit callee-named scopes:
    /// `f(n) = ite(0 < n, { let* x =
    /// arb; f(n − 1) }, return)` round-trips for random depths, ending in an
    /// omitted empty base-case tail.
    #[test]
    fn recursive_call_round_trips_for_random_depth(
        n in 0usize..=8,
        raws in prop::collection::vec(any::<u64>(), 8),
    ) {
        let f = Sym { name: Some("f".into()), num: 900 };
        let body = GenTerm::ite(
            binop_it(BinOp::Lt, int_it(0), sym_it(901), BaseType::Bool),
            bind_choice(
                Sym { name: None, num: 902 },
                Label(0),
                BaseType::Bits(Sign::Unsigned, 8),
                GenTerm::call(
                    f.clone(),
                    vec![binop_it(BinOp::Sub, sym_it(901), int_it(1), BaseType::Integer)],
                    BaseType::Unit,
                ),
            ),
            ret_unit(),
        );
        let fdef = GenDef {
            filename: String::new(),
            recursive: true,
            spec: false,
            name: f.clone(),
            iargs: vec![(Sym { name: None, num: 901 }, BaseType::Integer)],
            oarg: BaseType::Unit,
            c_types: None,
            size_arg: None,
            rec_size_arg: None,
            heap_base_arg: None,
            heap_size_arg: None,
            body: scope_choices(body),
        };
        let cx = GenModule::of_defs(vec![(f.clone(), fdef)]);
        let term = scope_choices(GenTerm::call(
            f,
            vec![int_it(n as i128)],
            BaseType::Unit,
        ));

        let vals: Vec<i128> = raws[..n].iter().map(|&r| masked(r, 8)).collect();
        // The callee body's minted identities: then-arm #0, the recursive
        // call #1, else-arm #2 — the same at every depth, since every level
        // enters the same syntactic body. The caller's own call scope is #0
        // of its reification.
        let mut node = Scope::new().with_scope(sidk(2), Scope::new());
        for k in (0..n).rev() {
            let then = Scope::new()
                .with_choice(Label(0), vals[k], 8)
                .with_scope(sidk(1), node);
            node = Scope::new().with_scope(sidk(0), then);
        }
        let tree = ChoiceTree::new(Scope::new().with_scope(sidk(0), node));
        let expected: Vec<Bv> = vals.iter().map(|&v| Bv { value: v, bits: 8 }).collect();

        let seq = term.translate_in(&cx, &tree).unwrap();
        prop_assert_eq!(&seq, &tape_of(&expected));
        let rebuilt = term.reconstruct_in(&cx, &seq).unwrap();
        prop_assert_eq!(&rebuilt, &tree.sparse());
        prop_assert_eq!(term.translate_in(&cx, &rebuilt).unwrap(), seq);
    }

    /// The wire layer is total in the only sense a tape admits: any byte
    /// string is an input, so there is nothing to decode and nothing that can
    /// fail. What used to be a postcard round-trip is now the absence of a
    /// codec — the property is that parsing never rejects on framing, which
    /// `parse_in` below exercises against arbitrary bytes.
    #[test]
    fn any_byte_string_parses_or_is_refused_only_by_the_specification(
        bytes in prop::collection::vec(any::<u8>(), 0..64),
    ) {
        let term = chain_with_tail(&[8, 32], &[0, 1], ret_unit());
        // Never a panic, and never a framing error: the only `Err` a tape can
        // produce comes from the specification's own asserts and grants, and
        // this term has none.
        prop_assert!(term.parse_in(&GenModule::default(), None, &bytes).is_ok());
    }

    /// The concrete validation walks agree across representations:
    /// validating a tree and validating its translated tape reach one
    /// verdict (down to the error variant), while plain
    /// translate/reconstruct stay assert-blind. The terms generated here are
    /// well-scoped, which is the precondition on that agreement — see
    /// `GenTerm::well_scoped`, where it is decided.
    #[test]
    fn validate_tree_and_tape_agree(draws in some_draws(), threshold in any::<u64>()) {
        prop_assume!(!draws.is_empty());
        let widths: Vec<u8> = draws.iter().map(|&(_, bits)| bits).collect();
        let w0 = u16::from(widths[0]);
        // assert(x0 < threshold), both operands tagged (Unsigned, w0);
        // eval normalises the constant exactly as `masked` does.
        let cmp = binop_it(
            BinOp::Lt,
            sym_it(0),
            IndexTerm {
                term: Term::Const(Const::Bits((Sign::Unsigned, w0), threshold.into())),
                bt: BaseType::Bits(Sign::Unsigned, w0),
            },
            BaseType::Bool,
        );
        let order: Vec<usize> = (0..draws.len()).collect();
        let term = chain_with_tail(
            &widths,
            &order,
            GenTerm::assert(LogicalConstraint::T(cmp), ret_unit()),
        );
        let tree = bag(&draws);

        let expected_ok = masked(draws[0].0, widths[0]) < masked(threshold, widths[0]);
        let seq = term.translate(&tree).unwrap();
        let rebuilt = term.reconstruct(&seq).unwrap();
        prop_assert_eq!(&rebuilt, &tree);
        prop_assert_eq!(term.validate(&tree).is_ok(), expected_ok);
        prop_assert_eq!(term.validate_tape(&seq).is_ok(), expected_ok);
        if !expected_ok {
            prop_assert_eq!(term.validate(&tree), Err(TranslateError::FailedConstraint));
            prop_assert_eq!(term.validate_tape(&seq), Err(ReconstructError::FailedConstraint));
        }
    }
}

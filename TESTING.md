# Testing Austen

From the repository root, run the checks with one command.

```sh
cargo test --locked --manifest-path checks/Cargo.toml
```

Use the [source build prerequisites](guide/installation.md) for your platform.
Keep Cargo, rustc, a C compiler and a linker on PATH.
These checks use the supplied JSON specifications and run without CN, Z3 or an installed Austen CLI.
The first build compiles and stages the harness runtime.
To select a writable installation prefix, set `AUSTEN_PREFIX` before running Cargo.

The GitHub Actions workflow in `.github/workflows/checks.yml` runs the command above after a locked workspace build, for pull requests and pushes to the main branch.
The [checks workspace](checks/Cargo.toml) builds the CLI and example generator from their source in this checkout.
It has its own lockfile and is separate from the production packages.
To run just one suite, append `--test` and its name to the command above.

## Rust formatting

The workflow also checks formatting with stable Rust and `rustfmt`.
The second command covers the checks workspace and the local packages it depends on, including the guide extension.

```sh
cargo fmt --all --check
cargo fmt --all --check --manifest-path checks/Cargo.toml
```

## Local Rust checks

With [just](https://just.systems/) installed, run `just format-check` to check the same workspaces and `just format` to apply formatting.
`just test` runs the locked test command above, and `just test-smt` adds the [solver tests](#optional-solver-tests).
With [uv](https://docs.astral.sh/uv/) installed, `just pytest` tests the feature selection script.
The workflow's lint job runs `just lint` and `just pytest` with stable Rust.

For `just lint`, install stable Rust with Clippy and rustfmt, uv and the [native build prerequisites](guide/installation.md), including Z3 for Darcy.
The recipes can also run individually.

| Recipe | Scope |
| --- | --- |
| `just cargo-lint` | Clippy on all targets with all engine adapters, then the checks and guide workspaces. |
| `just rustdoc-lint` | Treat rustdoc warnings as errors for all workspace crates, including private items. |
| `just lint-features` | Check each package with no features and then one feature at a time, first for libraries and binaries and then for all targets. |

Use `just lint-features --list` to inspect the selection or `just lint-features -p austen-lib` for one package.
Features that download and build native tools require an explicit `--provisioning`.

## Guide examples

The [guide tests](checks/tests/guide.rs) run the C targets in temporary directories with coverage disabled.
For each input they require a successful precondition check, one target call, a supported postcondition judgment and the expected counts of crashes and postcondition failures.
Austen can exit successfully after reporting a finding, so the tests read the JSON report.

| Example | Expected result |
| --- | --- |
| [Quickstart](guide/quickstart/README.md) | The correct identity passes for 7. The buggy one fails. The saved bytes match the input and replay reproduces the failure. |
| [Ownership](guide/ownership/README.md) | Releasing both allocations passes. Leaking the temporary allocation fails the postcondition. |
| [Extension](guide/extension/README.md) | The example producer saves a zero input that triggers the expected postcondition failure. |

The ownership example needs a 64-bit little-endian host and an available heap base at `0x40000000`.
See the [platform and replay limitations](guide/limitations.md).

## Documentation and Python checks

With [uv](https://docs.astral.sh/uv/) and Python 3.12 or newer, run the following from the repository root.
The Markdown check validates local links, images, heading anchors and links back into this repository.
The remaining commands check the Python tooling that ships with the source.

```sh
uv run --locked python scripts/check_markdown.py
uv run --locked ruff format --check
uv run --locked ruff check
uv run --locked ty check
uv run --locked pytest
```

To apply Python formatting, run `uv run --locked ruff format`. These commands are independent of the Rust build.

## Input and specification checks

| Suite | What it checks |
| --- | --- |
| [wire_roundtrip](crates/austen-lib/tests/wire_roundtrip.rs) | External bytes reach the target unchanged. The function selector, size and choice tape round-trip through the public input format. |
| [seq_props](crates/austen-lib/tests/seq_props.rs) | Translating and reconstructing choice trees preserves draws across scopes, maps and recursive calls. Tree and tape validation agree on constraints. |
| [ensures_required](crates/austen-lib/tests/ensures_required.rs) | The JSON reader rejects missing or null postconditions and accepts an explicit trivial postcondition. |
| [sanity](crates/austen-lib/tests/sanity.rs) | The analysis behind `austen sanity` reports return values, aggregate fields and owned contents that a postcondition leaves unconstrained, and outputs it relates to no input. The tests cover aliases, helper functions, recursive predicates, branches and pattern matches. Reports are deterministic and leave the specification unchanged. |
| [deep_terms](crates/austen-lib/tests/deep_terms.rs) | Dropping terms nested up to a million levels deep, and collecting their free variables, does not overflow the stack. The nesting passes through every kind of term that has children. |

The first two suites use proptest. To repeat a generated run with more cases and a fixed seed, use the following command.

```sh
PROPTEST_CASES=1024 PROPTEST_RNG_SEED=7 cargo test --locked --manifest-path checks/Cargo.toml --test seq_props
```

The [saved counterexamples](crates/austen-lib/tests/seq_props.proptest-regressions) are replayed before new cases.

## Optional solver tests

Install the [Z3 build prerequisites](guide/installation.md) and enable the `smt` feature to include the solver-backed suites.

```sh
cargo test --locked --manifest-path checks/Cargo.toml --features smt
```

The workflow's solver job runs the command above with stable Rust and the Z3 release the [Dockerfile](Dockerfile) pins.
The default command needs no Z3 installation.

The [differential tests](crates/austen-darcy/tests/smt_differential.rs) compare the concrete evaluator with decoded Z3 models.
The [soundness tests](crates/austen-darcy/tests/smt_soundness.rs) check evaluation and partial evaluation over free variables.
Other suites cover the values and definedness of translated terms, solver limits, universal input defaults, model decoding, pointer encodings and preservation of feasible choices by SMT pruning.
Use `--test smt_checked` or another test name with the same feature to run a single suite.

## Conversion and evaluation

These suites convert specifications into generator definitions and compare the result with definitions written out in Rust.
Three of them read a JSON specification under `fixtures/`.

| Suite | What it checks |
| --- | --- |
| [list_segment](crates/austen-lib/tests/list_segment.rs) | A recursive linked-list predicate converts to the expected generator definitions term for term, including sizes, scopes and heap bounds. The tests cover argument and return pruning, inlining, recursion detection and the errors reported for a missing, uninterpreted or malformed predicate. The [list specification](fixtures/specs/list.json) converts to the same definitions. |
| [pointee_annotation](crates/austen-lib/tests/pointee_annotation.rs) | In the converted list specification, each pointer draw carries the C type it must point to, including a pointer reached through a struct member. Annotating twice changes nothing. |
| [owned_arrays](crates/austen-lib/tests/owned_arrays.rs) | Owned arrays keep their extent, element order, nesting, struct padding and stride through conversion and the input format. An array without an extent stays unsupported. Boolean members and elements keep their one-bit values, including in a [specification with `_Bool` objects](fixtures/regressions/bool_objects/spec.json). |
| [eval_support](crates/austen-lib/tests/eval_support.rs) | Every kind of term, constant and binary operator is classified by whether the evaluator reduces it and which table it needs: struct layouts, logical functions or datatypes. The classification has no default case, so a new kind fails to compile until it is classified. The static analysis of terms that cannot evaluate agrees with the evaluator. |

## Reports

| Suite | What it checks |
| --- | --- |
| [report_roundtrip](crates/austen-lib/tests/report_roundtrip.rs) | Each kind of run report serializes with exactly its documented keys, at the top level and in every nested block, and deserializes to the same value. Reports written before a field was added still load. The schema version is 1. |

## Harness processes

The checks build the empty harness and two single-target executables. One target returns its argument and the other aborts so the campaign can observe a failing call.
These tests use Unix processes and shared memory. They need no external fuzzing tools.

| Suites | What they check |
| --- | --- |
| [wire_echo](crates/austen-harness/tests/wire_echo.rs), [parse_echo](crates/austen-harness/tests/parse_echo.rs), [tape_echo](crates/austen-harness/tests/tape_echo.rs), [post_echo](crates/austen-harness/tests/post_echo.rs) | A child process decodes the same arguments, writes, bindings and postcondition plan as the driver. |
| [heap_base](crates/austen-harness/tests/heap_base.rs), [mode](crates/austen-harness/tests/mode.rs), [tally_accumulates](crates/austen-harness/tests/tally_accumulates.rs) | Processes agree on heap placement, reject conflicting modes and accumulate counters across runs. |
| [forkserver_protocol](crates/austen-harness/tests/forkserver_protocol.rs), [forkserver_direct_race](crates/austen-harness/tests/forkserver_direct_race.rs) | Workers retire at the input limit and recover from a worker exit between inputs without losing the next result. |
| [generator_campaign](crates/austen-harness/tests/generator_campaign.rs) | The driver handles generator errors, deadlines, cancellation and findings in the correct order. |

## Specification oracle

These suites construct specifications and memory states directly in Rust.
They exercise the harness's interpretation of the original preconditions and postconditions independently of input generation.

| Suite | What it checks |
| --- | --- |
| [semantic_oracle](crates/austen-harness/tests/semantic_oracle.rs) | Virtual pre-state writes, ownership, release and post-state reads. The tests distinguish a failed assertion from an unsupported judgment or a memory adapter error. |
| [quantified_extents](crates/austen-harness/tests/quantified_extents.rs) | Empty, overlapping, sparse and wrapping ranges. The tests check which bytes the oracle claims and which memory accesses it attempts. |

## Native tool builds

These suites run on temporary source trees and stand-in compiler scripts, without downloading a fuzzer or installing Clang.

| Suite | What it checks |
| --- | --- |
| [honggfuzz_sources](crates/austen-honggfuzz/tests/honggfuzz_sources.rs) | The build tracks platform-specific source files and link inputs and ignores generated objects, examples and Git metadata. |
| [libfuzzer_clang](crates/austen-libfuzzer/tests/libfuzzer_clang.rs) | On Unix, the build finds a matching Clang C driver beside the C++ compiler or on the search path. Explicit overrides take precedence and invalid drivers fail. |

## Generators

The first suite covers the interface through which any source supplies a campaign's inputs.
The others call the Bennet and Wickham engine crates directly and do not depend on the engine features of the CLI.
They use fixed seeds, and either build small generator definitions in Rust or convert a specification.
A tree that an engine accepts must also pass the checks made on an input when it is read back: it validates, becomes a choice tape, and that tape reconstructs the same tree.

| Suite | What it checks |
| --- | --- |
| [generator_contract](crates/austen-lib/tests/generator_contract.rs) | A generator behind a trait object keeps inputs, rejections, pending polls and exhaustion distinct from fatal errors. The poll context carries the cancellation state, wake time and replay flag. |
| [bennet_campaign_stats](crates/austen-bennet/tests/campaign_stats.rs), [wickham_campaign_stats](crates/austen-wickham/tests/campaign_stats.rs) | Each request reports its own passes and failures per generator site, including sites in called generators. The owned byte count is kept after an accepted input and cleared after a failure. |
| [bennet_interruption](crates/austen-bennet/tests/interruption.rs) | A stop request abandons an attempt without counting a rejection or exhausting retries, and returns borrowed entropy to its caller. A stop that is never requested changes no tree, draw or rejection total. |
| [bennet_stack](crates/austen-bennet/tests/stack.rs) | Deeply recursive generator calls run on a 1 MiB stack. The call depth guard rejects before that stack is exhausted. |
| [wickham_agreement](crates/austen-wickham/tests/agreement.rs) | Every tree Wickham accepts passes those checks, for scalar draws, scopes, conditionals, calls, maps, pointers, assignments and recursion. A generator that recurses without a base case ends by its size budget, and a generation deadline discards the request and is counted. |
| [bennet_linked_list](crates/austen-bennet/tests/linked_list.rs), [wickham_linked_list](crates/austen-wickham/tests/linked_list.rs) | Each engine builds linked lists from the converted list predicate, and every list passes those checks. Bennet reaches five nodes and repairs a failed allocation without spending its backtrack budget. For Wickham, node writes chain without overlapping, the heap size bounds the list length, and one seed always gives one tree. |
| [bennet_sink_args](crates/austen-bennet/tests/sink_args.rs), [wickham_sink_args](crates/austen-wickham/tests/sink_args.rs) | Sinking a pointer argument into the list generator specializes only the definitions an engine runs. Every tree produced from them still passes the checks against the unchanged definitions used to read inputs. |
| [bennet_path_pruning](crates/austen-bennet/tests/path_pruning.rs) | Pruning and lifting constraints keeps exactly the trees the original generator accepts. The tests enumerate every Boolean input stream instead of sampling seeds. |
| [bennet_aggregate_updates](crates/austen-bennet/tests/aggregate_updates.rs) | Struct updates simplified only in the definitions an engine runs still parse to the same value through the definitions used to read inputs. |
| [wickham_guarded_choices](crates/austen-wickham/tests/guarded_choices.rs) | A choice whose alternatives are guarded by the inputs is decided from those inputs, so no attempt is spent on an alternative they rule out. The alternatives reached are exactly the ones the guards admit. |
| [wickham_singleton_casts](crates/austen-wickham/tests/singleton_casts.rs) | Specializing an equality through an integer cast keeps the original constraints. A widening with no preimage produces no tree, and a narrowing keeps the preimage that another constraint selects. |

# Testing Austen

From the repository root, run the public checks with one command.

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

## Specification oracle

These suites construct specifications and memory states directly in Rust.
They exercise the harness's interpretation of the original preconditions and postconditions independently of input generation.

| Suite | What it checks |
| --- | --- |
| [semantic_oracle](crates/austen-harness/tests/semantic_oracle.rs) | Virtual pre-state writes, ownership, release and post-state reads. The tests distinguish a failed assertion from an unsupported judgment or a memory adapter error. |
| [quantified_extents](crates/austen-harness/tests/quantified_extents.rs) | Empty, overlapping, sparse and wrapping ranges. The tests check which bytes the oracle claims and which memory accesses it attempts. |

## Generators

The first suite covers the interface through which any source supplies a campaign's inputs.
The others call the Bennet and Wickham engine crates directly and do not depend on the engine features of the CLI.
They build small generator definitions in Rust and use fixed seeds.

| Suite | What it checks |
| --- | --- |
| [generator_contract](crates/austen-lib/tests/generator_contract.rs) | A generator behind a trait object keeps inputs, rejections, pending polls and exhaustion distinct from fatal errors. The poll context carries the cancellation state, wake time and replay flag. |
| [bennet_campaign_stats](crates/austen-bennet/tests/campaign_stats.rs), [wickham_campaign_stats](crates/austen-wickham/tests/campaign_stats.rs) | Each request reports its own passes and failures per generator site, including sites in called generators. The owned byte count is kept after an accepted input and cleared after a failure. |
| [bennet_interruption](crates/austen-bennet/tests/interruption.rs) | A stop request abandons an attempt without counting a rejection or exhausting retries, and returns borrowed entropy to its caller. A stop that is never requested changes no tree, draw or rejection total. |
| [bennet_stack](crates/austen-bennet/tests/stack.rs) | Deeply recursive generator calls run on a 1 MiB stack. The call depth guard rejects before that stack is exhausted. |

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

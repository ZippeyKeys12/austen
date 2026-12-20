allow_missing_safety_docs := "-A clippy::missing_safety_doc"
uv_run := "uv run --no-project --with 'typer>=0.15'"

default:
    @just --list

# Format both workspaces; the checks workspace reaches the guide extension by path
format:
    cargo fmt --all
    cargo fmt --all --manifest-path checks/Cargo.toml

format-check:
    cargo fmt --all --check
    cargo fmt --all --check --manifest-path checks/Cargo.toml

build:
    cargo build --workspace --locked --features austen/all-engines

test:
    cargo test --locked --manifest-path checks/Cargo.toml

# Include the solver-backed suites, which need Z3
test-smt:
    cargo test --locked --manifest-path checks/Cargo.toml --features smt

pytest:
    {{uv_run}} --with pytest python -m pytest checks

cargo-lint:
    cargo clippy --workspace --locked --all-targets --features austen/all-engines -- -D warnings {{allow_missing_safety_docs}}
    cargo clippy --locked --all-targets --manifest-path checks/Cargo.toml -- -D warnings
    cargo clippy --locked --all-targets --manifest-path guide/extension/Cargo.toml -- -D warnings

rustdoc-lint:
    RUSTDOCFLAGS="-D warnings" cargo doc --workspace --locked --no-deps --document-private-items --features austen/all-engines

lint-features *ARGS:
    {{uv_run}} python checks/check_features.py {{allow_missing_safety_docs}} {{ARGS}}

lint: format-check cargo-lint rustdoc-lint lint-features

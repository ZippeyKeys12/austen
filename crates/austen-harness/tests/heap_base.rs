//! The pointer heap maps at a fixed base, so absolute-pointer tapes replay
//! across processes.
//!
//! The handshake stays authoritative — every test here reads the *published*
//! base, never assumes the constant — but the default placement is what makes
//! a tape generated against one harness line up against the next: two
//! separate spawns must publish the same address. `AUSTEN_HEAP_BASE` declares
//! a different rule, and the declared forms are exercised end to end: an
//! exact base is honored, `0` needs an explicit unstable-address opt-in, and a value
//! nothing can map at is a loud exit 2 — never a silent relocation.
//!
//! These are process tests because the claims are about mmap and exit codes,
//! which `austen_lib::wire`'s `HeapBase::parse` cannot show on its own.

use austen_lib::wire::{
    ALLOW_UNSTABLE_ADDRESSES_ENV, DEFAULT_HEAP_BASE, DEFAULT_HEAP_BYTES, HEAP_BASE_ENV,
    unstable_addresses_token,
};

mod echo;
mod parsing;

/// Spawn one echo harness with `base` declared (or not), drive the empty tape
/// through it (every draw sampled, so the child echoes and exits cleanly),
/// and return the base it published.
fn published_base(base: Option<&str>, allow_unstable: bool) -> u64 {
    let (spec, ctx) = parsing::scalar_def_and_ctx();
    let module = parsing::GeneratorFixture { spec, ctx };
    let bundle = parsing::harness_module(&module);
    let (region, (), _) = parsing::echo_payload_with(
        "heap-base-gen",
        &bundle,
        |command| {
            command.env_remove(HEAP_BASE_ENV).env(
                ALLOW_UNSTABLE_ADDRESSES_ENV,
                unstable_addresses_token(allow_unstable),
            );
            if let Some(base) = base {
                command.env(HEAP_BASE_ENV, base);
            }
        },
        |_| (Vec::new(), ()),
    );
    region.base
}

/// Spawn with `value` declared and assert startup died loudly: exit 2, stderr
/// naming the variable. Returns stderr for any further claim. Heap setup runs
/// before the generator loads, so no module is staged.
fn loud_exit(value: &str, allow_unstable: bool) -> String {
    let out = echo::standalone_command()
        .env(HEAP_BASE_ENV, value)
        .env(
            ALLOW_UNSTABLE_ADDRESSES_ENV,
            unstable_addresses_token(allow_unstable),
        )
        .output()
        .expect("spawn harness");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(stderr.contains(HEAP_BASE_ENV), "stderr: {stderr}");
    stderr
}

#[test]
fn the_default_base_is_fixed_and_shared_across_processes() {
    // Two *sequential* processes — the cross-session claim, which forkserver
    // inheritance never provided. Asserting the constant itself (not just
    // equality) also proves startup retained the required fixed placement.
    // On macOS this also guards against choosing an address in __PAGEZERO
    // or the shared cache: both processes must start without fallback.
    let first = published_base(None, false);
    let second = published_base(None, false);
    assert_eq!(first, DEFAULT_HEAP_BASE);
    assert_eq!(second, DEFAULT_HEAP_BASE);
}

#[test]
fn a_declared_base_is_honored_exactly() {
    // Stay beside this platform's default: a hardcoded high override can
    // exceed another supported platform's virtual-address ceiling.
    let base = DEFAULT_HEAP_BASE + DEFAULT_HEAP_BYTES;
    let declared = format!("{base:#x}");
    for allow_unstable in [false, true] {
        assert_eq!(published_base(Some(&declared), allow_unstable), base);
    }
}

#[test]
fn zero_declares_a_kernel_chosen_base_only_with_permission() {
    // Nothing to pin about *where* the kernel puts it — only that the opt-out
    // still maps and publishes something real.
    let stderr = loud_exit("0", false);
    assert!(stderr.contains(ALLOW_UNSTABLE_ADDRESSES_ENV), "{stderr}");
    assert_ne!(published_base(Some("0"), true), 0);
}

#[test]
fn an_unmappable_declared_base_is_a_loud_exit() {
    // Parseable but unaligned, so it cannot be mapped exactly. Permission for
    // a default-base fallback must not relax an explicitly required address.
    for allow_unstable in [false, true] {
        loud_exit("1", allow_unstable);
    }
}

#[test]
fn an_unparsable_base_is_a_loud_exit() {
    let stderr = loud_exit("towards-the-moon", false);
    assert!(stderr.contains("towards-the-moon"), "stderr: {stderr}");
}

#[test]
fn an_invalid_unstable_address_permission_is_a_loud_exit() {
    let output = echo::standalone_command()
        .env_remove(HEAP_BASE_ENV)
        .env(ALLOW_UNSTABLE_ADDRESSES_ENV, "yes")
        .output()
        .expect("spawn harness");
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(ALLOW_UNSTABLE_ADDRESSES_ENV), "{stderr}");
    assert!(stderr.contains("yes"), "{stderr}");
}

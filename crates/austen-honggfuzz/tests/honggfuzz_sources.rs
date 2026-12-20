#[path = "../build_support/honggfuzz_sources.rs"]
mod sources;

use std::{fs, path::Path};

fn file(root: &Path, name: &str) {
    let path = root.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, "fixture").unwrap();
}

#[test]
fn tracks_make_inputs_without_git_examples_or_build_outputs() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let inputs = [
        "Makefile",
        "honggfuzz.h",
        "fuzz.c",
        "hfuzz_cc/hfuzz-cc.c",
        "libhfcommon/common.h",
        "libhfcommon/util.c",
        "libhfuzz/instrument.c",
        "libhfnetdriver/netdriver.c",
        "linux/arch.c",
        "linux/perf.h",
        "posix/arch.c",
    ];
    for name in inputs.into_iter().chain([
        ".git/index",
        ".git/objects/new.c",
        "README.md",
        "examples/main.c",
        "mac/arch.c",
        "linux/arch.o",
        "libhfuzz/libhfuzz.a",
        "hfuzz_cc/hfuzz-cc",
    ]) {
        file(root, name);
    }
    let actual = sources::local_inputs(root, "linux").unwrap();
    let mut expected: Vec<_> = inputs.iter().map(|name| root.join(name)).collect();
    expected.sort();
    assert_eq!(actual, expected);
    assert!(actual.iter().all(|path| path.is_file()));

    file(root, ".git/FETCH_HEAD");
    file(root, "examples/unrelated.h");
    assert_eq!(sources::local_inputs(root, "linux").unwrap(), expected);
}

#[test]
fn tracks_the_platform_sources_and_darwin_link_objects() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    for name in [
        "Makefile",
        "hfuzz_cc/hfuzz-cc.c",
        "libhfcommon/common.h",
        "libhfuzz/instrument.c",
        "libhfnetdriver/netdriver.c",
        "mac/arch.c",
        "third_party/mac/CrashReport_Sierra.o",
        "third_party/mac/README",
        "linux/arch.c",
        "netbsd/arch.c",
        "posix/arch.c",
    ] {
        file(root, name);
    }
    for (os, platform) in [("macos", "mac"), ("netbsd", "netbsd"), ("freebsd", "posix")] {
        let inputs = sources::local_inputs(root, os).unwrap();
        assert!(inputs.contains(&root.join(format!("{platform}/arch.c"))));
        assert!(!inputs.contains(&root.join("linux/arch.c")));
        assert_eq!(
            inputs.contains(&root.join("third_party/mac/CrashReport_Sierra.o")),
            os == "macos"
        );
        assert!(!inputs.contains(&root.join("third_party/mac/README")));
    }
}

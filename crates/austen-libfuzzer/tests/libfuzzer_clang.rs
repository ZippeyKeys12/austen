#![cfg(unix)]

#[path = "../build_support/libfuzzer_clang.rs"]
mod clang;

use std::{
    ffi::OsStr,
    fs,
    os::unix::fs::{PermissionsExt, symlink},
    path::{Path, PathBuf},
};

fn discover(
    cxx: &Path,
    override_path: Option<&OsStr>,
    search_path: &OsStr,
) -> Result<PathBuf, String> {
    let temporary = tempfile::tempdir().unwrap();
    let probe = temporary.path().join("probe.c");
    fs::write(&probe, "").unwrap();
    clang::discover(cxx, override_path, search_path, &probe)
}

fn compiler(directory: &Path, name: &str, major: u32, cpp: bool) -> PathBuf {
    fs::create_dir_all(directory).unwrap();
    let path = directory.join(name);
    let cpp_macro = if cpp {
        " '#define __cplusplus 201703L'"
    } else {
        ""
    };
    fs::write(
        &path,
        format!(
            "#!/bin/sh\n[ \"$1 $2\" = '-dM -E' ] || exit 1\ncase \"$3\" in *.c) ;; *) exit 1 ;; esac\nprintf '%s\\n' '#define __clang_major__ {major}'{cpp_macro}\n"
        ),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

#[test]
fn retains_versioned_c_sibling_before_other_path_compilers() {
    let temporary = tempfile::tempdir().unwrap();
    let toolchain = temporary.path().join("toolchain");
    let cxx = compiler(&toolchain, "clang++-18", 18, true);
    let expected = compiler(&toolchain, "clang-18", 18, false);
    compiler(temporary.path(), "clang-18", 18, false);
    assert_eq!(
        discover(&cxx, None, temporary.path().as_os_str()).unwrap(),
        expected
    );
}

#[test]
fn finds_c_driver_in_symlinked_cxx_toolchain_and_keeps_driver_symlink() {
    let temporary = tempfile::tempdir().unwrap();
    let toolchain = temporary.path().join("toolchain");
    let cxx = compiler(&toolchain, "clang++-18", 18, true);
    let c = compiler(&toolchain, "clang-18-real", 18, false);
    let expected = toolchain.join("clang-18");
    symlink(c, &expected).unwrap();
    symlink(cxx, temporary.path().join("clang++")).unwrap();
    compiler(temporary.path(), "clang", 20, false);
    assert_eq!(
        discover(Path::new("clang++"), None, temporary.path().as_os_str()).unwrap(),
        expected
    );
}

#[test]
fn falls_back_to_versioned_then_unversioned_path_compiler() {
    let temporary = tempfile::tempdir().unwrap();
    let expected = compiler(temporary.path(), "clang-18", 18, false);
    compiler(temporary.path(), "clang", 20, false);
    let cxx = temporary.path().join("missing/clang++");
    assert_eq!(
        discover(&cxx, None, temporary.path().as_os_str()).unwrap(),
        expected
    );
    compiler(temporary.path(), "clang-18", 17, false);
    let expected = compiler(temporary.path(), "clang", 18, false);
    assert_eq!(
        discover(&cxx, None, temporary.path().as_os_str()).unwrap(),
        expected
    );
}

#[test]
fn explicit_path_wins_and_invalid_overrides_do_not_fall_back() {
    let temporary = tempfile::tempdir().unwrap();
    let cxx = compiler(temporary.path(), "clang++-18", 18, true);
    compiler(temporary.path(), "clang-18", 18, false);
    let explicit = compiler(temporary.path(), "custom-c", 18, false);
    assert_eq!(
        discover(&cxx, Some(explicit.as_os_str()), OsStr::new("")).unwrap(),
        explicit
    );
    for invalid in [&cxx, &compiler(temporary.path(), "wrong-clang", 20, false)] {
        let error = discover(
            &cxx,
            Some(invalid.as_os_str()),
            temporary.path().as_os_str(),
        )
        .unwrap_err();
        assert!(error.contains("AUSTEN_LIBFUZZER_CLANG"));
        assert!(error.contains("not a Clang 18 C driver"));
    }
    // A bare override names a local path; PATH discovery is only implicit.
    assert!(
        discover(
            &cxx,
            Some(OsStr::new("custom-c")),
            temporary.path().as_os_str()
        )
        .is_err()
    );
}

#[test]
fn rejects_wrong_version_cpp_mode_and_missing_compilers() {
    let temporary = tempfile::tempdir().unwrap();
    let cxx = compiler(temporary.path(), "clang++-18", 18, true);
    compiler(temporary.path(), "clang-18", 18, true);
    compiler(temporary.path(), "clang", 20, false);
    let error = discover(&cxx, None, temporary.path().as_os_str()).unwrap_err();
    assert!(error.contains("no Clang 18 C driver"));
    assert!(error.contains("AUSTEN_LIBFUZZER_CLANG"));
    assert!(discover(&cxx, None, OsStr::new("/no-such-toolchain")).is_err());
}

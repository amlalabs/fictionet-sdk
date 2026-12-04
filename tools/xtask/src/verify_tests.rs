//! The Lean checks of `cargo xtask verify` (`proofs::check`) on small Lake
//! packages: what they refuse and what they accept.

use std::fs;
use std::io::{self, Error, ErrorKind};
use std::path::{Path, PathBuf};

use crate::verify::{Outcome, Status};

/// The SDK's root.
fn sdk() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("xtask is two folders below the root")
}

/// A fresh, empty folder for one test under `$CARGO_TARGET_DIR`.
fn scratch(test: &str) -> io::Result<PathBuf> {
    let folder = crate::target()?
        .join("xtask-tests")
        .join(format!("{test}-{}", std::process::id()));
    match fs::remove_dir_all(&folder) {
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    fs::create_dir_all(&folder)?;
    Ok(folder)
}

fn write(path: &Path, contents: &str) -> io::Result<()> {
    fs::create_dir_all(path.parent().ok_or_else(|| Error::other("no parent"))?)?;
    fs::write(path, contents)
}

/// The SDK lakefile's `libraries` and `executables` targets, which verify
/// reads the package's metadata from.
fn metadata_targets() -> io::Result<String> {
    let lakefile = fs::read_to_string(sdk().join("lakefile.lean"))?;
    let start = lakefile
        .find("/-- The package's libraries as Lake reads them")
        .ok_or_else(|| Error::other("the root lakefile has no libraries target"))?;
    let end = lakefile[start..]
        .find("/-! ## ")
        .ok_or_else(|| Error::other("no section after the metadata targets"))?;
    Ok(lakefile[start..start + end].to_owned())
}

/// The package folder of a test.
fn package(test: &Path) -> PathBuf {
    test.join("package")
}

/// Writes the lakefile of a test's package: the package, the metadata
/// targets, then `body`.
fn lakefile(test: &Path, body: &str) -> io::Result<()> {
    write(
        &package(test).join("lakefile.lean"),
        &format!(
            "import Lake\nopen Lake DSL System\npackage fixture\n{}\n{body}",
            metadata_targets()?
        ),
    )
}

/// A test's package: its lakefile, the SDK's toolchain and the files.
fn fixture(test: &str, body: &str, files: &[(&str, &str)]) -> io::Result<PathBuf> {
    let test = scratch(test)?;
    lakefile(&test, body)?;
    fs::copy(
        sdk().join("lean-toolchain"),
        package(&test).join("lean-toolchain"),
    )?;
    for (file, contents) in files {
        write(&package(&test).join(file), contents)?;
    }
    Ok(test)
}

/// The Lean checks of the test's package with `lake`.
fn check_with(test: &Path, lake: &Path) -> io::Result<Vec<Outcome>> {
    let folder = test.join("verify");
    match fs::remove_dir_all(&folder) {
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    fs::create_dir_all(&folder)?;
    Ok(crate::proofs::check(
        &package(test),
        lake,
        &folder,
        &[],
        &|_| {},
    ))
}

fn check(test: &Path) -> io::Result<Vec<Outcome>> {
    check_with(test, &crate::lake())
}

/// The names of the checks that did not pass.
fn failed(outcomes: &[Outcome]) -> Vec<&str> {
    outcomes
        .iter()
        .filter(|outcome| outcome.status != Status::Passed)
        .map(|outcome| outcome.name)
        .collect()
}

/// Every log of the run, with the reasons of the checks that did not run.
fn logs(test: &Path, outcomes: &[Outcome]) -> io::Result<String> {
    let mut said = String::new();
    let mut pending = vec![test.join("verify")];
    while let Some(folder) = pending.pop() {
        for entry in fs::read_dir(folder)? {
            let path = entry?.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "log") {
                said.push_str(&fs::read_to_string(&path)?);
            }
        }
    }
    for outcome in outcomes {
        said.extend(outcome.failures.iter().map(|line| format!("{line}\n")));
    }
    Ok(said)
}

/// Asserts that every check passed.
fn passes(test: &Path, outcomes: &[Outcome]) -> io::Result<()> {
    assert!(
        failed(outcomes).is_empty(),
        "{:?}\n{}",
        failed(outcomes),
        logs(test, outcomes)?
    );
    Ok(())
}

/// Asserts that a check failed and the logs say `expected`.
fn refuses(test: &Path, outcomes: &[Outcome], expected: &str) -> io::Result<String> {
    let said = logs(test, outcomes)?;
    assert!(!failed(outcomes).is_empty(), "passed; expected {expected}");
    assert!(said.contains(expected), "expected {expected} in\n{said}");
    Ok(said)
}

#[test]
fn one_lake_build_keeps_package_failures_and_cached_successes() -> io::Result<()> {
    let test = fixture(
        "lake-batch",
        "@[default_target] lean_lib Shared\n@[default_target] lean_lib First\n\
         @[default_target] lean_lib Second\n@[default_target] lean_lib Broken\n\
         @[default_target] lean_lib Dependent\n@[default_target] lean_lib Good\n",
        &[
            (
                "Shared.lean",
                "import Lean\nrun_cmd Lean.logWarning \"shared warning\"\n",
            ),
            ("First.lean", "import Shared\n"),
            ("Second.lean", "import Shared\n"),
            ("Broken.lean", "example : False := missingProof\n"),
            ("Dependent.lean", "import Broken\n"),
            ("Good.lean", "theorem good : True := True.intro\n"),
        ],
    )?;
    // One run reports every failure, and builds what does not depend on one.
    let outcomes = check(&test)?;
    let said = refuses(&test, &outcomes, "shared warning")?;
    assert!(said.contains("missingProof"), "{said}");
    assert!(
        package(&test)
            .join(".lake/build/lib/lean/Good.olean")
            .is_file()
    );
    write(&package(&test).join("Shared.lean"), "def value := 0\n")?;
    write(
        &package(&test).join("Broken.lean"),
        "example : True := True.intro\n",
    )?;
    passes(&test, &check(&test)?)?;
    // Again, from Lake's cache.
    passes(&test, &check(&test)?)?;
    fs::remove_dir_all(test)
}

#[test]
fn a_chosen_package_required_by_another_is_elaborated_once() -> io::Result<()> {
    // The fixture's folder, which `fixture` makes afresh.
    let elaborated = crate::target()?
        .join("xtask-tests")
        .join(format!("elaborated-once-{}", std::process::id()))
        .join("elaborated");
    let steps = 8_usize;
    let mut files = Vec::new();
    for step in 0..steps {
        let import = step.checked_sub(1).map_or_else(String::new, |previous| {
            format!("import Base.Step{previous}\n")
        });
        files.push((
            format!("Base/Step{step}.lean"),
            format!(
                "{import}#eval show IO Unit from do\n  let file ← IO.FS.Handle.mk {:?} .append\n  file.putStrLn \"Step{step}\"\n",
                elaborated.display().to_string()
            ),
        ));
    }
    files.push((
        "Base.lean".to_owned(),
        format!("import Base.Step{}\n", steps - 1),
    ));
    files.push(("User.lean".to_owned(), "import Base\n".to_owned()));
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let test = fixture(
        "elaborated-once",
        "@[default_target] lean_lib Base\n@[default_target] lean_lib User\n",
        &files,
    )?;
    passes(&test, &check(&test)?)?;
    let elaborated = fs::read_to_string(&elaborated)?;
    for step in 0..steps {
        let name = format!("Step{step}");
        assert_eq!(
            elaborated.lines().filter(|line| *line == name).count(),
            1,
            "Base.{name} elaborations"
        );
    }
    fs::remove_dir_all(test)
}

#[test]
fn equally_named_packages_are_both_loaded_and_built() -> io::Result<()> {
    // Two libraries of one name: refused, not one dropped.
    let test = fixture(
        "library-names",
        "@[default_target] lean_lib Same where\n  srcDir := \"first\"\n  roots := #[`First]\n\
         @[default_target] lean_lib Same where\n  srcDir := \"second\"\n  roots := #[`Second]\n",
        &[
            ("first/First.lean", "def first : Nat := 0\n"),
            ("second/Second.lean", "def second : Nat := 0\n"),
        ],
    )?;
    refuses(&test, &check(&test)?, "Same")?;
    lakefile(
        &test,
        "@[default_target] lean_lib Same where\n  srcDir := \"first\"\n  roots := #[`First]\n\
         @[default_target] lean_lib Other where\n  srcDir := \"second\"\n  roots := #[`Second]\n",
    )?;
    passes(&test, &check(&test)?)?;
    for module in ["First", "Second"] {
        assert!(
            package(&test)
                .join(format!(".lake/build/lib/lean/{module}.olean"))
                .is_file()
        );
    }
    fs::remove_dir_all(test)
}

#[test]
fn lake_builds_defaults_rejects_warnings_and_continues_after_failures() -> io::Result<()> {
    let test = fixture(
        "lake-session",
        "@[default_target] lean_lib Shared\n@[default_target] lean_lib First\n\
         @[default_target] lean_lib Second\n@[default_target] lean_lib Proof\n\
         @[default_target] lean_lib Dependent\n@[default_target] lean_lib Good\n",
        &[
            (
                "Shared.lean",
                "import Lean\nrun_cmd Lean.logWarning \"unused variable\"\n",
            ),
            ("First.lean", "import Shared\n"),
            ("Second.lean", "import First\n"),
            ("Proof.lean", "example : False := falseProof\n"),
            ("Dependent.lean", "import Proof\n"),
            ("Good.lean", "def proved : Nat := 0\n"),
        ],
    )?;
    let outcomes = check(&test)?;
    let said = refuses(&test, &outcomes, "unused variable")?;
    assert!(said.contains("falseProof"), "{said}");
    assert!(failed(&outcomes).contains(&"lake-build"));
    assert!(
        package(&test)
            .join(".lake/build/lib/lean/Good.olean")
            .is_file()
    );
    // The warning is replayed from Lake's cache now, and still fails.
    write(&package(&test).join("Proof.lean"), "def fixed : Nat := 0\n")?;
    refuses(&test, &check(&test)?, "unused variable")?;
    write(
        &package(&test).join("Shared.lean"),
        "def value : Nat := 0\n",
    )?;
    passes(&test, &check(&test)?)?;
    // A sorry is a warning.
    write(
        &package(&test).join("Proof.lean"),
        "theorem gap : 1 = 2 := sorry\n",
    )?;
    refuses(&test, &check(&test)?, "sorry")?;
    write(&package(&test).join("Proof.lean"), "def fixed : Nat := 0\n")?;
    passes(&test, &check(&test)?)?;
    // An invalid lakefile, and a missing Lake, fail with what is wrong.
    write(
        &package(&test).join("lakefile.lean"),
        "invalid lake configuration\n",
    )?;
    refuses(&test, &check(&test)?, "lakefile.lean")?;
    let missing = test.join("missing-lake");
    refuses(&test, &check_with(&test, &missing)?, "missing-lake")?;
    fs::remove_dir_all(test)
}

#[test]
fn outputs_of_a_renamed_module_do_not_shadow_another_package() -> io::Result<()> {
    let test = fixture(
        "renamed",
        "@[default_target] lean_lib lower where\n  srcDir := \"lower\"\n  roots := #[`Old]\n",
        &[("lower/Old.lean", "def Lower.value : Nat := 0\n")],
    )?;
    passes(&test, &check(&test)?)?;
    let stale = package(&test).join(".lake/build/lib/lean/Old.olean");
    assert!(stale.is_file());
    // `Old` is renamed; its outputs stay, and must not stand in for it.
    fs::rename(
        package(&test).join("lower/Old.lean"),
        package(&test).join("lower/Moved.lean"),
    )?;
    let upper = "@[default_target] lean_lib lower where\n  srcDir := \"lower\"\n  roots := #[`Moved]\n\
                 @[default_target] lean_lib upper where\n  srcDir := \"upper\"\n  roots := #[`Upper]\n";
    lakefile(&test, upper)?;
    write(
        &package(&test).join("upper/Upper.lean"),
        "import Moved\nimport Old\ntheorem values : Lower.value < Base.value := by decide\n",
    )?;
    let outcomes = check(&test)?;
    assert!(failed(&outcomes).contains(&"lake-build"));
    refuses(&test, &outcomes, "Old")?;
    // Another library now has a module `Old`: the theorem reads its value.
    lakefile(
        &test,
        &format!(
            "{upper}@[default_target] lean_lib base where\n  srcDir := \"base\"\n  roots := #[`Old]\n"
        ),
    )?;
    write(
        &package(&test).join("base/Old.lean"),
        "def Base.value : Nat := 1\n",
    )?;
    let outcomes = check(&test)?;
    passes(&test, &outcomes)?;
    fs::remove_dir_all(test)
}

#[test]
fn every_module_of_a_package_is_built_by_a_default_target() -> io::Result<()> {
    let test = fixture(
        "default-roots",
        "@[default_target] lean_lib Claims\nlean_exe generate where\n  root := `Generate\n\
         @[default_target] lean_lib other where\n  srcDir := \"other\"\n  roots := #[`Other]\n",
        &[
            ("Claims.lean", "import Claims.Imported\n"),
            (
                "Claims/Imported.lean",
                "theorem imported : True := True.intro\n",
            ),
            ("Forgotten.lean", "theorem forgotten : True := True.intro\n"),
            (
                "Nested/Forgotten.lean",
                "theorem nested : True := True.intro\n",
            ),
            (
                "Generate.lean",
                "import Generate.Tables\ndef main : IO Unit := pure ()\n",
            ),
            ("Generate/Tables.lean", "def rows : Nat := 0\n"),
            ("other/Other.lean", "def other : Nat := 0\n"),
            // A second file for the module `Claims`, which Lake builds from
            // `Claims.lean`.
            ("other/Claims.lean", "def shadowed : Nat := 0\n"),
        ],
    )?;
    let outcomes = check(&test)?;
    assert_eq!(failed(&outcomes), ["lean-sources"]);
    let said = logs(&test, &outcomes)?;
    for file in [
        "Forgotten.lean",
        "Nested/Forgotten.lean",
        "other/Claims.lean",
    ] {
        assert!(
            said.contains(&format!("{file}: no default target builds")),
            "{said}"
        );
    }
    assert!(
        said.contains("module Claims is built from Claims.lean"),
        "{said}"
    );
    // Imported modules count, and so do a `lean_exe` generator's modules.
    for file in [
        "Imported.lean",
        "Generate.lean",
        "Tables.lean",
        "Other.lean",
    ] {
        assert!(
            !said.contains(&format!("{file}: no default target")),
            "{said}"
        );
    }
    // A glob root covers the nested module; a named root covers the other.
    fs::remove_file(package(&test).join("other/Claims.lean"))?;
    lakefile(
        &test,
        "@[default_target] lean_lib Claims\n@[default_target] lean_lib Forgotten\n\
         @[default_target] lean_lib Nested where\n  globs := #[.submodules `Nested]\n\
         lean_exe generate where\n  root := `Generate\n\
         @[default_target] lean_lib other where\n  srcDir := \"other\"\n  roots := #[`Other]\n",
    )?;
    passes(&test, &check(&test)?)?;
    fs::remove_dir_all(test)
}

#[test]
fn forbidden_lines_in_hand_written_files_fail() -> io::Result<()> {
    let test = scratch("forbidden")?;
    for (file, contents) in [
        (
            "Proof.lean",
            "theorem t : True := trivial\n-- set_option maxHeartbeats 0\n\
             /-- Proved without `native_decide`; no axiom here. -/\ntheorem u : True := trivial\n",
        ),
        (
            "x/verification/generated/FictionetX.lean",
            "set_option maxHeartbeats 1000000\naxiom from_utf8 : Nat → Nat\n",
        ),
        (
            "x/verification/FictionetXPz.lean",
            "set_option maxRecDepth 8192\n",
        ),
        (
            "tools/lean/lint/test/LimitOverride.lean",
            "set_option maxHeartbeats 400000 in\n",
        ),
    ] {
        write(&test.join(file), contents)?;
    }
    let log = test.join("forbidden.log");
    let (passed, _) = crate::verify::forbidden(&test, &mut fs::File::create(&log)?)?;
    assert!(passed, "{}", fs::read_to_string(&log)?);
    for (file, setting) in [
        ("Proof.lean", "  set_option maxHeartbeats 400000 in"),
        ("Deep.lean", "set_option maxRecDepth 4096 in"),
        ("Search.lean", "set_option synthInstance.maxSize 512 in"),
        ("Assumed.lean", "axiom invented : False"),
        ("Hidden.lean", "private axiom hidden : False"),
        ("Native.lean", "theorem n : 2 + 2 = 4 := by native_decide"),
        (
            "Bits.lean",
            "example : True ∧ True := by constructor <;> bv_decide",
        ),
    ] {
        write(
            &test.join(file),
            &format!("{setting}\ntheorem t : True := trivial\n"),
        )?;
    }
    let (passed, _) = crate::verify::forbidden(&test, &mut fs::File::create(&log)?)?;
    let said = fs::read_to_string(&log)?;
    assert!(!passed, "{said}");
    for hit in [
        "error: Proof.lean:1:  set_option maxHeartbeats 400000 in",
        "error: Deep.lean:1:set_option maxRecDepth 4096 in",
        "error: Search.lean:1:set_option synthInstance.maxSize 512 in",
        "error: Assumed.lean:1:axiom invented : False",
        "error: Hidden.lean:1:private axiom hidden : False",
        "error: Native.lean:1:theorem n : 2 + 2 = 4 := by native_decide",
        "error: Bits.lean:1:example : True ∧ True := by constructor <;> bv_decide",
        "forbidden: 7 forbidden lines",
    ] {
        assert!(said.contains(hit), "{hit} in\n{said}");
    }
    fs::remove_dir_all(test)
}

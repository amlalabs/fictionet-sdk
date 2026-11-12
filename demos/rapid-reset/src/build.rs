//! Builds every target from pinned sources: the Go server once per x/net
//! module file in `targets/go`, the h2 server once per Cargo manifest and
//! lock file in `targets/h2`, and nginx from release tarballs checked
//! against their published SHA-256.

use std::fs;
use std::io;
use std::path::Path;
use std::process::Command;

use crate::target::{Family, TARGETS};

/// nginx release tarballs from nginx.org and their SHA-256.
const NGINX: &[(&str, &str)] = &[
    (
        "1.25.2",
        "05dd6d9356d66a74e61035f2a42162f8c754c97cf1ba64e7a801ba158d6c0711",
    ),
    (
        "1.31.8",
        "0652b760b3b772d2ec17b47c2fc15d9a95e6fe35cd5b877eadc1a62d9bc75af1",
    ),
];

fn run(c: &mut Command) -> io::Result<()> {
    let status = c.status()?;
    if status.success() {
        Ok(())
    } else {
        Err(io::Error::other(format!("{c:?} failed: {status}")))
    }
}

pub fn build(out: &Path) -> io::Result<()> {
    let go = Path::new(env!("CARGO_MANIFEST_DIR")).join("targets/go");
    let out = std::path::absolute(out)?;
    fs::create_dir_all(out.join("bin"))?;
    for t in TARGETS.iter().filter(|t| t.family == Family::Go) {
        let version = t.name.trim_start_matches("go-xnet-");
        let modfile = format!("go.xnet-{version}.mod");
        let mut c = Command::new("go");
        c.current_dir(&go)
            .env("GOFLAGS", "")
            .args(["build", "-trimpath"]);
        // go.mod pins the current x/net; the others have files of their own.
        if go.join(&modfile).exists() {
            c.arg(format!("-modfile={modfile}"));
        }
        run(c.arg("-o").arg(out.join("bin").join(t.name)).arg("."))?;
        println!("built {}", t.name);
    }
    // The h2 server once per manifest and lock file in `targets/h2`, each in
    // a directory of its own, with the lock file's versions and checksums.
    let h2 = Path::new(env!("CARGO_MANIFEST_DIR")).join("targets/h2");
    for t in TARGETS.iter().filter(|t| t.family == Family::H2) {
        let dir = out.join("h2").join(t.name);
        fs::create_dir_all(dir.join("src"))?;
        fs::copy(
            h2.join(format!("Cargo.{}.toml", t.name)),
            dir.join("Cargo.toml"),
        )?;
        fs::copy(
            h2.join(format!("Cargo.{}.lock", t.name)),
            dir.join("Cargo.lock"),
        )?;
        fs::copy(h2.join("main.rs"), dir.join("src/main.rs"))?;
        let target_dir = out.join("h2").join("target");
        run(Command::new("cargo")
            .current_dir(&dir)
            .args(["build", "--release", "--locked", "--target-dir"])
            .arg(&target_dir))?;
        fs::copy(
            target_dir.join("release/h2server"),
            out.join("bin").join(t.name),
        )?;
        println!("built {}", t.name);
    }
    let src = out.join("src");
    fs::create_dir_all(&src)?;
    for (version, sha256) in NGINX {
        let tarball = src.join(format!("nginx-{version}.tar.gz"));
        if !tarball.exists() {
            run(Command::new("curl")
                .args(["-sSfL", "-o"])
                .arg(&tarball)
                .arg(format!("https://nginx.org/download/nginx-{version}.tar.gz")))?;
        }
        let sum = Command::new("sha256sum").arg(&tarball).output()?;
        let sum = String::from_utf8_lossy(&sum.stdout);
        if sum.split_whitespace().next() != Some(sha256) {
            return Err(io::Error::other(format!(
                "{} does not have the pinned SHA-256",
                tarball.display()
            )));
        }
        let tree = out.join("tree");
        fs::create_dir_all(&tree)?;
        run(Command::new("tar")
            .arg("-xzf")
            .arg(&tarball)
            .arg("-C")
            .arg(&tree))?;
        let dir = tree.join(format!("nginx-{version}"));
        let prefix = out.join(format!("nginx-{version}"));
        run(Command::new("./configure")
            .current_dir(&dir)
            .arg(format!("--prefix={}", prefix.display()))
            .args([
                "--with-http_v2_module",
                "--without-http_rewrite_module",
                "--without-http_gzip_module",
                "--with-cc-opt=-O2 -Wno-error",
            ]))?;
        run(Command::new("make").current_dir(&dir).arg("-j4"))?;
        run(Command::new("make").current_dir(&dir).arg("install"))?;
        println!("built nginx-{version}");
    }
    Ok(())
}

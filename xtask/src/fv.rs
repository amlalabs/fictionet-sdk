//! `cargo xtask fv [--random N] [target]...`: builds the fuzz targets in
//! `fv/` as static riscv64 Linux programs and runs each one under
//! `qemu-riscv64` on its seeds and on N random inputs (256 by default).
//!
//! The programs are the shape of the ones the binary proofs are about:
//! static, linked against musl, the standard library compiled again
//! (`-Zbuild-std`) for RV64G with panics that abort at once, and no
//! compressed instructions in the Rust code. The musl `libc.a` and `libunwind.a` come
//! from rustup's riscv64gc target and have compressed instructions; OSS
//! Verify's builder links its own RV64G musl instead. The program's `main`
//! is `fv/src/driver.rs`, which reads OSS Verify's input files: six bytes
//! of header, then the payload.
//!
//! A run passes when it exits with status 0. Any other status fails the
//! command, with the input that gave it. It needs `clang` (to compile
//! ring's C code and to drive the link, with rust-lld) and
//! `qemu-riscv64` on `PATH`, and the toolchain in `fv/rust-toolchain.toml`
//! with its riscv64 target and `rust-src`.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use crate::Result;

const TARGET: &str = "riscv64gc-unknown-linux-musl";
const LIMIT: Duration = Duration::from_secs(120);

pub fn run(args: &[String]) -> Result {
    if args.first().map(String::as_str) == Some("breakages") {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or("xtask lives in the repository")?;
        return crate::fv_breakages::run(root, &args[1..]);
    }
    if args.first().map(String::as_str) == Some("findings") {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or("xtask lives in the repository")?;
        return crate::fv_findings::run(root, &args[1..]);
    }
    let mut random = "256".to_string();
    let mut only = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "--random" {
            random = args.next().ok_or("--random takes a count")?.clone();
        } else {
            only.push(arg.clone());
        }
    }
    let fv = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?
        .join("fv");
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| fv.join("target"));
    let inputs = target_dir.join("fv-inputs");
    if inputs.exists() {
        std::fs::remove_dir_all(&inputs)?;
    }

    // The inputs, written by a program built for this machine.
    let status = cargo(&fv)
        .args(["run", "--release", "--quiet", "--example", "inputs", "--"])
        .arg(&inputs)
        .arg(&random)
        .args(&only)
        .status()?;
    if !status.success() {
        return Err("writing the inputs failed".into());
    }

    // The riscv64 programs.
    let sysroot = String::from_utf8(cargo_rustc(&fv, &["--print", "sysroot"])?)?;
    let host = String::from_utf8(cargo_rustc(&fv, &["-vV"])?)?
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
        .ok_or("rustc names no host")?;
    let gcc_ld = Path::new(sysroot.trim()).join(format!("lib/rustlib/{host}/bin/gcc-ld"));
    let rustflags = [
        "--cfg fv_driver",
        // A panic aborts at once: no message, formatting or backtrace code
        // in the binary, which a proof would otherwise have to carry.
        "-Zunstable-options -Cpanic=immediate-abort",
        "-C target-feature=-c,-zca,-zcd,+crt-static",
        "-C relocation-model=static",
        "-C link-self-contained=yes",
        "-C link-arg=--target=riscv64-unknown-linux-musl",
        "-C link-arg=-fuse-ld=lld",
        &format!("-C link-arg=-B{}", gcc_ld.display()),
    ]
    .join(" ");
    let targets: Vec<String> = std::fs::read_dir(&inputs)?
        .map(|e| Ok(e?.file_name().to_string_lossy().into_owned()))
        .collect::<Result<_>>()?;
    let mut build = cargo(&fv);
    build
        .args([
            "build",
            "--release",
            "-Zbuild-std=std,panic_abort",
            "--target",
            TARGET,
            // The form the binary proofs are about: no test-run limits.
            "--features",
            "proved",
        ])
        .env(
            "CARGO_TARGET_RISCV64GC_UNKNOWN_LINUX_MUSL_RUSTFLAGS",
            rustflags,
        )
        .env("CARGO_TARGET_RISCV64GC_UNKNOWN_LINUX_MUSL_LINKER", "clang")
        .env("CC_riscv64gc_unknown_linux_musl", "clang")
        .env(
            "CFLAGS_riscv64gc_unknown_linux_musl",
            "--target=riscv64-unknown-linux-musl -march=rv64g -mabi=lp64d",
        )
        .env("AR_riscv64gc_unknown_linux_musl", "llvm-ar");
    for t in &targets {
        build.args(["--bin", t]);
    }
    if !build.status()?.success() {
        return Err("the riscv64 build failed".into());
    }

    // Every target on every input, under qemu, a few at a time.
    let bin = target_dir.join(TARGET).join("release");
    let mut jobs = Vec::new();
    for t in &targets {
        let mut files: Vec<PathBuf> = std::fs::read_dir(inputs.join(t))?
            .map(|e| Ok(e?.path()))
            .collect::<Result<_>>()?;
        files.sort();
        jobs.extend(files.into_iter().map(|f| (t.clone(), f)));
    }
    let failures = Mutex::new(Vec::new());
    let queue = Mutex::new(jobs.iter());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
                while let Some((t, file)) = { queue.lock().expect("not poisoned").next() } {
                    let result = qemu(&bin.join(t), file);
                    if result != "0" {
                        failures
                            .lock()
                            .expect("not poisoned")
                            .push(format!("{t}: {result} on {}", file.display()));
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().expect("not poisoned");
    for t in &targets {
        let n = jobs.iter().filter(|(name, _)| name == t).count();
        let broke = failures
            .iter()
            .filter(|f| f.starts_with(&format!("{t}:")))
            .count();
        println!("{t}: {} of {n} inputs exit 0", n - broke);
    }
    if failures.is_empty() {
        Ok(())
    } else {
        for f in &failures {
            eprintln!("{f}");
        }
        Err(format!("{} runs did not exit 0", failures.len()).into())
    }
}

fn cargo(fv: &Path) -> Command {
    // The toolchain comes from fv/rust-toolchain.toml, through rustup.
    let mut c = Command::new("cargo");
    c.current_dir(fv)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTFLAGS");
    c
}

fn cargo_rustc(fv: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let out = Command::new("rustc")
        .current_dir(fv)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("RUSTC")
        .args(args)
        .output()?;
    if out.status.success() {
        Ok(out.stdout)
    } else {
        Err(format!("rustc {args:?} failed").into())
    }
}

/// The exit status of one run, as text: a number, `signal`, or `timeout`.
fn qemu(program: &Path, input: &Path) -> String {
    // No core files: a failing run aborts, and qemu would write one into
    // the working directory for each.
    let child = Command::new("sh")
        .args(["-c", "ulimit -c 0 && exec qemu-riscv64 \"$0\" \"$1\""])
        .arg(program)
        .arg(input)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn();
    let Ok(mut child) = child else {
        return "qemu did not start".into();
    };
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                return status.code().map_or("signal".into(), |c| c.to_string());
            }
            Ok(None) if start.elapsed() > LIMIT => {
                let _ = child.kill();
                let _ = child.wait();
                return "timeout".into();
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(e) => return e.to_string(),
        }
    }
}

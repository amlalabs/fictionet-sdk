//! Translation of shipping Rust and checking its Aeneas proofs.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

enum Area {
    Containers,
    Seq,
    GrownSeq,
    TableFifo,
    Arena,
    Checksum,
    Http,
    HttpDecoder,
    Hpack,
}

impl Area {
    fn directory(&self) -> &str {
        match self {
            Self::Containers | Self::Seq | Self::GrownSeq | Self::TableFifo | Self::Arena => {
                "containers"
            }
            Self::Checksum => "checksum",
            Self::Http | Self::HttpDecoder => "http",
            Self::Hpack => "hpack",
        }
    }

    fn package(&self) -> &str {
        match self {
            Self::Containers | Self::Seq | Self::TableFifo => "fictionet-containers-verification",
            Self::Arena | Self::GrownSeq => "fictionet-buf",
            Self::Checksum => "checksum",
            Self::Http | Self::HttpDecoder | Self::Hpack => "fictionet",
        }
    }

    fn output(&self) -> &str {
        match self {
            Self::HttpDecoder => "http-decoder",
            Self::Seq => "seq",
            Self::GrownSeq => "grown-seq",
            Self::TableFifo => "table-fifo",
            Self::Arena => "arena",
            _ => self.directory(),
        }
    }
}

pub fn run(args: &[String]) -> Result {
    let area = match args.first().map(String::as_str) {
        Some("containers") => Area::Containers,
        Some("seq") => Area::Seq,
        Some("grown-seq") => Area::GrownSeq,
        Some("table-fifo") => Area::TableFifo,
        Some("arena") => Area::Arena,
        Some("checksum") => Area::Checksum,
        Some("http") => Area::Http,
        Some("http-decoder") => Area::HttpDecoder,
        Some("hpack") => Area::Hpack,
        _ => {
            return Err(
                "expected aeneas seq|grown-seq|table-fifo|containers|arena|checksum|http|http-decoder|hpack [translate|lean|all]"
                    .into(),
            );
        }
    };
    let stage = args.get(1).map(String::as_str).unwrap_or("all");
    if args.len() > 2 || !matches!(stage, "translate" | "lean" | "all") {
        return Err(
            "expected aeneas seq|grown-seq|table-fifo|containers|arena|checksum|http|http-decoder|hpack [translate|lean|all]".into(),
        );
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let source = root.join("verification/aeneas").join(area.directory());
    let rust = if matches!(area, Area::Arena | Area::GrownSeq) {
        root.join("buf")
    } else if matches!(area, Area::Http | Area::HttpDecoder | Area::Hpack) {
        root.to_path_buf()
    } else {
        source.clone()
    };
    let target = crate::target_dir(root);
    let output = target.join("aeneas").join(area.output());
    std::fs::create_dir_all(&output)?;
    let home = PathBuf::from(std::env::var_os("HOME").ok_or("HOME is not set")?);
    let charon = std::env::var_os("CHARON")
        .map(PathBuf::from)
        .unwrap_or_else(|| target.join("release/charon"));
    let aeneas = std::env::var_os("AENEAS")
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join("tools/aeneas/bin/aeneas"));
    let lake = std::env::var_os("LAKE")
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".elan/bin/lake"));
    let llbc = output.join(match area {
        Area::Seq => "Seq.llbc",
        Area::GrownSeq => "GrownSeq.llbc",
        Area::TableFifo => "TableFifo.llbc",
        Area::Arena => "Arena.llbc",
        Area::Containers => "Containers.llbc",
        Area::Http => "Http.llbc",
        Area::HttpDecoder => "HttpDecoder.llbc",
        Area::Hpack => "Hpack.llbc",
        _ => "checksum.llbc",
    });
    let lean = match area {
        Area::Checksum | Area::Http | Area::Hpack => source.join("lean"),
        _ => source.clone(),
    };
    if matches!(stage, "translate" | "all") {
        let mut command = scoped(charon, Gib(16));
        command.current_dir(&rust).arg("cargo");
        match area {
            Area::HttpDecoder => command.arg("--start-from=crate::stdlib::protocols::http1::RequestEvents::scan_request"),
            Area::Hpack => command.arg(
                "--start-from=crate::stdlib::protocols::prefix_int::read,crate::stdlib::protocols::prefix_int::write",
            ),
            Area::Http => command.args([
                "--include=core::option",
                "--start-from=crate::stdlib::protocols::http1::request_framing,crate::stdlib::protocols::http1::check_framing_fields,crate::stdlib::protocols::http1::complete_transfer",
            ]),
            Area::Checksum => command.args([
                "--start-from",
                "checksum::checksum::sum,checksum::checksum::checksum,checksum::checksum::fold,checksum::checksum::update",
            ]),
            Area::Seq => command.args([
                "--include=core::option",
                "--start-from=crate::fixed::Seq::push,crate::fixed::Seq::pop,crate::fixed::Seq::get,crate::fixed::Seq::len,crate::fixed::Seq::is_empty",
            ]),
            Area::GrownSeq => command.args([
                "--include=core::option",
                "--start-from=crate::store::grown::Seq::new,crate::store::grown::Seq::push,crate::store::grown::Seq::get,crate::store::grown::Seq::len,crate::store::grown::Seq::is_empty",
            ]),
            Area::TableFifo => command.args([
                "--include=core::option",
                "--start-from=crate::fixed::Fifo::push_back,crate::fixed::Fifo::pop_front,crate::fixed::Fifo::front,crate::fixed::Table::len,crate::fixed::Table::is_empty",
            ]),
            Area::Arena => command.arg("--start-from=crate::arena"),
            _ => &mut command,
        };
        command
            .args(["--preset=aeneas", "--sysroot", "default", "--dest-file"])
            .arg(&llbc)
            .args([
                "--",
                "-p",
                area.package(),
                "--lib",
                "--release",
                "--ignore-rust-version",
            ])
            .env("CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS", "true");
        measured(&mut command, &target, &output, "charon")?;
        let mut command = scoped(aeneas, Gib(16));
        match area {
            Area::Hpack => command.args([
                "-namespace",
                "HpackRust",
                "-split-files",
                "-subdir",
                "HpackRust",
            ]),
            Area::Http => command.args([
                "-namespace",
                "HttpRust",
                "-split-files",
                "-subdir",
                "HttpRust",
            ]),
            Area::Seq => command.args(["-namespace", "ContainersSeq"]),
            Area::GrownSeq => command.args(["-namespace", "ContainersGrownSeq"]),
            Area::TableFifo => command.args(["-split-files", "-subdir", "TableFifo"]),
            Area::Checksum => command.args(["-split-files", "-subdir", "Checksum"]),
            _ => &mut command,
        };
        command.arg("-warnings-as-errors");
        // Translate in place only when asked to; a full run translates
        // afresh and fails if the checked-in Lean no longer matches the Rust.
        let checked_in = !matches!(area, Area::Containers | Area::Arena | Area::HttpDecoder);
        let extracted = if checked_in && stage == "translate" {
            lean.clone()
        } else {
            let fresh = output.join("lean");
            if fresh.exists() {
                std::fs::remove_dir_all(&fresh)?;
            }
            fresh
        };
        std::fs::create_dir_all(&extracted)?;
        command
            .current_dir(&source)
            .args(["-backend", "lean", "-no-progress-bar", "-dest"])
            .arg(&extracted)
            .arg(&llbc);
        measured(&mut command, &target, &output, "aeneas")?;
        if checked_in && stage == "all" {
            unchanged(&extracted, &lean, &extracted, args[0].as_str())?;
        }
    }
    if matches!(stage, "lean" | "all") {
        if matches!(area, Area::Containers | Area::Arena | Area::HttpDecoder) {
            return Err("this target has open proof obligations; see verification/aeneas/README.md for its scope".into());
        }
        let proof = match area {
            Area::TableFifo => "TableFifoProofs",
            Area::GrownSeq => "GrownSeqProofs",
            _ => "Proofs",
        };
        let backend = std::env::var_os("AENEAS_LEAN")
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join("tools/aeneas/backends/lean"));
        backend_link(&root.join("verification/aeneas/.aeneas-lean"), &backend)?;
        // Lake keeps using the dependency paths a manifest recorded, which
        // may predate the link; resolve them afresh through it.
        let manifest = lean.join("lake-manifest.json");
        if manifest.exists() {
            std::fs::remove_file(manifest)?;
        }
        let mut command = scoped(&lake, Gib(16));
        command.current_dir(&lean).arg("build");
        command.arg(proof);
        measured(&mut command, &target, &output, "lake")?;
        let mut command = scoped(lake, Gib(16));
        // Check declarations synchronously so each recorded time includes its proof.
        command
            .current_dir(&lean)
            .args([
                "env",
                "lean",
                "--profile",
                "-DElab.async=false",
                "-DwarningAsError=true",
                "-Dtrace.profiler=true",
                "-Dtrace.profiler.threshold=1000000",
                "-Dtrace.Elab.command=true",
            ])
            .arg(format!("{proof}.lean"));
        measured(&mut command, &target, &output, "lean")?;
        axioms(&output.join("lean.log"))?;
    }
    Ok(())
}

/// Points `link`, which every proof package's lakefile names, at the Aeneas
/// Lean backend, so the packages build wherever the repository is checked
/// out.
fn backend_link(link: &Path, backend: &Path) -> Result {
    if !backend.join("lakefile.lean").exists() {
        return Err(format!(
            "no Aeneas Lean backend at {}; set AENEAS_LEAN",
            backend.display()
        )
        .into());
    }
    if std::fs::read_link(link).ok().as_deref() == Some(backend) {
        return Ok(());
    }
    if link.symlink_metadata().is_ok() {
        std::fs::remove_file(link)?;
    }
    std::os::unix::fs::symlink(backend, link)?;
    Ok(())
}

/// Fails unless every generated Lean file under `fresh` has a byte-equal
/// copy under `checked_in`, at the same path relative to `root`. Aeneas's
/// templates for hand-written definitions are not compared.
fn unchanged(root: &Path, checked_in: &Path, fresh: &Path, target: &str) -> Result {
    for entry in std::fs::read_dir(fresh)? {
        let path = entry?.path();
        if path.is_dir() {
            unchanged(root, checked_in, &path, target)?;
            continue;
        }
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or_default();
        if !name.ends_with(".lean") || name.ends_with("_Template.lean") {
            continue;
        }
        let relative = path.strip_prefix(root)?;
        let kept = checked_in.join(relative);
        if std::fs::read(&kept).ok() != Some(std::fs::read(&path)?) {
            return Err(format!(
                "{} does not match a fresh translation of the Rust; run `cargo xtask aeneas {target} translate`, then fix the proofs",
                kept.display()
            )
            .into());
        }
    }
    Ok(())
}

/// Prints the axioms each `#print axioms` in the proof check reports, and
/// fails on `sorry` or on any axiom beyond Lean's three standard ones.
fn axioms(log: &Path) -> Result {
    const STANDARD: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
    let text = std::fs::read_to_string(log)?;
    if text.contains("declaration uses `sorry`") {
        return Err(format!("a proof uses sorry; see {}", log.display()).into());
    }
    let marker = "depends on axioms: [";
    let mut rest = text.as_str();
    while let Some(at) = rest.find(marker) {
        let line_start = rest[..at].rfind('\n').map_or(0, |n| n + 1);
        let theorem = rest[line_start..at].trim();
        let list_start = at + marker.len();
        let list_end = list_start
            + rest[list_start..]
                .find(']')
                .ok_or_else(|| format!("unterminated axiom list in {}", log.display()))?;
        let used: Vec<&str> = rest[list_start..list_end]
            .split(',')
            .map(str::trim)
            .collect();
        println!("{theorem} axioms: {}", used.join(", "));
        if let Some(extra) = used.iter().find(|axiom| !STANDARD.contains(axiom)) {
            return Err(format!("{theorem} depends on {extra}; see {}", log.display()).into());
        }
        rest = &rest[list_end..];
    }
    Ok(())
}

fn measured(command: &mut Command, target: &Path, output: &Path, name: &str) -> Result {
    command
        .env("CARGO_BUILD_JOBS", "8")
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_TARGET_DIR", target);
    let start = Instant::now();
    let log = output.join(format!("{name}.log"));
    let (_, success) = crate::report::logged(command, &log)?;
    println!(
        "{name}: {:.3} seconds; {}",
        start.elapsed().as_secs_f64(),
        log.display()
    );
    if !success {
        return Err(format!("{name} failed; see {}", log.display()).into());
    }
    Ok(())
}

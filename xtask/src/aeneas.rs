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
    ChecksumArithmetic,
}

impl Area {
    fn directory(&self) -> &str {
        match self {
            Self::Containers | Self::Seq | Self::GrownSeq | Self::TableFifo | Self::Arena => {
                "containers"
            }
            Self::Checksum | Self::ChecksumArithmetic => "checksum",
        }
    }

    fn package(&self) -> &str {
        match self {
            Self::Containers | Self::Seq | Self::TableFifo => "fictionet-containers-verification",
            Self::Arena | Self::GrownSeq => "fictionet-buf",
            Self::Checksum | Self::ChecksumArithmetic => "checksum",
        }
    }

    fn output(&self) -> &str {
        match self {
            Self::ChecksumArithmetic => "checksum-arithmetic",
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
        Some("checksum-arithmetic") => Area::ChecksumArithmetic,
        _ => {
            return Err(
                "expected aeneas seq|grown-seq|table-fifo|checksum-arithmetic|containers|arena|checksum [translate|lean|all]"
                    .into(),
            );
        }
    };
    let stage = args.get(1).map(String::as_str).unwrap_or("all");
    if args.len() > 2 || !matches!(stage, "translate" | "lean" | "all") {
        return Err(
            "expected aeneas seq|grown-seq|table-fifo|checksum-arithmetic|containers|arena|checksum [translate|lean|all]".into(),
        );
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let source = root.join("verification/aeneas").join(area.directory());
    let rust = if matches!(area, Area::Arena | Area::GrownSeq) {
        root.join("buf")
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
        _ => "checksum.llbc",
    });
    let lean = match area {
        Area::Checksum | Area::ChecksumArithmetic => source.join("lean"),
        _ => source.clone(),
    };
    if matches!(stage, "translate" | "all") {
        let mut command = scoped(charon, Gib(16));
        command.current_dir(&rust).arg("cargo");
        match area {
            Area::ChecksumArithmetic => command.args([
                "--start-from",
                "checksum::checksum::fold,checksum::checksum::update",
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
            Area::Seq => command.args(["-namespace", "ContainersSeq"]),
            Area::GrownSeq => command.args(["-namespace", "ContainersGrownSeq"]),
            Area::TableFifo => command.args(["-split-files", "-subdir", "TableFifo"]),
            _ => &mut command,
        };
        command.arg("-warnings-as-errors");
        let extracted = if matches!(area, Area::Containers | Area::Arena | Area::Checksum) {
            output.join("lean")
        } else {
            lean.clone()
        };
        std::fs::create_dir_all(&extracted)?;
        command
            .current_dir(&source)
            .args(["-backend", "lean", "-no-progress-bar", "-dest"])
            .arg(&extracted)
            .arg(&llbc);
        measured(&mut command, &target, &output, "aeneas")?;
    }
    if matches!(stage, "lean" | "all") {
        if matches!(area, Area::Containers | Area::Arena | Area::Checksum) {
            return Err("this full target has open proof obligations; use its documented narrower proof target".into());
        }
        let proof = match area {
            Area::TableFifo => "TableFifoProofs",
            Area::GrownSeq => "GrownSeqProofs",
            _ => "Proofs",
        };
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

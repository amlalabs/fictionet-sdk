//! The `speed` check of `cargo xtask verify`: the benches of
//! `tools/bench/net` that run Fictionet and smoltcp side by side, on the
//! checked-out commit and on the commit of main it goes on top of. Both are
//! built and run every time, so there is no stored baseline.
//!
//! It fails when a row of ours is more than `WORSE_PERCENT` worse than on
//! main (instructions per call; goodput on the simulated links), when a
//! goodput path of ours stalls more often than on main, when a row of main's
//! is gone, or when a bench does not build, run or count. Time and cycles
//! grow with the machine's load, so they decide nothing.

use std::fs::{self, File};
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;

use serde::Serialize;

/// The branch whose speed a commit is held to.
const MAIN: &str = "refs/heads/claude/main-next";

/// A row of ours fails when it is worse than on main by more than this.
const WORSE_PERCENT: f64 = 10.0;

/// The width of the goodput table's stack column, after two spaces.
const GOODPUT_NAME: usize = 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Bench {
    Against,
    Workloads,
    Goodput,
}

impl Bench {
    const ALL: [Self; 3] = [Self::Against, Self::Workloads, Self::Goodput];

    /// Its Cargo target.
    const fn target(self) -> &'static str {
        match self {
            Self::Against => "against",
            Self::Workloads => "workloads",
            Self::Goodput => "goodput",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Stack {
    Fictionet,
    Smoltcp,
}

/// What a bench measured of one row.
#[derive(Clone, Copy, Debug, Serialize)]
#[serde(untagged)]
enum Measure {
    Call {
        instructions: f64,
        cycles: Option<f64>,
    },
    Path {
        mbit_per_second: f64,
        /// Silences longer than a round trip.
        stalls: u64,
        /// Segments sent again right after one: the timer's.
        stall_retransmissions: u64,
        instructions_per_mib: f64,
    },
}

/// One row of a bench's output.
#[derive(Debug)]
struct Row {
    bench: Bench,
    case: String,
    stack: Stack,
    measure: Measure,
}

/// One row on main and on the commit.
#[derive(Debug, Serialize)]
struct Compared {
    bench: Bench,
    case: String,
    stack: Stack,
    main: Option<Measure>,
    commit: Option<Measure>,
    /// Of the instructions per call, or of the goodput.
    change_percent: Option<f64>,
    /// Why the row fails the check.
    failure: Option<String>,
}

/// The check's part of the record.
#[derive(Serialize)]
struct Details {
    /// The commit of main compared with.
    main: String,
    rows: Vec<Compared>,
}

/// Runs the check on `root`, building under `target`, with each bench's own
/// output in `folder`.
pub fn check(
    root: &Path,
    target: &Path,
    folder: &Path,
    log: &mut File,
) -> io::Result<(bool, Option<serde_json::Value>)> {
    let main = main_commit(root)?;
    let target = target.join("speed");
    let main_tree = checkout(root, &target, &main)?;
    let (main_rows, commit_rows) = thread::scope(|scope| {
        let on_main =
            scope.spawn(|| rows(&main_tree, &target.join("main"), &folder.join("speed-main")));
        let on_commit = rows(root, &target.join("commit"), &folder.join("speed-commit"));
        (on_main.join().expect("main's benches panicked"), on_commit)
    });
    let rows = compare(main_rows?, commit_rows?);
    writeln!(log, "main is {main}")?;
    for row in &rows {
        write_row(log, row)?;
    }
    let passed = rows.iter().all(|row| row.failure.is_none());
    let details = serde_json::to_value(Details { main, rows }).map_err(Error::other)?;
    Ok((passed, Some(details)))
}

/// The commit of main that HEAD goes on top of. A commit already on main
/// is held to its parent.
fn main_commit(root: &Path) -> io::Result<String> {
    let base = crate::git(root, &["merge-base", "HEAD", MAIN])?;
    if base == crate::git(root, &["rev-parse", "HEAD"])? {
        crate::git(root, &["rev-parse", "HEAD~1"])
    } else {
        Ok(base)
    }
}

/// `commit` checked out under `target`, in a clone that borrows `root`'s
/// objects and leaves nothing behind in its repository. Git rewrites only
/// the files that changed, so Cargo builds only those again. The proofs,
/// most of the repository's size, stay out.
fn checkout(root: &Path, target: &Path, commit: &str) -> io::Result<PathBuf> {
    let tree = target.join("main-tree");
    if !tree.join(".git").exists() {
        fs::create_dir_all(&tree)?;
        let [from, to] = [root, &tree].map(|path| path.to_string_lossy().into_owned());
        crate::git(
            root,
            &["clone", "--quiet", "--shared", "--no-checkout", &from, &to],
        )?;
        crate::git(
            &tree,
            &["sparse-checkout", "set", "--no-cone", "/*", "!*.lean"],
        )?;
    }
    crate::git(
        &tree,
        &["checkout", "--quiet", "--force", "--detach", commit],
    )?;
    Ok(tree)
}

/// Builds the benches of `tree` in `target` and runs them; their output goes
/// to `<output>-<bench>.log`.
fn rows(tree: &Path, target: &Path, output: &Path) -> io::Result<Vec<Row>> {
    let programs = build(tree, target)?;
    let mut rows = Vec::new();
    for (bench, program) in Bench::ALL.into_iter().zip(programs) {
        allow_counters(&program)?;
        let ran = Command::new(&program)
            .current_dir(tree)
            .arg("--bench")
            .output()?;
        // The counts go to stderr, apart from divan's table.
        let [table, counts] =
            [&ran.stdout, &ran.stderr].map(|text| String::from_utf8_lossy(text).into_owned());
        let log = format!("{}-{}.log", output.display(), bench.target());
        fs::write(&log, format!("{table}{counts}"))?;
        if !ran.status.success() {
            return Err(Error::other(format!(
                "{}: {}; output: {log}\n{counts}",
                bench.target(),
                ran.status
            )));
        }
        let read = match bench {
            Bench::Against | Bench::Workloads => call_rows(bench, &counts),
            Bench::Goodput => path_rows(&table),
        }
        .map_err(|error| Error::other(format!("{error}; output: {log}")))?;
        if read.is_empty() {
            return Err(Error::other(format!(
                "{} counted nothing; output: {log}",
                bench.target()
            )));
        }
        rows.extend(read);
    }
    Ok(rows)
}

/// The programs of `Bench::ALL`, built in `tree` with its own toolchain.
fn build(tree: &Path, target: &Path) -> io::Result<[PathBuf; 3]> {
    let mut command = Command::new("cargo");
    command
        .current_dir(tree)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env("CARGO_TARGET_DIR", target)
        .args(["bench", "--package", "fictionet-net-bench", "--no-run"])
        .args(["--message-format", "json-render-diagnostics"]);
    for bench in Bench::ALL {
        command.args(["--bench", bench.target()]);
    }
    let built = command.output()?;
    if !built.status.success() {
        return Err(Error::other(format!(
            "the benches of {} do not build: {}\n{}",
            tree.display(),
            built.status,
            String::from_utf8_lossy(&built.stderr)
        )));
    }
    let messages = built
        .stdout
        .split(|&byte| byte == b'\n')
        .filter(|line| !line.is_empty())
        .map(serde_json::from_slice)
        .collect::<Result<Vec<serde_json::Value>, _>>()
        .map_err(Error::other)?;
    let program = |bench: Bench| {
        messages
            .iter()
            .filter(|message| message["target"]["name"] == bench.target())
            .find_map(|message| message["executable"].as_str())
            .map(PathBuf::from)
            .ok_or_else(|| Error::other(format!("cargo built no program for {}", bench.target())))
    };
    let [against, workloads, goodput] = Bench::ALL.map(program);
    Ok([against?, workloads?, goodput?])
}

/// Lets `program` count its own instructions where the kernel keeps the
/// counters from ordinary programs (Debian's and Ubuntu's level above 2).
fn allow_counters(program: &Path) -> io::Result<()> {
    let Ok(level) = fs::read_to_string("/proc/sys/kernel/perf_event_paranoid") else {
        return Ok(());
    };
    if level.trim().parse::<i32>().map_err(Error::other)? <= 2 {
        return Ok(());
    }
    let set = Command::new("sudo")
        .args(["--non-interactive", "setcap", "cap_perfmon+ep"])
        .arg(program)
        .output()?;
    if set.status.success() {
        Ok(())
    } else {
        Err(Error::other(format!(
            "sudo setcap cap_perfmon+ep {}: {}{}",
            program.display(),
            set.status,
            String::from_utf8_lossy(&set.stderr)
        )))
    }
}

/// The rows `fictionet_bench_support` prints, one a line:
/// `<name> <case> <stack>: <n> instructions, <n> cycles, ...`, or
/// `...: not counted`, which is an error here.
fn call_rows(bench: Bench, counts: &str) -> io::Result<Vec<Row>> {
    let mut rows = Vec::new();
    for line in counts.lines() {
        let Some((name, counted)) = line.rsplit_once(": ").filter(|(_, counted)| {
            *counted == "not counted" || counted.contains(" instructions, ")
        }) else {
            continue;
        };
        let unread = || Error::other(format!("{}: no count in: {line}", bench.target()));
        let (case, stack) = name.rsplit_once(' ').ok_or_else(unread)?;
        let stack = match stack {
            "fictionet" => Stack::Fictionet,
            "smoltcp" => Stack::Smoltcp,
            _ => return Err(unread()),
        };
        let mut columns = counted.split(", ");
        let mut column = |unit: &str| {
            columns
                .next()
                .and_then(|text| text.strip_suffix(unit))
                .and_then(|text| text.parse::<f64>().ok())
        };
        let instructions = column(" instructions")
            .filter(|&count| count > 0.0)
            .ok_or_else(unread)?;
        rows.push(Row {
            bench,
            case: case.to_owned(),
            stack,
            measure: Measure::Call {
                instructions,
                cycles: column(" cycles"),
            },
        });
    }
    Ok(rows)
}

/// The rows of the goodput bench's tables: `== <path> == ...`, then per
/// stack its name and its columns.
fn path_rows(table: &str) -> io::Result<Vec<Row>> {
    let mut rows = Vec::new();
    let mut path = "";
    for line in table.lines() {
        if let Some((name, _)) = line
            .strip_prefix("== ")
            .and_then(|rest| rest.split_once(" == "))
        {
            path = name;
            continue;
        }
        let Some((name, columns)) = line
            .strip_prefix("  ")
            .and_then(|rest| rest.split_at_checked(GOODPUT_NAME))
        else {
            continue;
        };
        let (stack, controller) = match name.trim_end().split_once(' ') {
            Some(("ours", controller)) => (Stack::Fictionet, controller),
            Some(("smoltcp", controller)) => (Stack::Smoltcp, controller),
            _ => continue,
        };
        let unread = || Error::other(format!("goodput: no count in: {line}"));
        let columns: Vec<&str> = columns.split_whitespace().collect();
        let number = |at: usize| columns.get(at).and_then(|text| text.parse::<f64>().ok());
        let count = |at: usize| columns.get(at).and_then(|text| text.parse::<u64>().ok());
        rows.push(Row {
            bench: Bench::Goodput,
            case: format!("{path}, {controller}"),
            stack,
            measure: Measure::Path {
                mbit_per_second: number(0).ok_or_else(unread)?,
                stall_retransmissions: count(5).ok_or_else(unread)?,
                stalls: count(6).ok_or_else(unread)?,
                instructions_per_mib: number(13).ok_or_else(unread)?,
            },
        });
    }
    Ok(rows)
}

/// Each row of the commit beside main's, then main's rows that are gone.
fn compare(mut main: Vec<Row>, commit: Vec<Row>) -> Vec<Compared> {
    let mut rows: Vec<Compared> = commit
        .into_iter()
        .map(|row| {
            let before = main
                .iter()
                .position(|before| {
                    (before.bench, before.stack, &before.case) == (row.bench, row.stack, &row.case)
                })
                .map(|at| main.remove(at).measure);
            let change_percent = before.and_then(|before| change(before, row.measure));
            let failure = before
                .filter(|_| row.stack == Stack::Fictionet)
                .and_then(|before| failure(before, row.measure));
            Compared {
                bench: row.bench,
                case: row.case,
                stack: row.stack,
                main: before,
                commit: Some(row.measure),
                change_percent,
                failure,
            }
        })
        .collect();
    rows.extend(main.into_iter().map(|gone| Compared {
        bench: gone.bench,
        case: gone.case,
        stack: gone.stack,
        main: Some(gone.measure),
        commit: None,
        change_percent: None,
        failure: Some("main has this row and the commit does not".to_owned()),
    }));
    rows
}

/// The change from `main` to `commit`, in percent of main.
fn change(main: Measure, commit: Measure) -> Option<f64> {
    let (main, commit) = match (main, commit) {
        (
            Measure::Call { instructions, .. },
            Measure::Call {
                instructions: now, ..
            },
        ) => (instructions, now),
        (
            Measure::Path {
                mbit_per_second, ..
            },
            Measure::Path {
                mbit_per_second: now,
                ..
            },
        ) => (mbit_per_second, now),
        _ => return None,
    };
    (main > 0.0).then(|| (commit - main) / main * 100.0)
}

/// Why `commit` is worse than `main`, if it is.
fn failure(main: Measure, commit: Measure) -> Option<String> {
    let change = change(main, commit).unwrap_or(0.0);
    match (main, commit) {
        (
            Measure::Path {
                stalls,
                stall_retransmissions,
                ..
            },
            Measure::Path {
                stalls: stalls_now,
                stall_retransmissions: retransmissions_now,
                ..
            },
        ) => {
            if change < -WORSE_PERCENT {
                Some(format!("goodput {change:+.1}%"))
            } else if stalls_now > stalls || retransmissions_now > stall_retransmissions {
                Some("a stall main does not have".to_owned())
            } else {
                None
            }
        }
        _ => (change > WORSE_PERCENT).then(|| format!("instructions per call {change:+.1}%")),
    }
}

/// One line of the log.
fn write_row(log: &mut File, row: &Compared) -> io::Result<()> {
    let shown = |measure: Option<Measure>| match measure {
        None => "none".to_owned(),
        Some(Measure::Call { instructions, .. }) => format!("{instructions:.1} instructions"),
        Some(Measure::Path {
            mbit_per_second,
            stalls,
            ..
        }) => format!("{mbit_per_second:.2} Mbit/s, {stalls} stalls"),
    };
    let stack = match row.stack {
        Stack::Fictionet => "fictionet",
        Stack::Smoltcp => "smoltcp",
    };
    if let Some(failure) = &row.failure {
        write!(log, "FAILED ({failure}): ")?;
    }
    writeln!(
        log,
        "{} {}, {stack}: {} on main, {} now{}",
        row.bench.target(),
        row.case,
        shown(row.main),
        shown(row.commit),
        row.change_percent
            .map_or_else(String::new, |change| format!(" ({change:+.1}%)"))
    )
}

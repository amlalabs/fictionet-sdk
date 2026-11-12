//! Reading the records back: what goes up the ladder, what is flagged,
//! and the Markdown tables of `results/report.md`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use crate::client::{Ending, Record};
use crate::motif::Lasso;
use crate::search::{self, Flags};
use crate::target::TARGETS;

const MIB: f64 = (1 << 20) as f64;

/// One run on one line.
pub fn line(r: &Record) -> String {
    format!(
        "{:<16} {:>8} B  {:<28} user cpu {:>8.1} ms  peak {:>8.2} MiB  held {:>8.2} MiB  unread {:>8} B  responses {:>6}  resets {:>6}  {}",
        r.target,
        r.lasso_bytes,
        ending(&r.ending),
        r.cpu_us as f64 / 1000.0,
        r.peak_bytes as f64 / MIB,
        r.held_bytes as f64 / MIB,
        r.unread,
        r.server.responses,
        r.server.resets.values().sum::<u64>(),
        r.lasso
    )
}

pub fn ending(e: &Ending) -> String {
    match e {
        Ending::Complete => "complete".into(),
        Ending::GoAway(code) => format!("GOAWAY({code})"),
        Ending::Closed => "closed by server".into(),
        Ending::Stalled(why) => format!("stalled: {why}"),
        Ending::Illegal(_) => "illegal".into(),
        Ending::TimedOut => "timed out".into(),
        Ending::ServerDied => "server died".into(),
    }
}

/// Runs grouped by lasso, each group in size order.
fn by_lasso(records: &[Record]) -> Vec<(Lasso, Vec<&Record>)> {
    let mut groups: BTreeMap<String, (Lasso, Vec<&Record>)> = BTreeMap::new();
    for r in records {
        groups
            .entry(r.lasso.clone())
            .or_insert_with(|| (r.spec.clone(), Vec::new()))
            .1
            .push(r);
    }
    groups
        .into_values()
        .map(|(l, mut runs)| {
            runs.sort_by_key(|r| r.size);
            (l, runs)
        })
        .collect()
}

pub fn flagged(records: &[Record]) -> Vec<(Lasso, Flags)> {
    by_lasso(records)
        .into_iter()
        .map(|(l, runs)| {
            let f = search::flags(&runs);
            (l, f)
        })
        .collect()
}

/// The lassos the screen sends up the ladder: those whose peak memory grew
/// by `MEMORY_PER_BYTE` per input byte between the screen's sizes, those
/// flagged, and the `COSTLIEST` by CPU per byte among those the server
/// took in full.
pub fn picked(screen: &[Record]) -> Vec<Lasso> {
    let groups = by_lasso(screen);
    let mut picked = Vec::new();
    let mut costly = Vec::new();
    for (lasso, runs) in &groups {
        let [.., a, b] = runs.as_slice() else {
            continue;
        };
        let g = search::growth(a, b);
        let complete = matches!(b.ending, Ending::Complete);
        if search::flags(runs).any() || (complete && g.memory_per_byte >= search::MEMORY_PER_BYTE) {
            picked.push(lasso.clone());
        } else if complete {
            costly.push((g.cpu_ns_per_byte, lasso.clone()));
        }
    }
    costly.sort_by(|a, b| b.0.total_cmp(&a.0));
    picked.extend(costly.into_iter().take(search::COSTLIEST).map(|(_, l)| l));
    picked
}

fn read(path: &Path) -> Vec<Record> {
    crate::read_records(path)
}

fn curve(runs: &[&Record]) -> String {
    runs.iter()
        .map(|r| {
            format!(
                "{} KiB: {:.0} ms, {:.1} MiB, {}",
                r.lasso_bytes >> 10,
                r.cpu_us as f64 / 1000.0,
                r.peak_bytes as f64 / MIB,
                ending(&r.ending)
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn flag_names(f: &Flags) -> String {
    let mut names = Vec::new();
    if f.unbounded_memory {
        names.push("unbounded memory");
    }
    if f.superlinear {
        names.push("superlinear");
    }
    if f.server_died {
        names.push("server died");
    }
    if names.is_empty() {
        "-".into()
    } else {
        names.join(", ")
    }
}

/// Writes `results/report.md` and prints it.
pub fn report(results: &Path) -> io::Result<()> {
    let mut md = String::new();
    let tried: Vec<crate::search::Tried> = fs::read_to_string(results.join("lassos.jsonl"))
        .unwrap_or_default()
        .lines()
        .filter_map(|l| serde_json::from_str(l).ok())
        .collect();
    let _ = writeln!(
        md,
        "# Results\n\n{} lassos enumerated, {} admitted by the gate, {} searched (the rest have a lead their body does not need).\n",
        tried.len(),
        tried.iter().filter(|t| t.admitted).count(),
        tried.iter().filter(|t| t.searched).count()
    );
    for t in TARGETS {
        let dir = results.join(t.name);
        let screen = read(&dir.join("screen.jsonl"));
        if screen.is_empty() {
            continue;
        }
        let ladder = read(&dir.join("ladder.jsonl"));
        let _ = writeln!(md, "## {} ({})\n\n{}\n", t.name, t.version, t.advisories);
        let mut endings: BTreeMap<String, usize> = BTreeMap::new();
        for r in screen.iter().filter(|r| r.size == search::SCREEN[1]) {
            let key = match &r.ending {
                Ending::Stalled(_) => "stalled".into(),
                e => ending(e),
            };
            *endings.entry(key).or_default() += 1;
        }
        let loads: Vec<f64> = screen.iter().map(|r| r.load).collect();
        let _ = writeln!(
            md,
            "Screen: {} lassos at {} KiB and {} KiB; at {} KiB they ended {}. Load average during the screen: {:.1} to {:.1}.\n",
            by_lasso(&screen).len(),
            search::SCREEN[0] >> 10,
            search::SCREEN[1] >> 10,
            search::SCREEN[1] >> 10,
            endings
                .iter()
                .map(|(k, n)| format!("{k} {n}"))
                .collect::<Vec<_>>()
                .join(", "),
            loads.iter().cloned().fold(f64::INFINITY, f64::min),
            loads.iter().cloned().fold(0.0, f64::max),
        );
        let _ = writeln!(
            md,
            "| Lasso | Flags | CPU exponent | Memory per input byte | CPU ns per byte | Ladder |\n|---|---|---|---|---|---|"
        );
        let mut rows: Vec<_> = by_lasso(&ladder)
            .into_iter()
            .map(|(l, runs)| {
                let f = search::flags(&runs);
                let g = match runs.as_slice() {
                    [.., a, b] => Some(search::growth(a, b)),
                    _ => None,
                };
                (f, g, l, runs)
            })
            .collect();
        rows.sort_by(|a, b| {
            let key = |r: &(Flags, Option<search::Growth>, Lasso, Vec<&Record>)| {
                (
                    r.0.any(),
                    r.1.as_ref().map_or(0.0, |g| g.memory_per_byte),
                    r.1.as_ref().map_or(0.0, |g| g.cpu_ns_per_byte),
                )
            };
            let (ka, kb) = (key(a), key(b));
            kb.0.cmp(&ka.0)
                .then(kb.1.total_cmp(&ka.1))
                .then(kb.2.total_cmp(&ka.2))
        });
        for (f, g, l, runs) in &rows {
            let _ = writeln!(
                md,
                "| `{}` | {} | {} | {} | {} | {} |",
                l,
                flag_names(f),
                g.as_ref()
                    .and_then(|g| g.cpu_exponent)
                    .map_or("-".into(), |e| format!("{e:.2}")),
                g.as_ref()
                    .map_or("-".into(), |g| format!("{:.2}", g.memory_per_byte)),
                g.as_ref()
                    .map_or("-".into(), |g| format!("{:.0}", g.cpu_ns_per_byte)),
                curve(runs)
            );
        }
        md.push('\n');
    }
    let mut confirm = String::new();
    for t in TARGETS {
        let records = read(&results.join(t.name).join("confirm.jsonl"));
        for (l, runs) in by_lasso(&records) {
            let f = search::flags(&runs);
            let _ = writeln!(
                confirm,
                "| `{}` | {} | {} | {} |",
                l,
                t.name,
                flag_names(&f),
                curve(&runs)
            );
        }
    }
    if !confirm.is_empty() {
        let _ = writeln!(
            md,
            "## Every flagged lasso on every version\n\n| Lasso | Target | Flags | Ladder |\n|---|---|---|---|\n{confirm}"
        );
    }
    fs::write(results.join("report.md"), &md)?;
    print!("{md}");
    Ok(())
}

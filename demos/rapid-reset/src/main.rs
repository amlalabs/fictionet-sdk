//! Blind search for HTTP/2 resource bugs in real servers.
//!
//! ```text
//! rapid-reset build                 build every target from pinned sources
//! rapid-reset lassos                list every lasso and whether the gate admits it
//! rapid-reset search <target>       screen every admitted lasso, then the ladder
//! rapid-reset confirm [<target>...]  every flagged lasso on every version of its server
//! rapid-reset report                tables of the results, as Markdown
//! rapid-reset replay <file> [<target>...]  run a replay file again
//! rapid-reset demo                  the three largest findings, every version side by side
//! ```
//!
//! Options: `--build <dir>` (built targets, default `demos/rapid-reset/build`),
//! `--results <dir>` (default `demos/rapid-reset/results`), `--fictionet
//! <path>` (the `fictionet` command, default next to this one), `--limit
//! <n>` (search only the first n admitted lassos).

mod build;
mod client;
mod gate;
mod motif;
mod report;
mod search;
mod target;

use fictionet::stdlib::network::tcp;
use fictionet::{Cx, Seed, WorldSocket};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, Write as _};
use std::path::{Path, PathBuf};

use client::Record;
use motif::Lasso;
use target::{Dirs, Sandbox, Target};

/// The world's seed: its TCP's ports and sequence numbers come from it.
const SEED: u64 = 1;

struct Options {
    build: PathBuf,
    results: PathBuf,
    fictionet: PathBuf,
    limit: Option<usize>,
    rest: Vec<String>,
}

fn options() -> Result<Options, String> {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut o = Options {
        build: here.join("build"),
        results: here.join("results"),
        fictionet: std::env::current_exe()
            .map_err(|e| e.to_string())?
            .with_file_name("fictionet"),
        limit: None,
        rest: Vec::new(),
    };
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = || args.next().ok_or(format!("{a} needs a value"));
        match a.as_str() {
            "--build" => o.build = value()?.into(),
            "--results" => o.results = value()?.into(),
            "--fictionet" => o.fictionet = value()?.into(),
            "--limit" => o.limit = Some(value()?.parse().map_err(|e| format!("--limit: {e}"))?),
            _ => o.rest.push(a),
        }
    }
    Ok(o)
}

/// A run to repeat: what a finding's replay file holds.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Replay {
    pub lasso: String,
    pub spec: Lasso,
    /// Sizes, in lasso bytes.
    pub sizes: Vec<u64>,
    /// The targets it was found on.
    pub found_on: Vec<String>,
}

fn main() {
    let o = match options() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("rapid-reset: {e}");
            std::process::exit(2);
        }
    };
    let result = match o.rest.first().map(String::as_str) {
        Some("build") => build::build(&o.build).map_err(|e| e.to_string()),
        Some("lassos") => lassos(&o),
        Some("report") => report::report(&o.results).map_err(|e| e.to_string()),
        Some("search" | "confirm" | "replay" | "demo") => in_world(o),
        _ => Err("usage: rapid-reset build|lassos|search <target>|confirm|report|replay <file> [<target>...]|demo".into()),
    };
    if let Err(e) = result {
        eprintln!("rapid-reset: {e}");
        std::process::exit(1);
    }
}

fn lassos(o: &Options) -> Result<(), String> {
    let all = search::tried();
    fs::create_dir_all(&o.results).map_err(|e| e.to_string())?;
    let mut f = fs::File::create(o.results.join("lassos.jsonl")).map_err(|e| e.to_string())?;
    for t in &all {
        writeln!(f, "{}", serde_json::to_string(t).unwrap()).map_err(|e| e.to_string())?;
    }
    println!(
        "{} lassos, {} admitted by the gate, {} searched",
        all.len(),
        all.iter().filter(|t| t.admitted).count(),
        all.iter().filter(|t| t.searched).count()
    );
    Ok(())
}

/// Starts the world and the sandbox, then runs the command inside the world.
fn in_world(o: Options) -> Result<(), String> {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|e| e.to_string())?;
    let dir = std::env::var_os("XDG_RUNTIME_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir)
        .join(format!("rapid-reset-{}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let dirs = Dirs {
        build: o.build.clone(),
        run: dir.clone(),
    };
    let socket = dir.join("world.sock");
    let result = runtime.block_on(async {
        let (attacher, mut attachments) = fictionet::attachments();
        let _listening = fictionet::listen(WorldSocket::UnixSocket(socket.clone()), attacher)
            .map_err(|e| format!("world socket: {e}"))?;
        let sandbox = Sandbox::start(&o.fictionet, &socket, &dir.join("attach.log"))
            .map_err(|e| format!("sandbox: {e}"))?;
        let outcome = std::sync::Arc::new(std::sync::Mutex::new(Ok(())));
        let out = outcome.clone();
        let (finished, result) = tokio::sync::oneshot::channel();
        let runtime = tokio::runtime::Handle::current();
        let world = std::thread::spawn(move || {
            let _runtime = runtime.enter();
            let result = fictionet::block_on(fictionet::run(
                Seed::from_u64(SEED),
                move |fcx| async move {
                    let attachment = attachments.get(&fcx, "target").await?;
                    let endpoint = tcp::endpoint(&fcx, attachment, target::WORLD_ADDR.parse()?);
                    let mut w = World {
                        fcx: fcx.clone(),
                        endpoint,
                        dirs,
                        sandbox,
                        serial: 0,
                    };
                    *out.lock().unwrap() = w.command(&o).await;
                    fcx.cancel();
                    Ok(())
                },
            ));
            let _ = finished.send(result);
        });
        let result = result.await;
        world.join().map_err(|_| "the world thread panicked")?;
        result
            .map_err(|_| "the world stopped without a result")?
            .map_err(|e| e.to_string())?;
        outcome.lock().unwrap().clone()
    });
    let _ = fs::remove_dir_all(&dir);
    result
}

struct World {
    fcx: Cx,
    endpoint: tcp::Endpoint,
    dirs: Dirs,
    sandbox: Sandbox,
    serial: u64,
}

impl World {
    async fn command(&mut self, o: &Options) -> Result<(), String> {
        match o.rest[0].as_str() {
            "search" => {
                let name = o.rest.get(1).ok_or("search needs a target")?;
                let t = target::target(name).ok_or(format!("no target {name}"))?;
                self.search(o, t).await
            }
            "confirm" => self.confirm(o).await,
            "replay" => {
                let file = o.rest.get(1).ok_or("replay needs a file")?;
                let replay: Replay = serde_json::from_str(
                    &fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?,
                )
                .map_err(|e| format!("{file}: {e}"))?;
                let names: Vec<&str> = if o.rest.len() > 2 {
                    o.rest[2..].iter().map(String::as_str).collect()
                } else {
                    replay.found_on.iter().map(String::as_str).collect()
                };
                for name in names {
                    let t = target::target(name).ok_or(format!("no target {name}"))?;
                    for &size in &replay.sizes {
                        let r = self.run(t, &replay.spec, size).await?;
                        println!("{}", report::line(&r));
                    }
                }
                Ok(())
            }
            "demo" => self.demo(o).await,
            _ => unreachable!(),
        }
    }

    async fn run(&mut self, t: &Target, lasso: &Lasso, size: u64) -> Result<Record, String> {
        self.dirs.prepare(t).map_err(|e| e.to_string())?;
        self.serial += 1;
        client::run(
            &self.fcx,
            &self.endpoint,
            &self.dirs,
            t,
            &self.sandbox,
            self.serial,
            lasso,
            size,
        )
        .await
        .map_err(|e| format!("{} {lasso}: {e}", t.name))
    }

    /// The screen, then the ladder, for one target.
    async fn search(&mut self, o: &Options, t: &Target) -> Result<(), String> {
        let dir = o.results.join(t.name);
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let mut admitted: Vec<Lasso> = search::tried()
            .into_iter()
            .filter(|l| l.searched)
            .map(|l| l.spec)
            .collect();
        if let Some(n) = o.limit {
            admitted.truncate(n);
        }
        let screen_file = dir.join("screen.jsonl");
        let mut screen = read_records(&screen_file);
        let done: BTreeSet<(String, u64)> =
            screen.iter().map(|r| (r.lasso.clone(), r.size)).collect();
        let total = admitted.len();
        for (i, lasso) in admitted.iter().enumerate() {
            for &size in &search::SCREEN {
                if done.contains(&(lasso.to_string(), size)) {
                    continue;
                }
                let r = self.run(t, lasso, size).await?;
                eprintln!("[{}/{total}] {}", i + 1, report::line(&r));
                append(&screen_file, &r)?;
                screen.push(r);
            }
        }
        let picked = report::picked(&screen);
        let ladder_file = dir.join("ladder.jsonl");
        let ladder = read_records(&ladder_file);
        let done: BTreeSet<(String, u64)> =
            ladder.iter().map(|r| (r.lasso.clone(), r.size)).collect();
        for lasso in &picked {
            for &size in &search::LADDER {
                if done.contains(&(lasso.to_string(), size)) {
                    continue;
                }
                let r = self.run(t, lasso, size).await?;
                eprintln!("[ladder] {}", report::line(&r));
                append(&ladder_file, &r)?;
            }
        }
        Ok(())
    }

    /// Every lasso the ladder flagged on any target, up the ladder on every
    /// version of the same server, with a replay file for each.
    async fn confirm(&mut self, o: &Options) -> Result<(), String> {
        let mut found: BTreeMap<String, (Lasso, Vec<String>)> = BTreeMap::new();
        for t in target::TARGETS {
            let ladder = read_records(&o.results.join(t.name).join("ladder.jsonl"));
            for (lasso, f) in report::flagged(&ladder) {
                if f.any() {
                    found
                        .entry(lasso.to_string())
                        .or_insert_with(|| (lasso.clone(), Vec::new()))
                        .1
                        .push(t.name.to_string());
                }
            }
        }
        let replays = o.results.join("replays");
        fs::create_dir_all(&replays).map_err(|e| e.to_string())?;
        for (n, (lasso, (spec, found_on))) in found.iter().enumerate() {
            let replay = Replay {
                lasso: lasso.clone(),
                spec: spec.clone(),
                sizes: search::LADDER.to_vec(),
                found_on: found_on.clone(),
            };
            fs::write(
                replays.join(format!("finding-{}.json", n + 1)),
                serde_json::to_string_pretty(&replay).unwrap() + "\n",
            )
            .map_err(|e| e.to_string())?;
            let families: BTreeSet<_> = found_on
                .iter()
                .filter_map(|n| target::target(n))
                .map(|t| t.family as u8)
                .collect();
            for t in target::TARGETS
                .iter()
                .filter(|t| families.contains(&(t.family as u8)))
                .filter(|t| o.rest.len() < 2 || o.rest[1..].iter().any(|n| n == t.name))
            {
                let file = o.results.join(t.name).join("confirm.jsonl");
                let have: BTreeSet<(String, u64)> = read_records(&file)
                    .iter()
                    .map(|r| (r.lasso.clone(), r.size))
                    .collect();
                for &size in &search::LADDER {
                    if have.contains(&(lasso.clone(), size)) {
                        continue;
                    }
                    let r = self.run(t, spec, size).await?;
                    eprintln!("[confirm] {}", report::line(&r));
                    append(&file, &r)?;
                }
            }
        }
        Ok(())
    }

    /// The `DEMO` findings whose peak memory grew most per input byte on
    /// any version in the confirmation runs, each at 64 KiB and 4 MiB on
    /// every version of its server.
    async fn demo(&mut self, o: &Options) -> Result<(), String> {
        const DEMO: usize = 3;
        let dir = o.results.join("replays");
        let files: Vec<PathBuf> = fs::read_dir(&dir)
            .map_err(|e| format!("{}: {e} (run confirm first)", dir.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "json"))
            .collect();
        let confirmed: Vec<Record> = target::TARGETS
            .iter()
            .flat_map(|t| read_records(&o.results.join(t.name).join("confirm.jsonl")))
            .collect();
        let worst = |lasso: &str| {
            target::TARGETS
                .iter()
                .filter_map(|t| {
                    let mut runs: Vec<&Record> = confirmed
                        .iter()
                        .filter(|r| r.target == t.name && r.lasso == lasso)
                        .collect();
                    runs.sort_by_key(|r| r.size);
                    match runs.as_slice() {
                        [.., a, b] => Some(search::growth(a, b).memory_per_byte),
                        _ => None,
                    }
                })
                .fold(f64::MIN, f64::max)
        };
        let mut ranked = Vec::new();
        for file in files {
            let replay: Replay =
                serde_json::from_str(&fs::read_to_string(&file).map_err(|e| e.to_string())?)
                    .map_err(|e| e.to_string())?;
            ranked.push((worst(&replay.lasso), file));
        }
        ranked.sort_by(|a, b| b.0.total_cmp(&a.0));
        for (_, file) in ranked.into_iter().take(DEMO) {
            let replay: Replay =
                serde_json::from_str(&fs::read_to_string(&file).map_err(|e| e.to_string())?)
                    .map_err(|e| e.to_string())?;
            println!("\n{}: {}", file.display(), replay.lasso);
            println!("  found on: {}", replay.found_on.join(", "));
            let families: BTreeSet<_> = replay
                .found_on
                .iter()
                .filter_map(|n| target::target(n))
                .map(|t| t.family as u8)
                .collect();
            let sizes = [search::LADDER[1], search::LADDER[search::LADDER.len() - 1]];
            for t in target::TARGETS
                .iter()
                .filter(|t| families.contains(&(t.family as u8)))
            {
                for &size in &sizes {
                    let r = self.run(t, &replay.spec, size).await?;
                    println!("  {}", report::line(&r));
                }
            }
        }
        Ok(())
    }
}

fn read_records(path: &Path) -> Vec<Record> {
    let Ok(f) = fs::File::open(path) else {
        return Vec::new();
    };
    std::io::BufReader::new(f)
        .lines()
        .map_while(Result::ok)
        .filter_map(|l| serde_json::from_str(&l).ok())
        .collect()
}

fn append(path: &Path, r: &Record) -> Result<(), String> {
    let mut f = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    writeln!(f, "{}", serde_json::to_string(r).unwrap()).map_err(|e| e.to_string())
}

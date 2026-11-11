//! Waits for room in the work slice before a `cargo kani` starts.
//!
//! Every Kani run goes into `fictionet-work.slice`. When the runs in the
//! slice together pass its `MemoryHigh`, the kernel reclaims from all of
//! them at once: on November 11, 2026, with four Kani runs and the other
//! work there, the slice sat at its `MemoryHigh` of 44 GiB, and each CBMC
//! process ran a sixth of a core, five sixths of that in the kernel's
//! reclaim, so it did its own work at about 3% of a core.
//!
//! So the slice's `MemoryHigh` is cut into granules of 1 GiB, shared by
//! every worktree of the user, and a run capped at `n` GiB takes `n` of
//! them before it starts. The runs started never hold more than the slice
//! has, whatever their caps. A run takes all its granules or none: waiting
//! runs queue on one lock, and only the run at the head of the queue takes
//! granules. It holds none while it waits, and a run that holds granules
//! waits for nothing, so waiting runs never deadlock. The queue also keeps
//! a stream of small runs from starving a large one.
//!
//! A run also holds its Cargo target directory alone. Kani rewrites each
//! harness's goto binary in place under `target/kani/`, so two runs in one
//! target directory overwrite each other's files mid-run and the second
//! fails in `goto-instrument` (exit 6). Runs in different worktrees, with
//! different target directories, still run side by side.

use std::fs::{File, OpenOptions, TryLockError};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use crate::Result;
use crate::work_slice::Gib;

/// The granule the slice's memory is cut into.
const GRANULE: u64 = 1 << 30;

/// How often the run at the head of the queue looks for free granules.
const POLL: Duration = Duration::from_secs(5);

/// The run's target directory and granules, all held until dropped.
pub struct Slot {
    _target: File,
    _granules: Vec<File>,
}

/// Waits for the target directory of a run from `root`, then for the
/// granules of a run capped at `memory`, and holds them all. The directory
/// comes first so that a run waiting on another run in the same directory
/// does not hold granules from runs elsewhere.
pub fn take(root: &Path, memory: Gib) -> Result<Slot> {
    let target = target_lock(&crate::target_dir(root))?;
    let dir = std::env::var_os("XDG_RUNTIME_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir)
        .join("fictionet-kani");
    let pool = Pool::open(dir, granules(slice_memory()?))?;
    let granules = pool.take(needed(memory), POLL)?;
    Ok(Slot {
        _target: target,
        _granules: granules,
    })
}

/// Locks `kani.lock` in the target directory `dir`.
fn target_lock(dir: &Path) -> Result<File> {
    std::fs::create_dir_all(dir)?;
    let file = lock_file(&dir.join("kani.lock"))?;
    if file.try_lock().is_err() {
        println!(
            "waiting for another Kani run in {} to finish",
            dir.display()
        );
        file.lock()?;
    }
    Ok(file)
}

/// The granules in a slice of `bytes`; at least one, so that a run can
/// start in a slice smaller than a granule.
fn granules(bytes: u64) -> u64 {
    (bytes / GRANULE).max(1)
}

/// The granules a run capped at `memory` takes.
fn needed(memory: Gib) -> u64 {
    memory.bytes().div_ceil(GRANULE)
}

/// `size` granules, each a lock file `granule-<n>` in `dir`, and the
/// queue's lock file `queue` beside them.
struct Pool {
    dir: PathBuf,
    size: u64,
}

impl Pool {
    fn open(dir: PathBuf, size: u64) -> Result<Pool> {
        std::fs::create_dir_all(&dir)?;
        Ok(Pool { dir, size })
    }

    /// Waits at the head of the queue until `need` granules are free, then
    /// takes them. A run that needs more than the pool has takes it all.
    fn take(&self, need: u64, poll: Duration) -> Result<Vec<File>> {
        let need = need.min(self.size);
        let queue = lock_file(&self.dir.join("queue"))?;
        if queue.try_lock().is_err() {
            println!("waiting behind other Kani runs in fictionet-work.slice");
            queue.lock()?;
        }
        let mut said = false;
        loop {
            if let Some(granules) = self.try_take(need)? {
                return Ok(granules);
            }
            if !said {
                println!(
                    "waiting for {need} of {} GiB in fictionet-work.slice",
                    self.size
                );
                said = true;
            }
            std::thread::sleep(poll);
        }
    }

    /// `need` free granules, or none if fewer are free.
    fn try_take(&self, need: u64) -> Result<Option<Vec<File>>> {
        let mut held = Vec::new();
        for n in 0..self.size {
            if held.len() as u64 == need {
                break;
            }
            let file = lock_file(&self.dir.join(format!("granule-{n}")))?;
            match file.try_lock() {
                Ok(()) => held.push(file),
                Err(TryLockError::WouldBlock) => {}
                Err(TryLockError::Error(error)) => return Err(error.into()),
            }
        }
        Ok((held.len() as u64 == need).then_some(held))
    }
}

fn lock_file(path: &Path) -> Result<File> {
    Ok(OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path)?)
}

/// The slice's `MemoryHigh`, else its `MemoryMax`, else the machine's.
fn slice_memory() -> Result<u64> {
    for property in ["MemoryHigh", "MemoryMax"] {
        let out = Command::new("systemctl")
            .args([
                "--user",
                "show",
                "fictionet-work.slice",
                "-p",
                property,
                "--value",
            ])
            .output()?;
        if let Ok(value) = String::from_utf8_lossy(&out.stdout).trim().parse::<u64>() {
            return Ok(value);
        }
    }
    let meminfo = std::fs::read_to_string("/proc/meminfo")?;
    let kib = meminfo
        .lines()
        .find_map(|line| line.strip_prefix("MemTotal:"))
        .and_then(|rest| {
            rest.trim()
                .trim_end_matches("kB")
                .trim()
                .parse::<u64>()
                .ok()
        })
        .ok_or("no MemTotal in /proc/meminfo")?;
    Ok(kib * 1024)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fresh lock directory, removed when dropped.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> TempDir {
            let dir = std::env::temp_dir()
                .join(format!("fictionet-kani-slot-{}-{name}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            TempDir(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// Holds granule `n` of `pool` from outside it, as another run would.
    fn hold(pool: &Pool, n: u64) -> File {
        let file = lock_file(&pool.dir.join(format!("granule-{n}"))).unwrap();
        file.try_lock().unwrap();
        file
    }

    fn is_free(pool: &Pool, n: u64) -> bool {
        let file = lock_file(&pool.dir.join(format!("granule-{n}"))).unwrap();
        file.try_lock().is_ok()
    }

    #[test]
    fn a_slice_holds_whole_granules_and_a_run_takes_its_cap() {
        assert_eq!(granules(44 * GRANULE), 44);
        assert_eq!(granules(44 * GRANULE + GRANULE / 2), 44);
        assert_eq!(granules(GRANULE / 2), 1);
        for cap in [6, 10, 12, 14] {
            assert_eq!(needed(Gib(cap)) * GRANULE, Gib(cap).bytes());
        }
    }

    /// The callers' caps in the order that over-admitted with slots of
    /// `MemoryHigh / memory`: three 14 GiB runs and four 6 GiB runs came to
    /// 66 GiB in a 44 GiB slice.
    #[test]
    fn mixed_caps_never_take_more_than_the_slice() {
        let dir = TempDir::new("mixed");
        let pool = Pool::open(dir.0.clone(), granules(44 * GRANULE)).unwrap();
        let mut running = Vec::new();
        let mut admitted = 0;
        for cap in [14, 14, 14, 6, 6, 6, 6, 12, 10] {
            let need = needed(Gib(cap));
            if let Some(granules) = pool.try_take(need).unwrap() {
                assert_eq!(granules.len() as u64, need);
                admitted += need;
                running.push(granules);
            }
            assert!(admitted <= pool.size, "{admitted} GiB in a 44 GiB slice");
        }
        assert_eq!(running.len(), 3, "only the three 14 GiB runs fit");
    }

    #[test]
    fn a_run_takes_all_its_granules_or_none() {
        let dir = TempDir::new("all-or-none");
        let pool = Pool::open(dir.0.clone(), 4).unwrap();
        let held: Vec<File> = (0..3).map(|n| hold(&pool, n)).collect();
        assert!(pool.try_take(2).unwrap().is_none());
        assert!(is_free(&pool, 3), "a refused run keeps no granule");
        drop(held);
        let taken = pool.try_take(2).unwrap().unwrap();
        assert_eq!(taken.len(), 2);
        assert_eq!((0..4).filter(|&n| is_free(&pool, n)).count(), 2);
    }

    #[test]
    fn a_run_larger_than_the_slice_takes_all_of_it() {
        let dir = TempDir::new("larger");
        let pool = Pool::open(dir.0.clone(), 4).unwrap();
        let taken = pool.take(10, Duration::from_millis(1)).unwrap();
        assert_eq!(taken.len(), 4);
    }

    /// Two runs that each need three of four granules, both waiting while
    /// another run holds them all: each starts in turn once they are freed.
    #[test]
    fn waiting_runs_start_in_turn_without_deadlock() {
        let dir = TempDir::new("waiting");
        let pool = Pool::open(dir.0.clone(), 4).unwrap();
        let held: Vec<File> = (0..4).map(|n| hold(&pool, n)).collect();
        let (done, finished) = std::sync::mpsc::channel();
        let runs: Vec<_> = (0..2)
            .map(|_| {
                let pool = Pool::open(dir.0.clone(), 4).unwrap();
                let done = done.clone();
                std::thread::spawn(move || {
                    let granules = pool.take(3, Duration::from_millis(5)).unwrap();
                    assert_eq!(granules.len(), 3);
                    std::thread::sleep(Duration::from_millis(50));
                    done.send(()).unwrap();
                })
            })
            .collect();
        std::thread::sleep(Duration::from_millis(100));
        assert!(
            finished.try_recv().is_err(),
            "no run starts while all are held"
        );
        drop(held);
        for run in runs {
            run.join().unwrap();
        }
        assert_eq!(finished.try_iter().count(), 2);
    }

    /// A large run waiting for granules keeps a small run that arrives later
    /// from taking the ones already free, so it is not starved.
    #[test]
    fn a_small_run_waits_behind_a_large_one() {
        let dir = TempDir::new("queue");
        let pool = Pool::open(dir.0.clone(), 4).unwrap();
        let held: Vec<File> = (0..2).map(|n| hold(&pool, n)).collect();
        let (started, order) = std::sync::mpsc::channel();
        let run = |need: u64| {
            let pool = Pool::open(dir.0.clone(), 4).unwrap();
            let started = started.clone();
            std::thread::spawn(move || {
                let granules = pool.take(need, Duration::from_millis(5)).unwrap();
                started.send(need).unwrap();
                std::thread::sleep(Duration::from_millis(50));
                drop(granules);
            })
        };
        let large = run(4);
        // The large run is at the head of the queue once it holds the lock.
        let queue = lock_file(&dir.0.join("queue")).unwrap();
        while queue.try_lock().is_ok() {
            queue.unlock().unwrap();
            std::thread::sleep(Duration::from_millis(1));
        }
        let small = run(1);
        std::thread::sleep(Duration::from_millis(100));
        assert!(
            order.try_recv().is_err(),
            "the small run took a free granule"
        );
        drop(held);
        large.join().unwrap();
        small.join().unwrap();
        assert_eq!(order.try_iter().collect::<Vec<_>>(), [4, 1]);
    }
}

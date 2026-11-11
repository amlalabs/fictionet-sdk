//! The servers under test, how each is started in the sandbox, and how its
//! cost is read from its own cgroup scope.
//!
//! The sandbox is a network namespace made with `unshare -rn`, in which
//! `fictionet attach tun` connects to the world. Each run starts a fresh
//! server inside that namespace (`nsenter`), in a transient systemd scope
//! of its own with a memory cap, so its CPU and memory are read from that
//! scope's cgroup and nothing else is counted.

use serde::Serialize;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::Duration;

/// Where the sandbox's server listens.
pub const SANDBOX_ADDR: &str = "10.0.0.2";
/// The world's address on the sandbox's link.
pub const WORLD_ADDR: &str = "10.0.0.1";
pub const PORT: u16 = 8080;
/// The memory cap of a server's scope.
pub const SERVER_MEMORY_MAX: &str = "2G";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Family {
    Go,
    Nginx,
}

/// One server version.
#[derive(Clone, Debug, Serialize)]
pub struct Target {
    pub name: &'static str,
    pub family: Family,
    pub version: &'static str,
    /// What the published advisories say about this version.
    pub advisories: &'static str,
}

pub const TARGETS: &[Target] = &[
    Target {
        name: "go-xnet-v0.16.0",
        family: Family::Go,
        version: "golang.org/x/net v0.16.0 (http2.Server), go1.27.1",
        advisories: "before the Rapid Reset fix (CVE-2023-44487 / CVE-2023-39325, GO-2023-2102, fixed in v0.17.0) and before the CONTINUATION fix (CVE-2023-45288, GO-2024-2687, fixed in v0.23.0)",
    },
    Target {
        name: "go-xnet-v0.22.0",
        family: Family::Go,
        version: "golang.org/x/net v0.22.0 (http2.Server), go1.27.1",
        advisories: "has the Rapid Reset fix (v0.17.0); before the CONTINUATION fix (CVE-2023-45288, GO-2024-2687, fixed in v0.23.0)",
    },
    Target {
        name: "go-xnet-v0.23.0",
        family: Family::Go,
        version: "golang.org/x/net v0.23.0 (http2.Server), go1.27.1",
        advisories: "has the Rapid Reset fix and the CONTINUATION fix",
    },
    Target {
        name: "go-xnet-v0.62.0",
        family: Family::Go,
        version: "golang.org/x/net v0.62.0 (http2.Server), go1.27.1",
        advisories: "current release; has both fixes",
    },
    Target {
        name: "nginx-1.25.2",
        family: Family::Nginx,
        version: "nginx 1.25.2",
        advisories: "before nginx's Rapid Reset change in 1.25.3 (CVE-2023-44487)",
    },
    Target {
        name: "nginx-1.31.8",
        family: Family::Nginx,
        version: "nginx 1.31.8 (mainline)",
        advisories: "current mainline; has the 1.25.3 change",
    },
];

pub fn target(name: &str) -> Option<&'static Target> {
    TARGETS.iter().find(|t| t.name == name)
}

/// Where target builds and run files live.
#[derive(Clone, Debug)]
pub struct Dirs {
    /// Built servers and their source tarballs.
    pub build: PathBuf,
    /// The world socket, configs and logs of one search.
    pub run: PathBuf,
}

impl Dirs {
    pub fn server_command(&self, t: &Target) -> Vec<String> {
        match t.family {
            Family::Go => vec![
                self.build.join("bin").join(t.name).display().to_string(),
                "-listen".into(),
                format!("{SANDBOX_ADDR}:{PORT}"),
            ],
            Family::Nginx => vec![
                self.build
                    .join(t.name)
                    .join("sbin/nginx")
                    .display()
                    .to_string(),
                "-p".into(),
                self.run.join(t.name).display().to_string(),
                "-c".into(),
                self.run
                    .join(t.name)
                    .join("nginx.conf")
                    .display()
                    .to_string(),
            ],
        }
    }

    /// Writes the nginx prefix directory: its config, a page to serve,
    /// and the log directory.
    pub fn prepare(&self, t: &Target) -> io::Result<()> {
        if t.family != Family::Nginx {
            return Ok(());
        }
        let prefix = self.run.join(t.name);
        fs::create_dir_all(prefix.join("logs"))?;
        fs::create_dir_all(prefix.join("html"))?;
        fs::write(prefix.join("html/index.html"), "ok\n")?;
        let conf = include_str!("../targets/nginx/nginx.conf")
            .replace("@LISTEN@", &format!("{SANDBOX_ADDR}:{PORT}"))
            .replace("@PREFIX@", &prefix.display().to_string());
        fs::write(prefix.join("nginx.conf"), conf)
    }
}

/// `systemd-run` for a transient scope in the work slice.
fn scoped(unit: &str, memory_max: &str) -> Command {
    let mut c = Command::new("systemd-run");
    c.args([
        "--user",
        "--scope",
        "-q",
        "--slice=fictionet-work.slice",
        "-p",
    ])
    .arg(format!("MemoryMax={memory_max}"))
    .args(["-p", "MemorySwapMax=0", "--unit"])
    .arg(unit);
    c
}

/// The sandbox: a user and network namespace with `fictionet attach tun`
/// in it, attached to the world as `target`.
pub struct Sandbox {
    child: Child,
}

impl Sandbox {
    pub fn start(fictionet: &Path, socket: &Path, log: &Path) -> io::Result<Self> {
        let unit = format!("rr-sandbox-{}", std::process::id());
        let log = fs::File::create(log)?;
        let child = scoped(&unit, "512M")
            .args(["unshare", "-rn"])
            .arg(fictionet)
            .args(["attach", "tun", "--world"])
            .arg(format!("unix:{}", socket.display()))
            .args(["--name", "target", "--ip-addr"])
            .arg(format!("{SANDBOX_ADDR}/24"))
            .args([
                "--gateway",
                WORLD_ADDR,
                "--no-resolv-conf",
                "--world-wait",
                "10",
            ])
            .stdin(Stdio::null())
            .stdout(log.try_clone()?)
            .stderr(log)
            .spawn()?;
        Ok(Self { child })
    }

    pub fn pid(&self) -> u32 {
        self.child.id()
    }
}

impl Drop for Sandbox {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// One server process in its own scope.
pub struct Server {
    child: Child,
    cgroup: PathBuf,
}

impl Server {
    pub fn start(dirs: &Dirs, t: &Target, sandbox: &Sandbox, run: u64) -> io::Result<Self> {
        let unit = format!("rr-{}-{}-{run}", t.name, std::process::id());
        let log = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(dirs.run.join(format!("{}.log", t.name)))?;
        let command = dirs.server_command(t);
        let child = scoped(&unit, SERVER_MEMORY_MAX)
            .args(["nsenter", "-t"])
            .arg(sandbox.pid().to_string())
            .args(["-U", "-n", "--preserve-credentials"])
            .args(&command)
            .stdin(Stdio::null())
            .stdout(log.try_clone()?)
            .stderr(log)
            .spawn()?;
        // systemd-run and nsenter both exec, so the child is the server; its
        // cgroup appears once the scope is made.
        let pid = child.id();
        let mut server = Self {
            child,
            cgroup: PathBuf::new(),
        };
        for _ in 0..500 {
            if let Ok(text) = fs::read_to_string(format!("/proc/{pid}/cgroup"))
                && let Some(path) = text.lines().find_map(|l| l.strip_prefix("0::"))
                && path.ends_with(&format!("{unit}.scope"))
            {
                server.cgroup = Path::new("/sys/fs/cgroup").join(path.trim_start_matches('/'));
                return Ok(server);
            }
            if let Some(status) = server.child.try_wait()? {
                return Err(io::Error::other(format!("{} exited: {status}", t.name)));
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        Err(io::Error::other(format!(
            "{} never entered its scope",
            t.name
        )))
    }

    pub fn alive(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(None))
    }

    /// CPU microseconds the scope has used.
    pub fn cpu_us(&self) -> u64 {
        fs::read_to_string(self.cgroup.join("cpu.stat"))
            .ok()
            .and_then(|s| {
                s.lines()
                    .find_map(|l| l.strip_prefix("usage_usec ")?.trim().parse().ok())
            })
            .unwrap_or(0)
    }

    /// Bytes the scope holds now: the server's memory, including kernel
    /// socket buffers charged to it.
    pub fn memory(&self) -> u64 {
        read_u64(&self.cgroup.join("memory.current"))
    }

    /// The most the scope has held since the last [`reset_peak`](Self::reset_peak).
    pub fn peak(&self) -> u64 {
        read_u64(&self.cgroup.join("memory.peak"))
    }

    /// Starts the peak over from what the scope holds now.
    pub fn reset_peak(&self) {
        if let Ok(mut f) = fs::OpenOptions::new()
            .write(true)
            .open(self.cgroup.join("memory.peak"))
        {
            let _ = f.write_all(b"reset\n");
        }
    }

    /// Whether the scope reached its memory cap and the kernel killed in it.
    pub fn oom_killed(&self) -> bool {
        fs::read_to_string(self.cgroup.join("memory.events"))
            .ok()
            .and_then(|s| {
                s.lines()
                    .find_map(|l| l.strip_prefix("oom_kill ")?.trim().parse::<u64>().ok())
            })
            .is_some_and(|n| n > 0)
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn read_u64(path: &Path) -> u64 {
    fs::read_to_string(path)
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0)
}

/// The one-minute load average, recorded with each run.
pub fn load() -> f64 {
    fs::read_to_string("/proc/loadavg")
        .ok()
        .and_then(|s| s.split_whitespace().next()?.parse().ok())
        .unwrap_or(0.0)
}

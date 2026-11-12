//! The private EC2 qualification. Every command's output stays with the run.

use super::*;
use evidence::Evidence;
use fictionet_host::xdp::{OpenError, Refusal, Stage};
use honeypot_probe::Report;
use honeypot_world::{
    attribution::{Standing, standings},
    dashboard::Sensor,
    record::{Lifecycle, Record},
};
use std::{
    fs,
    io::Write,
    process::{Child, Output},
    time::Instant,
};

struct Master {
    child: Child,
    directory: PathBuf,
}
impl Drop for Master {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.directory);
    }
}

struct Run {
    directory: PathBuf,
    command: usize,
    failures: usize,
    results: fs::File,
}
impl Run {
    fn new(directory: &Path) -> Result<Self> {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(directory)?;
        let directory = fs::canonicalize(directory)?;
        if fs::read_dir(&directory)?.next().transpose()?.is_some() {
            return Err("use an empty artifact directory to exclude stale evidence".into());
        }
        fs::set_permissions(&directory, fs::Permissions::from_mode(0o700))?;
        let results = fs::File::create_new(directory.join("results.txt"))?;
        println!("Check artifacts: {}", directory.display());
        Ok(Self {
            directory,
            command: 0,
            failures: 0,
            results,
        })
    }

    fn result(&mut self, name: &str, action: impl FnOnce(&mut Self) -> Result<String>) {
        let outcome = match action(self) {
            Ok(facts) => format!("PASS {name}: {facts}"),
            Err(error) => {
                self.failures += 1;
                format!("FAIL {name}: {error}")
            }
        };
        println!("{outcome}");
        if let Err(error) =
            writeln!(self.results, "{outcome}").and_then(|()| self.results.sync_data())
        {
            self.failures += 1;
            eprintln!("saving result failed: {error}");
        }
    }

    fn output(&mut self, ssh: &Ssh, words: &[&str]) -> Result<Output> {
        self.output_words(
            ssh,
            &words.iter().map(|w| w.to_string()).collect::<Vec<_>>(),
        )
    }
    fn output_words(&mut self, ssh: &Ssh, words: &[String]) -> Result<Output> {
        self.command += 1;
        let prefix = self.directory.join(format!("command-{:04}", self.command));
        let remote = shell(words)?;
        fs::write(
            prefix.with_extension("txt"),
            format!("{}: {remote}\n", ssh.host),
        )?;
        let output = ssh.command(&remote).output()?;
        fs::write(prefix.with_extension("stdout"), &output.stdout)?;
        fs::write(prefix.with_extension("stderr"), &output.stderr)?;
        fs::write(prefix.with_extension("status"), output.status.to_string())?;
        Ok(output)
    }
    fn command(&mut self, ssh: &Ssh, words: &[&str]) -> Result<Vec<u8>> {
        let output = self.output(ssh, words)?;
        if !output.status.success() {
            return Err(format!(
                "{} exited {}: {}",
                words.join(" "),
                output.status,
                String::from_utf8_lossy(&output.stderr)
            )
            .into());
        }
        Ok(output.stdout)
    }
    fn json<T: serde::de::DeserializeOwned>(&mut self, ssh: &Ssh, words: &[&str]) -> Result<T> {
        Ok(serde_json::from_slice(&self.command(ssh, words)?)?)
    }

    fn service(&mut self, ssh: &Ssh, action: &str) -> Result {
        self.command(ssh, &["sudo", "systemctl", action, "honeypot"])?;
        Ok(())
    }

    fn snapshot(&mut self, ssh: &Ssh, interface: &str) -> Result<Management> {
        Ok(Management {
            addresses: self.json(ssh, &["ip", "-j", "address", "show", "dev", interface])?,
            ipv4: self.json(
                ssh,
                &[
                    "ip", "-j", "-4", "route", "show", "table", "all", "dev", interface,
                ],
            )?,
            ipv6: self.json(
                ssh,
                &[
                    "ip", "-j", "-6", "route", "show", "table", "all", "dev", interface,
                ],
            )?,
        })
    }
    fn management(&mut self, ssh: &Ssh, interface: &str, baseline: &Management) -> Result<String> {
        self.command(ssh, &["true"])?;
        if &self.snapshot(ssh, interface)? != baseline {
            return Err("management addresses or routes changed".into());
        }
        Ok(format!(
            "{interface} addresses and routes unchanged; original SSH master still answers"
        ))
    }
    fn xdp(&mut self, ssh: &Ssh, interface: &str, attached: bool) -> Result<String> {
        self.command(ssh, &["ip", "-d", "link", "show", "dev", interface])?;
        self.command(ssh, &["sudo", "bpftool", "net", "show", "dev", interface])?;
        let links: Vec<XdpLink> =
            self.json(ssh, &["ip", "-j", "-d", "link", "show", "dev", interface])?;
        let nets: Vec<BpfNet> = self.json(
            ssh,
            &["sudo", "bpftool", "-j", "net", "show", "dev", interface],
        )?;
        let [link] = links.as_slice() else {
            return Err("ip did not describe exactly one link".into());
        };
        let programs: Vec<_> = nets.iter().flat_map(|n| &n.xdp).collect();
        if attached {
            if link.ifname != interface
                || !link.xdp.as_ref().is_some_and(|x| x.mode == 1)
                || programs.len() != 1
                || programs[0].mode != Some(XdpMode::Driver)
                || programs[0].id.is_none_or(|id| id == 0)
            {
                return Err("ip and bpftool did not both report native driver XDP".into());
            }
        } else if link.xdp.is_some() || !programs.is_empty() {
            return Err("XDP remained attached after process death".into());
        }
        Ok(if attached {
            "ip and bpftool report native driver XDP"
        } else {
            "ip and bpftool report no XDP attachment"
        }
        .into())
    }

    fn refusal(
        &mut self,
        ssh: &Ssh,
        service: &Service,
        interface: &str,
        expected: Expected,
    ) -> Result<String> {
        let scratch = String::from_utf8(
            self.command(ssh, &["sudo", "mktemp", "-d", "/run/honeypot-check.XXXXXX"])?,
        )?
        .trim()
        .to_owned();
        let mut command = vec!["sudo".into(), "timeout".into(), "15".into()];
        command.extend(service.command());
        for (flag, value) in [
            ("--interface", interface),
            ("--state-dir", scratch.as_str()),
        ] {
            let index = command
                .iter()
                .position(|s| s == flag)
                .ok_or("service command omitted option")?;
            command[index + 1] = value.into();
        }
        let output = self.output_words(ssh, &command);
        let cleanup = self.command(ssh, &["sudo", "rm", "-rf", "--", &scratch]);
        let output = output?;
        cleanup?;
        if output.status.success() {
            return Err("startup unexpectedly succeeded".into());
        }
        let error: OpenError = serde_json::from_slice(&output.stderr)?;
        expected.matches(&error)?;
        Ok(format!("nonzero exit with typed {error:?}"))
    }

    fn properties(&mut self, ssh: &Ssh) -> Result<Properties> {
        let text = String::from_utf8(self.command(
            ssh,
            &[
                "systemctl",
                "show",
                "honeypot",
                "--property=MainPID,NRestarts,Result,ActiveState",
            ],
        )?)?;
        Properties::parse(&text)
    }

    fn wait_restart(&mut self, ssh: &Ssh, previous: &Properties, watchdog: bool) -> Result<String> {
        let deadline = Instant::now()
            + Duration::from_secs(u64::from(
                provision::WATCHDOG_SECS + provision::RESTART_SECS + 15,
            ));
        let mut saw_watchdog = false;
        loop {
            let next = self.properties(ssh)?;
            saw_watchdog |= next.result == "watchdog";
            if next.active == "active" && next.pid != 0 && next.pid != previous.pid {
                if next.restarts != previous.restarts + 1 || watchdog && !saw_watchdog {
                    return Err("restart did not have the expected count or watchdog result".into());
                }
                return Ok(format!(
                    "PID {} -> {}, NRestarts {} -> {}, watchdog observed: {saw_watchdog}",
                    previous.pid, next.pid, previous.restarts, next.restarts
                ));
            }
            if Instant::now() >= deadline {
                return Err(
                    "systemd did not restart within the watchdog and restart bounds".into(),
                );
            }
            std::thread::sleep(Duration::from_millis(500));
        }
    }

    fn collect(&mut self, ssh: &Ssh, destination: &Path) -> Result {
        fs::create_dir_all(destination)?;
        let names = self.command(
            ssh,
            &[
                "sudo",
                "find",
                provision::STATE_DIR,
                "-maxdepth",
                "1",
                "-type",
                "f",
                "-printf",
                "%f\\0",
            ],
        )?;
        for name in names.split(|b| *b == 0).filter(|n| !n.is_empty()) {
            let name = std::str::from_utf8(name)?;
            if !evidence_file(name) {
                continue;
            }
            let bytes = self.command(
                ssh,
                &[
                    "sudo",
                    "cat",
                    "--",
                    &format!("{}/{name}", provision::STATE_DIR),
                ],
            )?;
            fs::write(destination.join(name), bytes)?;
        }
        Ok(())
    }
}

fn evidence_file(name: &str) -> bool {
    !name.contains('/')
        && ((name.starts_with("events-") && name.ends_with(".jsonl"))
            || ((name.starts_with("ethernet-") || name.starts_with("ip-"))
                && name.ends_with(".pcapng")))
}

#[derive(Debug, Deserialize, PartialEq)]
struct Management {
    addresses: Vec<AddressLink>,
    ipv4: Vec<Route>,
    ipv6: Vec<Route>,
}
#[derive(Debug, Deserialize, PartialEq)]
struct AddressLink {
    ifindex: u32,
    ifname: String,
    address: String,
    addr_info: Vec<Address>,
}
// Lease countdowns change with time; address identity and scope must not.
#[derive(Debug, Deserialize, PartialEq)]
struct Address {
    family: String,
    local: std::net::IpAddr,
    prefixlen: u8,
    scope: String,
    label: Option<String>,
}
#[derive(Debug, Deserialize, PartialEq)]
struct Route {
    dst: Option<String>,
    gateway: Option<std::net::IpAddr>,
    dev: Option<String>,
    prefsrc: Option<std::net::IpAddr>,
    protocol: Option<String>,
    scope: Option<String>,
    metric: Option<u64>,
    table: Option<Table>,
}
#[derive(Debug, Deserialize, PartialEq)]
#[serde(untagged)]
enum Table {
    Name(String),
    Number(u32),
}
#[derive(Deserialize)]
struct XdpLink {
    ifname: String,
    xdp: Option<Xdp>,
}
#[derive(Deserialize)]
struct Xdp {
    mode: u32,
}
#[derive(Deserialize)]
struct BpfNet {
    xdp: Vec<BpfProgram>,
}
#[derive(Deserialize)]
struct BpfProgram {
    mode: Option<XdpMode>,
    id: Option<u32>,
}
#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum XdpMode {
    Driver,
    Generic,
    Offload,
}

struct Properties {
    pid: u32,
    restarts: u64,
    result: String,
    active: String,
}
impl Properties {
    fn parse(text: &str) -> Result<Self> {
        let fields: std::collections::BTreeMap<_, _> =
            text.lines().filter_map(|l| l.split_once('=')).collect();
        let get = |key| {
            fields
                .get(key)
                .copied()
                .ok_or_else(|| format!("systemd omitted {key}"))
        };
        Ok(Self {
            pid: get("MainPID")?.parse()?,
            restarts: get("NRestarts")?.parse()?,
            result: get("Result")?.into(),
            active: get("ActiveState")?.into(),
        })
    }
}

enum Expected {
    Address,
    Management,
    Missing,
    Occupied,
}
impl Expected {
    fn matches(&self, error: &OpenError) -> Result {
        let matches = match (self, error) {
            (Self::Address, OpenError::Refused(r)) => {
                r.iter().any(|r| matches!(r, Refusal::Address(_)))
            }
            (Self::Management, OpenError::Refused(r)) => {
                r.iter().any(|r| matches!(r, Refusal::DefaultRoute(_)))
                    && r.iter().any(|r| matches!(r, Refusal::Connection(..)))
            }
            (
                Self::Missing,
                OpenError::Io {
                    stage: Stage::ReadInterface,
                    ..
                },
            )
            | (Self::Occupied, OpenError::Occupied) => true,
            _ => false,
        };
        if matches {
            Ok(())
        } else {
            Err(format!("unexpected startup variant: {error:?}").into())
        }
    }
}

fn probe_command(
    binary: &str,
    address: Ipv4Addr,
    raw: &DataInterface,
    link: &LinkName,
    mode: &str,
    peer: Option<[u8; 6]>,
) -> Vec<String> {
    let mut words = vec![
        "sudo".into(),
        binary.into(),
        "--address".into(),
        address.to_string(),
        "--raw-address".into(),
        raw.private_ip.to_string(),
        "--interface".into(),
        link.to_string(),
        "--mode".into(),
        mode.into(),
    ];
    if let Some(peer) = peer {
        words.extend([
            "--peer-mac".into(),
            peer.iter()
                .map(|b| format!("{b:02x}"))
                .collect::<Vec<_>>()
                .join(":"),
        ]);
    }
    words
}

pub(super) fn run(files: &Files, directory: &Path) -> Result {
    let mut run = Run::new(directory)?;
    let aws = &Aws::signed_in()?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("missing repository")?;
    let state = files.load()?;
    let instance = described(aws, &state)?.ok_or("honeypot is missing")?;
    let probe_id = state
        .probe
        .as_ref()
        .and_then(|p| p.instance.as_ref())
        .ok_or("launch a prober first")?;
    let probe_instance = described_instance(aws, &state, probe_id)?.ok_or("prober is missing")?;
    if instance.state.name != "running" || probe_instance.state.name != "running" {
        return Err("both instances must be running".into());
    }
    let data = state
        .data_interface
        .as_ref()
        .ok_or("missing data interface")?;
    require_interface(aws, &state, &data.id)?;
    let raw = state
        .probe
        .as_ref()
        .and_then(|p| p.interface.as_ref())
        .ok_or("missing prober raw interface")?;
    require_interface(aws, &state, &raw.id)?;
    let head = commit(root)?;
    if head.ends_with("-dirty") {
        return Err("commit the worktree changes before qualification".into());
    }
    if state.deployed_commit.as_ref() != Some(&head) {
        return Err("deploy current HEAD before running check".into());
    }
    let mut ssh = state.ssh(files)?;
    let master_dir = std::env::temp_dir().join(format!(
        "honeypot-ssh-{}-{}",
        std::process::id(),
        SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos()
    ));
    fs::create_dir(&master_dir)?;
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(&master_dir, fs::Permissions::from_mode(0o700))?;
    let control = master_dir.join("socket");
    let master = Master {
        directory: master_dir,
        child: Command::new("ssh")
            .args(ssh.options())
            .args(["-M", "-N", "-S"])
            .arg(&control)
            .arg(ssh.destination())
            .stdout(fs::File::create(run.directory.join("master.stdout"))?)
            .stderr(fs::File::create(run.directory.join("master.stderr"))?)
            .spawn()?,
    };
    let deadline = Instant::now() + Duration::from_secs(20);
    while !control.exists() {
        if Instant::now() >= deadline {
            return Err("SSH master did not start".into());
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    ssh.control = Some(control);
    let mut probe_ssh = prober::ssh(&state, files)?;
    probe_ssh.jump = Some(Box::new(ssh.clone()));
    let deployed = run.command(&ssh, &["cat", provision::COMMIT_FILE])?;
    if std::str::from_utf8(&deployed)?.trim() != head {
        return Err("deployed commit file differs from HEAD; deploy first".into());
    }
    let service = state.service(aws, &ssh)?;
    let data_name = service.interface.to_string();
    let primary = instance
        .network_interfaces
        .iter()
        .find(|i| i.attachment.as_ref().is_some_and(|a| a.device_index == 0))
        .ok_or("missing management interface")?;
    let management = data_link(&ssh, &primary.mac_address)?
        .ok_or("missing management link")?
        .to_string();
    let baseline = run.snapshot(&ssh, &management)?;
    let raw = state
        .probe
        .as_ref()
        .and_then(|p| p.interface.as_ref())
        .ok_or("missing prober raw interface")?;
    let raw_link = data_link(&probe_ssh, &raw.mac)?.ok_or("raw interface absent on prober")?;
    run.result("bpftool", |r| {
        if !r
            .output(&ssh, &["sudo", "bpftool", "version"])?
            .status
            .success()
        {
            r.command(&ssh, &["sudo", "dnf", "install", "-y", "bpftool"])?;
        }
        Ok("bpftool available".into())
    });
    run.result("address refusal", |r| {
        r.service(&ssh, "stop")?;
        let address = format!("{}/32", service.address);
        r.command(
            &ssh,
            &["sudo", "ip", "address", "add", &address, "dev", &data_name],
        )?;
        let result = r.refusal(&ssh, &service, &data_name, Expected::Address);
        let cleanup = r.command(
            &ssh,
            &["sudo", "ip", "address", "del", &address, "dev", &data_name],
        );
        cleanup?;
        result
    });
    run.result("management refusal", |r| {
        r.service(&ssh, "stop")?;
        r.refusal(&ssh, &service, &management, Expected::Management)
    });
    run.result("missing interface refusal", |r| {
        r.service(&ssh, "stop")?;
        r.refusal(&ssh, &service, "hp-absent", Expected::Missing)
    });
    run.result("interface settings", |r| {
        r.service(&ssh, "stop")?;
        r.command(
            &ssh,
            &[
                "sudo", "ip", "link", "set", "dev", &data_name, "mtu", "9001",
            ],
        )?;
        r.command(
            &ssh,
            &["sudo", "ethtool", "-L", &data_name, "combined", "2"],
        )?;
        r.service(&ssh, "start")?;
        Ok(
            "started from MTU 9001 and two channels; readback is checked in backend evidence"
                .into(),
        )
    });
    run.result("service running", |r| {
        r.service(&ssh, "start")?;
        Ok("systemd reports ready".into())
    });
    run.result("occupied refusal", |r| {
        r.refusal(&ssh, &service, &data_name, Expected::Occupied)
    });
    run.result("native XDP", |r| r.xdp(&ssh, &data_name, true));
    run.result("management after attach", |r| {
        r.management(&ssh, &management, &baseline)
    });
    let remote = format!(
        "/tmp/honeypot-check-{}",
        run.directory
            .file_name()
            .ok_or("run has no name")?
            .to_str()
            .ok_or("run name is not UTF-8")?
    );
    let remote_binary = format!("{remote}/honeypot-probe");
    let mut report = None;
    run.result("clients", |r| {
        r.command(&probe_ssh, &["mkdir", "-m", "0700", "--", &remote])?;
        let binary = build(
            root,
            Binary::Probe,
            Some(&r.directory.join("probe-build.log")),
        )?;
        let output = Command::new("scp")
            .args(probe_ssh.options())
            .arg("-q")
            .arg(&binary)
            .arg(format!("{}:{remote_binary}", probe_ssh.destination()))
            .output()?;
        fs::write(r.directory.join("probe-copy.stdout"), &output.stdout)?;
        fs::write(r.directory.join("probe-copy.stderr"), &output.stderr)?;
        if !output.status.success() {
            return Err("copying prober failed".into());
        }
        r.command(
            &probe_ssh,
            &[
                "sudo",
                "ip",
                "link",
                "set",
                "dev",
                &raw_link.to_string(),
                "up",
            ],
        )?;
        r.command(
            &probe_ssh,
            &[
                "sudo",
                "ip",
                "route",
                "replace",
                "10.44.0.0/24",
                "via",
                &service.address.to_string(),
            ],
        )?;
        let command = probe_command(
            &remote_binary,
            service.address,
            raw,
            &raw_link,
            "clients",
            None,
        );
        let remote_command = format!(
            "cd {} && {}",
            shell(std::slice::from_ref(&remote))?,
            shell(&command)?
        );
        let output = r.output_words(&probe_ssh, &["sh".into(), "-c".into(), remote_command])?;
        fs::write(r.directory.join("probes.json"), &output.stdout)?;
        if !output.status.success() {
            return Err("prober process failed".into());
        }
        let parsed: Report = serde_json::from_slice(&output.stdout)?;
        let result = (|| {
            parsed.mptcp.value()?;
            parsed.ssh.value()?;
            parsed.private_hosts.value()?;
            parsed.gates.value()?;
            parsed.fleet.value()?;
            parsed.port_zero.value()?;
            Ok("all real-kernel and raw Ethernet clients passed".into())
        })();
        report = Some(parsed);
        result
    });
    run.result("SSH client log", |r| {
        let log = r.command(
            &probe_ssh,
            &["sudo", "cat", "--", &format!("{remote}/ssh.log")],
        )?;
        fs::write(r.directory.join("ssh-client.log"), log)?;
        Ok("saved OpenSSH client output".into())
    });
    let mut evidence = None;
    let mut drains = Vec::new();
    run.result("drain and collect", |r| {
        r.service(&ssh, "stop")?;
        let journal = r.command(
            &ssh,
            &[
                "sudo",
                "journalctl",
                "-u",
                "honeypot",
                "--no-pager",
                "-o",
                "cat",
            ],
        )?;
        drains = std::str::from_utf8(&journal)?
            .lines()
            .filter_map(|line| serde_json::from_str::<honeypot_world::record::Drain>(line).ok())
            .collect();
        let directory = r.directory.join("evidence");
        r.collect(&ssh, &directory)?;
        evidence = Some(Evidence::open(&directory)?);
        Ok("service stopped through SIGTERM; only events and captures copied".into())
    });
    run.result("evidence integrity", |_| {
        evidence.as_ref().ok_or("evidence unavailable")?.integrity()
    });
    run.result("writer drain", |_| {
        evidence
            .as_ref()
            .ok_or("evidence unavailable")?
            .drain(report.as_ref().ok_or("client report unavailable")?, &drains)
    });
    for (name, verify) in [
        (
            "MPTCP",
            Evidence::mptcp as fn(&Evidence, &Report) -> Result<String>,
        ),
        ("SSH", Evidence::ssh),
        ("trap gates and private hosts", Evidence::traps),
        ("port zero", Evidence::port_zero),
        (
            "backend configuration and clean shutdown",
            Evidence::backend,
        ),
    ] {
        run.result(name, |_| {
            verify(
                evidence.as_ref().ok_or("evidence unavailable")?,
                report.as_ref().ok_or("client report unavailable")?,
            )
        });
    }
    run.result("live equals replay", |r| {
        let evidence = evidence.as_ref().ok_or("evidence unavailable")?;
        let bytes = r.command(
            &ssh,
            &["sudo", provision::BINARY, "replay", provision::STATE_DIR],
        )?;
        let replayed: Vec<Standing> = std::str::from_utf8(&bytes)?
            .lines()
            .map(serde_json::from_str)
            .collect::<std::result::Result<_, _>>()?;
        let live = standings(evidence.lines.iter().filter_map(|l| match &l.event.record {
            Record::Attribution(a) => Some(a),
            _ => None,
        }));
        if live != replayed {
            return Err("live standings differ from replay".into());
        }
        let source = report
            .as_ref()
            .ok_or("client report unavailable")?
            .mptcp
            .value()?
            .source
            .ip();
        if !live.iter().any(|s| {
            s.visitor.source == source
                && s.inference.as_ref().is_some_and(|i| {
                    matches!(
                        i.model,
                        Some(honeypot_world::inference::Model::Declared { .. })
                    )
                })
        }) {
            return Err("prober has no declared-model visitor".into());
        }
        Ok(format!(
            "{} visitor standings match, including the prober's declaration",
            live.len()
        ))
    });
    run.result("restart after collection", |r| {
        r.service(&ssh, "start")?;
        Ok("service ready".into())
    });
    let traffic = |r: &mut Run, silent| -> Result<String> {
        let peer = report
            .as_ref()
            .and_then(|r| r.peer_mac)
            .ok_or("no resolved raw next hop from client run")?;
        let command = probe_command(
            &remote_binary,
            service.address,
            raw,
            &raw_link,
            if silent { "silent" } else { "alive" },
            Some(peer),
        );
        let output = r.output_words(&probe_ssh, &command)?;
        if !output.status.success() {
            return Err(format!(
                "raw traffic check: {}",
                String::from_utf8_lossy(&output.stderr)
            )
            .into());
        }
        Ok(if silent {
            "SYN and DNS received no IP answer for three seconds"
        } else {
            "SYN received a validated SYN ACK"
        }
        .into())
    };
    let mut killed = None;
    run.result("kill and silence", |r| {
        let previous = r.properties(&ssh)?;
        killed = Some(previous);
        let began = Instant::now();
        r.command(
            &ssh,
            &["sudo", "systemctl", "kill", "-s", "KILL", "honeypot"],
        )?;
        let detached_by = began + Duration::from_secs(u64::from(provision::RESTART_SECS) - 5);
        loop {
            match r.xdp(&ssh, &data_name, false) {
                Ok(_) => break,
                Err(error) if Instant::now() >= detached_by => return Err(error),
                Err(_) => std::thread::sleep(Duration::from_millis(100)),
            }
        }
        let facts = traffic(r, true)?;
        if began.elapsed() >= Duration::from_secs(provision::RESTART_SECS.into()) {
            return Err("crash checks exceeded the restart window".into());
        }
        Ok(facts)
    });
    run.result("management after crash", |r| {
        r.management(&ssh, &management, &baseline)
    });
    run.result("restart after kill", |r| {
        r.wait_restart(&ssh, killed.as_ref().ok_or("kill not attempted")?, false)
    });
    run.result("attach after kill", |r| r.xdp(&ssh, &data_name, true));
    run.result("traffic after kill", |r| traffic(r, false));
    run.result("management after restart", |r| {
        r.management(&ssh, &management, &baseline)
    });
    run.result("watchdog", |r| {
        let previous = r.properties(&ssh)?;
        if previous.pid == 0 {
            return Err("service has no main PID".into());
        }
        r.command(&ssh, &["sudo", "kill", "-STOP", &previous.pid.to_string()])?;
        r.wait_restart(&ssh, &previous, true)
    });
    run.result("attach after watchdog", |r| r.xdp(&ssh, &data_name, true));
    run.result("traffic after watchdog", |r| traffic(r, false));
    run.result("management after watchdog", |r| {
        r.management(&ssh, &management, &baseline)
    });
    let mut health_run = None;
    run.result("dashboard health", |r| {
        let deadline = Instant::now() + Duration::from_secs(10);
        let sensor: Sensor = loop {
            let sensor: Sensor = r.json(
                &ssh,
                &[
                    "curl",
                    "--fail",
                    "--silent",
                    "--show-error",
                    "--max-time",
                    "5",
                    "-H",
                    "Host: 127.0.0.1:8700",
                    "http://127.0.0.1:8700/api/health",
                ],
            )?;
            if sensor.writer.is_some() && sensor.xsk.is_some() {
                break sensor;
            }
            if Instant::now() >= deadline {
                return Err("dashboard did not publish health".into());
            }
            std::thread::sleep(Duration::from_millis(500));
        };
        health_run = sensor.run_id.clone();
        evidence::writer_health(sensor.writer.as_ref().ok_or("missing writer health")?)?;
        let xsk = sensor.xsk.as_ref().ok_or("missing XDP statistics")?;
        evidence::xsk_health(xsk)?;
        if sensor.frames_lost != 0
            || sensor.rx_queue_dropped != 0
            || sensor.tx_queue_dropped != 0
            || sensor.nic_rx_dropped.is_some_and(|n| n != 0)
        {
            return Err("dashboard reports frame loss".into());
        }
        Ok(format!(
            "dashboard has zero writer and frame loss; XSK statistics: {xsk:?}"
        ))
    });
    run.result("last log health", |r| {
        let directory = r.directory.join("final-evidence");
        r.collect(&ssh, &directory)?;
        let current_run = health_run
            .as_ref()
            .ok_or("dashboard run identity unavailable")?;
        let mut last = None;
        honeypot_world::evidence::read_log(&directory, |line| {
            if &line.run_id == current_run
                && let Record::Lifecycle(Lifecycle::Health {
                    writer,
                    backend_statistics,
                }) = line.event.record
            {
                last = Some((writer, backend_statistics));
            }
        })?;
        let (writer, Some(honeypot_world::record::BackendStatistics::AfXdp { xsk_statistics })) =
            last.ok_or("no final log health record")?
        else {
            return Err("no final log XDP counters".into());
        };
        evidence::writer_health(&writer)?;
        evidence::xsk_health(&xsk_statistics)?;
        Ok(format!(
            "last health record has zero writer loss; XSK statistics: {xsk_statistics:?}"
        ))
    });
    run.result("leave service ready", |r| {
        r.service(&ssh, "start")?;
        Ok("service running".into())
    });
    run.result("service journal", |r| {
        r.command(
            &ssh,
            &[
                "sudo",
                "journalctl",
                "-u",
                "honeypot",
                "--no-pager",
                "-o",
                "short-iso",
            ],
        )?;
        Ok("journal saved".into())
    });
    drop(master);
    if run.failures != 0 {
        return Err(format!(
            "{} checks failed; artifacts: {}",
            run.failures,
            run.directory.display()
        )
        .into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn artifacts_require_a_new_or_empty_private_directory() {
        let root = std::env::temp_dir().join(format!(
            "honeypot-check-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let directory = root.join("new");
        let mut run = Run::new(&directory).unwrap();
        assert_eq!(run.directory, fs::canonicalize(&directory).unwrap());
        assert_eq!(
            fs::metadata(&directory).unwrap().permissions().mode() & 0o777,
            0o700
        );
        let previous = b"previous check evidence";
        run.results.write_all(previous).unwrap();
        drop(run);
        assert!(Run::new(&directory).is_err());
        assert_eq!(fs::read(directory.join("results.txt")).unwrap(), previous);
        assert!(Run::new(&directory.join("results.txt")).is_err());

        let empty = root.join("empty");
        fs::create_dir(&empty).unwrap();
        fs::set_permissions(&empty, fs::Permissions::from_mode(0o755)).unwrap();
        let run = Run::new(&empty).unwrap();
        assert_eq!(
            fs::metadata(&empty).unwrap().permissions().mode() & 0o777,
            0o700
        );
        drop(run);
        fs::remove_dir_all(root).unwrap();
    }
}

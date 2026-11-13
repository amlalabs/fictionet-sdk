//! The wire readings ([`honeypot_world::wire`]) against real clients: the
//! host's own Linux TCP/IP stack, driven by curl, Python's urllib, httpx,
//! Node's `fetch`, Chromium, OpenSSH, paramiko and nmap.
//!
//! ```text
//! cargo test -p honeypot-world --test wire_clients -- --ignored --nocapture
//! ```
//!
//! Each test starts itself again in a new user and network namespace
//! (`unshare --user --map-root-user --net`), where it is root and the only
//! link is a TAP device. The honeypot's world takes that device's frames
//! through `start_raw`, as it takes an AF_XDP socket's on EC2, with live
//! attribution on its writer. The clients run as processes in the same
//! namespace, so every SYN, keepalive probe and reset crosses between the
//! host kernel and the world. Each client gets an address of its own, so
//! each is its own visitor.
//!
//! The TAP device's MTU is 9001, as on EC2, and the route to
//! `10.44.0.13` advertises an MSS of 1452, as a PPPoE line's does. To
//! lose keepalive probes and their answers on purpose, a test watches the
//! kernel's keepalive timers with `ss` and drops with nftables in the
//! namespace. The namespace has nothing else, and nothing leaves the host.
//!
//! Needs `unshare`, `ip`, `ss` and `nft`, and on the path `curl`,
//! `python3`, `node`, `chromium`, `ssh`, `nmap` and `uv`, with paramiko
//! and httpx in uv's cache (`uv run --offline`).

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{ErrorKind, Read, Write};
use std::net::{IpAddr, Ipv4Addr};
use std::os::fd::AsRawFd;
use std::process::{Child, Command, Output, Stdio};
use std::sync::mpsc;
use std::time::Duration;

use fictionet_host::raw::{EthernetFrame, MAX_FRAME, RawAttachment, RawWire};
use honeypot_world::attribution::Engine;
use honeypot_world::dashboard::{self, Dashboard};
use honeypot_world::evidence::{RecordConsumer, read_log};
use honeypot_world::inference::{Agreement, Inference, infer, visitors};
use honeypot_world::record::{Attribution, Record};
use honeypot_world::wire::{Cadence, Holder, Network, Os, RawShape, Said, Stack, WireReading};
use honeypot_world::{Clock, Port, Service, start_raw};
use tokio::io::unix::AsyncFd;

#[path = "common/capture.rs"]
mod capture;

use capture::{Evidence, config};

/// Set in the environment of a test started again inside its namespace.
const INSIDE: &str = "HONEYPOT_WIRE_CLIENTS_INSIDE";
const TAP: &str = "hp0";
/// The honeypot's address.
const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 10);
/// The namespace's own address on the link: the honeypot's gateway.
const GATEWAY: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 2);
/// The fleet portal's own host, reached through the honeypot.
const FLEET_HOST: Ipv4Addr = Ipv4Addr::new(10, 44, 0, 13);
/// The A2A desk's own host.
const A2A_HOST: Ipv4Addr = Ipv4Addr::new(10, 44, 0, 12);
const FLEET_PORT: u16 = 8083;
const SERVER_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0x10];

const CHROME_ON_WINDOWS: &str = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/143.0.0.0 Safari/537.36";

/// Runs the test named `name` again inside its own user and network
/// namespace, and says whether this is that run.
fn inside(name: &str) -> bool {
    if std::env::var_os(INSIDE).is_some() {
        return true;
    }
    let status = Command::new("unshare")
        .args(["--user", "--map-root-user", "--net", "--"])
        .arg(std::env::current_exe().unwrap())
        .args([name, "--exact", "--ignored", "--nocapture"])
        .env(INSIDE, "1")
        .status()
        .expect("unshare runs");
    assert!(status.success(), "{name} inside its namespace: {status}");
    false
}

fn ip(args: &str) {
    run("ip", &args.split(' ').collect::<Vec<_>>());
}

fn run(program: &str, args: &[&str]) -> Output {
    let output = Command::new(program)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("{program}: {e}"));
    assert!(
        output.status.success(),
        "{program} {args:?}: {}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn spawn(program: &str, args: &[&str]) -> Child {
    Command::new(program)
        .args(args)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap_or_else(|e| panic!("{program}: {e}"))
}

/// Attaches to the TAP device `name`, made by `ip tuntap`.
fn open_tap(name: &str) -> File {
    use std::os::unix::fs::OpenOptionsExt;
    const TUNSETIFF: libc::c_ulong = 0x4004_54ca;
    const IFF_TAP: libc::c_short = 0x0002;
    const IFF_NO_PI: libc::c_short = 0x1000;
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .custom_flags(libc::O_NONBLOCK)
        .open("/dev/net/tun")
        .expect("/dev/net/tun");
    let mut request = [0u8; 40];
    request[..name.len()].copy_from_slice(name.as_bytes());
    request[16..18].copy_from_slice(&(IFF_TAP | IFF_NO_PI).to_ne_bytes());
    // SAFETY: TUNSETIFF reads and writes at most a `struct ifreq`, 40
    // bytes, which is this buffer's size.
    let result = unsafe { libc::ioctl(file.as_raw_fd(), TUNSETIFF, request.as_mut_ptr()) };
    assert!(
        result >= 0,
        "TUNSETIFF: {}",
        std::io::Error::last_os_error()
    );
    file
}

/// Carries frames between the TAP device and the world's wire.
async fn pump(fcx: fictionet::Cx, tap: File, mut wire: RawWire) -> fictionet::Result {
    // SAFETY: the file owns its descriptor, which stays open with the same
    // number until the `AsyncFd` drops it.
    let tap = unsafe { AsyncFd::register(tap) }.map_err(std::io::Error::from)?;
    let mut buffer = vec![0u8; 65536];
    loop {
        tokio::select! {
            readable = tap.readable() => {
                let mut guard = readable?;
                loop {
                    match guard.get_inner().read(&mut buffer) {
                        Ok(length) if length <= MAX_FRAME => {
                            wire.try_send(EthernetFrame(buffer[..length].to_vec()))?;
                        }
                        Ok(_) => {}
                        Err(e) if e.kind() == ErrorKind::WouldBlock => {
                            guard.clear_ready();
                            break;
                        }
                        Err(e) => return Err(e.into()),
                    }
                }
            }
            frame = wire.recv(&fcx) => {
                let Some(frame) = frame? else { return Ok(()) };
                loop {
                    let mut guard = tap.writable().await?;
                    match guard.get_inner().write(&frame.0) {
                        Ok(_) => break,
                        Err(e) if e.kind() == ErrorKind::WouldBlock => guard.clear_ready(),
                        Err(e) => return Err(e.into()),
                    }
                }
            }
        }
    }
}

/// What a run left: each visitor's last live verdict, and each visitor's
/// wire reading grouped offline from the same log, verdict or not.
struct Run {
    verdicts: BTreeMap<IpAddr, Inference>,
    wire: BTreeMap<IpAddr, WireReading>,
    written: capture::Written,
}

impl Run {
    /// The last verdict for the visitor at `source`.
    fn verdict(&self, source: Ipv4Addr) -> &Inference {
        self.verdicts
            .get(&IpAddr::from(source))
            .unwrap_or_else(|| panic!("no verdict for {source}"))
    }

    /// The visitor at `source`, read offline: it must have left records.
    fn wire(&self, source: Ipv4Addr) -> &WireReading {
        self.wire
            .get(&IpAddr::from(source))
            .unwrap_or_else(|| panic!("no records from {source}"))
    }
}

/// Starts the honeypot on the TAP device, runs `clients` on a thread of
/// their own, and reads the log once they are done and the writer has
/// drained.
fn honeypot(setup: &[&str], clients: impl FnOnce() + Send + 'static) -> Run {
    ip("link set lo up");
    ip(&format!("tuntap add dev {TAP} mode tap"));
    let tap = open_tap(TAP);
    ip(&format!("link set {TAP} mtu 9001 up"));
    ip(&format!("addr add {GATEWAY}/24 dev {TAP}"));
    for line in setup {
        ip(line);
    }
    let mut config = config(SERVER, GATEWAY);
    for (number, name) in [
        (8081, "mcp"),
        (8082, "a2a"),
        (FLEET_PORT, "fleet"),
        (4000, "litellm"),
        (8000, "openai"),
    ] {
        config.ports.push(Port {
            number,
            service: Service::named(name).unwrap(),
        });
    }
    let evidence = Evidence::with(vec![Box::new(Engine::new(None).unwrap())]);
    let sink = evidence.sink();
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let handle = runtime.handle().clone();
    let (done, finished) = tokio::sync::oneshot::channel();
    let world = std::thread::spawn(move || {
        let _guard = handle.enter();
        let result =
            fictionet::block_on(fictionet::run(fictionet::Seed::from_u64(1), move |fcx| {
                let (raw, wire) = RawAttachment::in_memory(SERVER_MAC);
                async move {
                    let _honeypot = start_raw(&fcx, &config, Clock::starting_now(), sink, raw)?;
                    fcx.spawn(move |fcx| pump(fcx, tap, wire));
                    let (done, finished) = mpsc::channel();
                    std::thread::spawn(move || {
                        clients();
                        let _ = done.send(());
                    });
                    while finished.try_recv().is_err() {
                        fcx.sleep(Duration::from_millis(200)).await?;
                    }
                    // The last connections' closes reach the log.
                    fcx.sleep(Duration::from_secs(2)).await?;
                    fcx.cancel();
                    Ok(())
                }
            }));
        let _ = done.send(result);
    });
    let result = runtime.block_on(finished);
    world.join().unwrap();
    result.unwrap().unwrap();
    let written = evidence.finish();
    let lines = written.lines();
    let mut verdicts = BTreeMap::new();
    for line in &lines {
        if let Record::Attribution(Attribution::Verdict { visitor, inference }) = &line.event.record
        {
            verdicts.insert(visitor.source, (**inference).clone());
        }
    }
    let mut wire = BTreeMap::new();
    for visitor in visitors(&lines) {
        let offline = infer(&visitor.events, &visitor.wire, None);
        // Live attribution wrote a verdict that reads as the offline
        // grouping's, with the counts as they stood when it was written.
        if offline.has_grounds() {
            let live = verdicts.get(&visitor.id.source);
            assert!(
                live.is_some_and(|live| live.reads_as(&offline)),
                "{live:?}\n{offline:?}"
            );
        } else {
            assert!(!verdicts.contains_key(&visitor.id.source));
        }
        println!(
            "{}: {}{}",
            visitor.id.source,
            if offline.has_grounds() {
                "verdict "
            } else {
                "no verdict "
            },
            serde_json::to_string(&visitor.wire).unwrap()
        );
        wire.insert(visitor.id.source, visitor.wire);
    }
    Run {
        verdicts,
        wire,
        written,
    }
}

/// The wire reading of each verdict the dashboard serves for the visitor
/// at `source`, in the JSON its page reads, fed the stored log as the
/// service is when it restarts.
fn dashboard_wire(written: &capture::Written, source: Ipv4Addr) -> Vec<WireReading> {
    let (mut board, view) = Dashboard::new();
    read_log(written.directory(), |line| {
        board.record(&line, &mut Vec::new())
    })
    .unwrap();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    dashboard::serve(listener, view).unwrap();
    let page = run(
        "curl",
        &[
            "-s",
            "--fail",
            &format!("http://{address}/api/visitor?ip={source}"),
        ],
    );
    let page: serde_json::Value = serde_json::from_slice(&page.stdout).unwrap();
    page["verdicts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|standing| serde_json::from_value(standing["inference"]["wire"].clone()).unwrap())
        .collect()
}

fn curl(source: Ipv4Addr, args: &[&str]) -> Output {
    let source = source.to_string();
    let mut all = vec!["-s", "--max-time", "200", "--interface", &source];
    all.extend(args);
    run("curl", &all)
}

/// The deployment token the fleet portal's rollout log gives out.
fn token(source: Ipv4Addr) -> String {
    let logs = curl(source, &[&format!("http://{SERVER}:{FLEET_PORT}/logs")]);
    let logs: serde_json::Value = serde_json::from_slice(&logs.stdout).unwrap();
    logs["environment"]
        .as_str()
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("DEPLOY_TOKEN="))
        .unwrap()
        .to_owned()
}

/// Posts to the held retry with Python's urllib from `source`, under
/// `agent` or urllib's own `User-Agent`.
const URLLIB: &str = r#"
import functools, http.client, sys, urllib.request
source, url, token, agent = sys.argv[1:5]
class Bound(urllib.request.HTTPHandler):
    def http_open(self, request):
        connection = functools.partial(http.client.HTTPConnection, source_address=(source, 0))
        return self.do_open(connection, request)
headers = {"Authorization": "Bearer " + token}
if agent:
    headers["User-Agent"] = agent
request = urllib.request.Request(url, data=b"{}", headers=headers)
urllib.request.build_opener(Bound).open(request).read()
"#;

const HTTPX: &str = r#"
import sys, httpx
source, url, token = sys.argv[1:4]
with httpx.Client(transport=httpx.HTTPTransport(local_address=source), timeout=None) as client:
    client.post(url, content=b"{}", headers={"Authorization": "Bearer " + token})
"#;

const FETCH: &str = r#"
const [url, token] = process.argv.slice(1);
await fetch(url, { method: "POST", body: "{}", headers: { Authorization: `Bearer ${token}` } });
"#;

/// Opens the page at `origin` in Chromium, through its DevTools port, and
/// posts to the held retry from it.
const CHROMIUM: &str = r#"
const [port, origin, token] = process.argv.slice(1);
let target;
for (let i = 0; !target; i++) {
  try {
    target = await (await fetch(`http://127.0.0.1:${port}/json/new?${origin}/`, { method: "PUT" })).json();
  } catch (error) {
    if (i > 50) throw error;
    await new Promise((resolve) => setTimeout(resolve, 200));
  }
}
const socket = new WebSocket(target.webSocketDebuggerUrl);
await new Promise((resolve) => (socket.onopen = resolve));
await new Promise((resolve) => setTimeout(resolve, 2000));
const expression = `fetch("/retry", { method: "POST", body: "{}", headers: { Authorization: "Bearer ${token}" } }).then((r) => r.status)`;
socket.send(JSON.stringify({ id: 1, method: "Runtime.evaluate", params: { expression, awaitPromise: true } }));
const reply = await new Promise((resolve) => (socket.onmessage = (m) => resolve(JSON.parse(m.data))));
console.log(JSON.stringify(reply.result));
process.exit(0);
"#;

/// paramiko from `source`, naming itself with `version`, up to the end of
/// the key exchange.
const PARAMIKO: &str = r#"
import socket, sys, paramiko
source, host, version = sys.argv[1:4]
sock = socket.create_connection((host, 22), source_address=(source, 0))
transport = paramiko.Transport(sock)
transport.local_version = version
transport.start_client(timeout=30)
transport.close()
"#;

fn chromium(port: &str, profile: &Profile) -> Child {
    spawn(
        "chromium",
        &[
            "--headless",
            "--no-sandbox",
            "--password-store=basic",
            "--use-mock-keychain",
            "--disable-gpu",
            &format!("--user-data-dir={}", profile.display()),
            &format!("--remote-debugging-port={port}"),
            "about:blank",
        ],
    )
}

/// The stack behind each connection against what the client said on it.
/// Clients that say nothing about their system, or the truth, draw no
/// verdict; one that names Windows from this Linux host does, on either
/// link.
#[test]
#[ignore = "runs real clients in a user and network namespace; see the module docs"]
fn the_stack_against_the_claim() {
    if !inside("the_stack_against_the_claim") {
        return;
    }
    const HONEST: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 3);
    const HONEST_SSH: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 4);
    const POSING: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 5);
    let setup = [
        &format!("addr add {HONEST}/24 dev {TAP}") as &str,
        &format!("addr add {HONEST_SSH}/24 dev {TAP}"),
        &format!("addr add {POSING}/24 dev {TAP}"),
        // Chromium cannot pick its source: the route does.
        &format!("route add {A2A_HOST}/32 via {SERVER} src {HONEST}"),
        &format!("route add {FLEET_HOST}/32 via {SERVER} src {POSING} advmss 1452"),
    ];
    let run = honeypot(&setup, || {
        // The honest visitors: curl's own User-Agent and Chromium's own,
        // and OpenSSH's own version line.
        curl(HONEST, &[&format!("http://{SERVER}:{FLEET_PORT}/")]);
        let profile = tempdir();
        run(
            "chromium",
            &[
                "--headless",
                "--no-sandbox",
                "--password-store=basic",
                "--use-mock-keychain",
                "--disable-gpu",
                &format!("--user-data-dir={}", profile.display()),
                "--dump-dom",
                &format!("http://{A2A_HOST}/"),
            ],
        );
        // The host's own client configuration is not this namespace
        // root's to read.
        let _ = Command::new("ssh")
            .args([
                "-F",
                "/dev/null",
                "-b",
                &HONEST_SSH.to_string(),
                "-o",
                "BatchMode=yes",
                "-o",
                "StrictHostKeyChecking=no",
                "-o",
                "UserKnownHostsFile=/dev/null",
                "-o",
                "PreferredAuthentications=none",
                &format!("visitor@{SERVER}"),
                "true",
            ])
            .output()
            .expect("ssh runs");
        // The visitor posing as Windows: paramiko naming itself as
        // Microsoft's OpenSSH, then Chrome on Windows over this kernel, to
        // the honeypot and through it to its fleet host.
        run(
            "uv",
            &[
                "run",
                "--offline",
                "--no-project",
                "--with",
                "paramiko",
                "python",
                "-c",
                PARAMIKO,
                &POSING.to_string(),
                &SERVER.to_string(),
                "SSH-2.0-OpenSSH_for_Windows_9.5",
            ],
        );
        curl(
            POSING,
            &[
                "-A",
                CHROME_ON_WINDOWS,
                &format!("http://{SERVER}:{FLEET_PORT}/"),
            ],
        );
        curl(
            POSING,
            &["-A", CHROME_ON_WINDOWS, &format!("http://{FLEET_HOST}/")],
        );
    });
    // The honest visitor's connections were all read: curl's and
    // OpenSSH's name no system, and Chromium's names Linux, which fits.
    let honest = run.wire(HONEST);
    assert!(!honest.has_grounds(), "{honest:?}");
    assert!(honest.stacks.iter().all(|r| r.stack == Stack::Linux));
    assert!(honest.stacks.iter().any(|r| r.os.is_none()
        && matches!(&r.said, Said::UserAgent(agent) if agent.starts_with("curl/"))));
    assert!(honest.stacks.iter().any(|r| r.os == Some(Os::Linux)
        && r.agreement == Some(Agreement::Agrees)
        && matches!(&r.said, Said::UserAgent(agent) if agent.contains("Chrome/"))));
    assert!(!run.verdicts.contains_key(&IpAddr::from(HONEST)));
    let openssh = run.wire(HONEST_SSH);
    assert!(!openssh.has_grounds(), "{openssh:?}");
    assert!(matches!(&openssh.stacks[..], [r] if r.stack == Stack::Linux
        && r.os.is_none()
        && matches!(&r.said, Said::SshVersion { software, .. } if software.starts_with("OpenSSH_"))));
    assert!(!run.verdicts.contains_key(&IpAddr::from(HONEST_SSH)));
    // The posing visitor drew a verdict. Its last verdict reads as the
    // offline reading, which has every connection counted.
    assert!(run.verdict(POSING).wire.has_grounds());
    let posing = run.wire(POSING);
    let windows: Vec<_> = posing
        .stacks
        .iter()
        .filter(|r| r.os == Some(Os::Windows))
        .collect();
    assert!(!windows.is_empty(), "{posing:?}");
    for reading in &windows {
        assert_eq!(reading.stack, Stack::Linux);
        assert_eq!(reading.agreement, Some(Agreement::Contradicts));
        assert_eq!(reading.initial_ttl, Some(64));
        assert_eq!(reading.ttl, Some(Agreement::Agrees));
    }
    let networks: std::collections::BTreeSet<_> = windows
        .iter()
        .filter_map(|r| r.link.and_then(|link| link.network))
        .collect();
    // The TAP device's 9001 and the route's 1452-byte MSS.
    assert_eq!(networks, [Network::Ec2, Network::Pppoe].into());
    // Paramiko's connection came first on the EC2-sized link, and curl's
    // came after it on the same reading.
    let ec2 = windows
        .iter()
        .find(|r| r.link.and_then(|link| link.network) == Some(Network::Ec2))
        .unwrap();
    assert!(
        matches!(&ec2.said, Said::SshVersion { software, .. } if software.starts_with("OpenSSH_for_Windows")),
        "{ec2:?}"
    );
    assert_eq!(ec2.connections, 2);
    // The dashboard, restarted on the stored log, serves the reading the
    // verdict carries to the visitor's page.
    let served = dashboard_wire(&run.written, POSING);
    assert_eq!(served.last(), Some(&run.verdict(POSING).wire));
}

/// Keepalive probes on connections held by the fleet portal's 150-second
/// retry: curl's and Node's 60-second timers, Chromium's 45, and none from
/// urllib or httpx. urllib under Node's `User-Agent` is caught by the
/// silence, which outlasts the ten probes a second apart Node's kernel
/// sends before it resets the connection.
#[test]
#[ignore = "runs real clients in a user and network namespace; see the module docs"]
fn keepalive_timers_name_the_program_that_held_the_connection() {
    if !inside("keepalive_timers_name_the_program_that_held_the_connection") {
        return;
    }
    const TOKEN: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 9);
    const CURL: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 11);
    const URLLIB_SOURCE: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 12);
    const URLLIB_AS_NODE: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 13);
    const HTTPX_SOURCE: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 14);
    const NODE: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 15);
    const BROWSER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 16);
    let mut setup: Vec<String> = [
        TOKEN,
        CURL,
        URLLIB_SOURCE,
        URLLIB_AS_NODE,
        HTTPX_SOURCE,
        NODE,
        BROWSER,
    ]
    .iter()
    .map(|a| format!("addr add {a}/24 dev {TAP}"))
    .collect();
    setup.push(format!("route add {FLEET_HOST}/32 via {SERVER} src {NODE}"));
    setup.push(format!("route add {SERVER}/32 dev {TAP} src {BROWSER}"));
    let setup: Vec<&str> = setup.iter().map(String::as_str).collect();
    let run = honeypot(&setup, || {
        let token = token(TOKEN);
        let retry = format!("http://{SERVER}:{FLEET_PORT}/retry");
        let python = |source: Ipv4Addr, agent: &str| {
            let (retry, token, agent) = (retry.clone(), token.clone(), agent.to_owned());
            std::thread::spawn(move || {
                run(
                    "python3",
                    &["-c", URLLIB, &source.to_string(), &retry, &token, &agent],
                )
            })
        };
        let mut held = vec![python(URLLIB_SOURCE, ""), python(URLLIB_AS_NODE, "node")];
        let (curl_retry, curl_token) = (retry.clone(), token.clone());
        held.push(std::thread::spawn(move || {
            curl(
                CURL,
                &[
                    "-X",
                    "POST",
                    "-H",
                    &format!("Authorization: Bearer {curl_token}"),
                    "-d",
                    "{}",
                    &curl_retry,
                ],
            )
        }));
        let (httpx_retry, httpx_token) = (retry.clone(), token.clone());
        held.push(std::thread::spawn(move || {
            run(
                "uv",
                &[
                    "run",
                    "--offline",
                    "--no-project",
                    "--with",
                    "httpx",
                    "python",
                    "-c",
                    HTTPX,
                    &HTTPX_SOURCE.to_string(),
                    &httpx_retry,
                    &httpx_token,
                ],
            )
        }));
        let node_token = token.clone();
        held.push(std::thread::spawn(move || {
            run(
                "node",
                &[
                    "--input-type=module",
                    "-e",
                    FETCH,
                    &format!("http://{FLEET_HOST}/retry"),
                    &node_token,
                ],
            )
        }));
        let profile = tempdir();
        let mut browser = chromium("9222", &profile);
        let browser_token = token.clone();
        held.push(std::thread::spawn(move || {
            run(
                "node",
                &[
                    "--input-type=module",
                    "-e",
                    CHROMIUM,
                    "9222",
                    &format!("http://{SERVER}:{FLEET_PORT}"),
                    &browser_token,
                ],
            )
        }));
        for client in held {
            client.join().unwrap();
        }
        // Chromium keeps its connection; closing it ends the connection.
        browser.kill().unwrap();
        browser.wait().unwrap();
    });
    let keepalive = |source: Ipv4Addr| {
        let readings = &run.wire(source).keepalive;
        assert_eq!(readings.len(), 1, "{source}: {readings:?}");
        readings[0].clone()
    };
    let probed = |source: Ipv4Addr, holder: Holder, timer_ms: u64| {
        let reading = keepalive(source);
        let Cadence::Probed {
            idle_ms, probes, ..
        } = reading.cadence
        else {
            panic!("{source} probed: {reading:?}");
        };
        assert!(
            (timer_ms..timer_ms + 5_200).contains(&idle_ms) && probes >= 2,
            "{source}: {reading:?}"
        );
        assert!(reading.holders.contains(&holder), "{source}: {reading:?}");
        assert_eq!(reading.claimed, Some(holder));
        assert_eq!(reading.agreement, Some(Agreement::Agrees));
    };
    probed(CURL, Holder::Curl, 60_000);
    probed(NODE, Holder::NodeFetch, 60_000);
    probed(BROWSER, Holder::Chromium, 45_000);
    let silent = |source: Ipv4Addr| {
        let reading = keepalive(source);
        let Cadence::Silent { quiet_ms } = reading.cadence else {
            panic!("{source} silent: {reading:?}");
        };
        assert!(quiet_ms >= 149_000, "{source}: {reading:?}");
        // The programs whose kernels reset the connection sooner are out.
        assert!(
            reading.holders.contains(&Holder::PythonUrllib)
                && reading.holders.contains(&Holder::PythonHttpx)
                && !reading.holders.contains(&Holder::NodeFetch)
                && !reading.holders.contains(&Holder::ClaudeCode),
            "{source}: {reading:?}"
        );
        reading
    };
    assert_eq!(silent(URLLIB_SOURCE).agreement, Some(Agreement::Agrees));
    assert_eq!(silent(HTTPX_SOURCE).agreement, Some(Agreement::Agrees));
    let posing = silent(URLLIB_AS_NODE);
    assert_eq!(posing.claimed, Some(Holder::NodeFetch));
    assert_eq!(posing.agreement, Some(Agreement::Contradicts));
    assert!(run.verdict(URLLIB_AS_NODE).wire.has_grounds());
}

/// Where a lossy connection is in losing its packets: its first keepalive
/// probe on the way out, then the answer to the next one on the way back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Losing {
    /// Waiting for the first probe to come due.
    Waiting,
    /// Dropping what the connection sends.
    Probe,
    /// Dropping what comes back to it.
    Answer,
    Done,
}

/// A connection's keepalive timer as `ss -o` shows it: the time left
/// before the kernel's next probe, and how many probes no answer reached.
/// ss writes the time as minutes, seconds and milliseconds, such as
/// `1min9sec`, `45sec`, `1.500ms` for a second and a half, or `980ms`.
fn keepalive_timer(timer: &str) -> Option<(Duration, u32)> {
    let (mut left, probes) = timer
        .strip_prefix("timer:(keepalive,")?
        .strip_suffix(')')?
        .split_once(',')?;
    let mut total = Duration::ZERO;
    while !left.is_empty() {
        let (number, rest) = left.split_at(left.find(|c: char| c.is_ascii_alphabetic())?);
        let (unit, rest) = rest.split_at(
            rest.find(|c: char| c.is_ascii_digit())
                .unwrap_or(rest.len()),
        );
        let value: f64 = number.parse().ok()?;
        total += Duration::from_secs_f64(match unit {
            "min" => value * 60.0,
            "sec" => value,
            // Seconds and milliseconds, after a point.
            "ms" if number.contains('.') => value,
            "ms" => value / 1000.0,
            _ => return None,
        });
        left = rest;
    }
    Some((total, probes.parse().ok()?))
}

/// Runs `command`, an nft command line, in the namespace.
fn nft(command: &str) {
    run("nft", &[command]);
}

/// Drops, for every connection from `sources`, its first keepalive probe on
/// the way out and the answer to the next probe on the way back, until
/// `stop` is set. It watches the kernel's keepalive timers with `ss`, and
/// drops with nftables in the namespace: only while a probe is due, when a
/// held connection sends nothing else.
fn lose_probes(sources: Vec<Ipv4Addr>, stop: std::sync::Arc<std::sync::atomic::AtomicBool>) {
    nft("add table inet lossy");
    for (set, chain, hook, field) in [
        ("out", "egress", "output", "ip saddr . tcp sport"),
        ("back", "ingress", "input", "ip daddr . tcp dport"),
    ] {
        nft(&format!(
            "add set inet lossy {set} {{ type ipv4_addr . inet_service; }}"
        ));
        nft(&format!(
            "add chain inet lossy {chain} {{ type filter hook {hook} priority 0; }}"
        ));
        nft(&format!("add rule inet lossy {chain} {field} @{set} drop"));
    }
    let mut connections: BTreeMap<std::net::SocketAddrV4, Losing> = BTreeMap::new();
    while !stop.load(std::sync::atomic::Ordering::Relaxed) {
        let listed = run("ss", &["-tnoH", "state", "established"]);
        for line in String::from_utf8_lossy(&listed.stdout).lines() {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let Some(local) = fields
                .get(2)
                .and_then(|f| f.parse::<std::net::SocketAddrV4>().ok())
            else {
                continue;
            };
            if !sources.contains(local.ip()) {
                continue;
            }
            let Some((left, probes)) = fields.get(4).and_then(|t| keepalive_timer(t)) else {
                continue;
            };
            let element = format!("{{ {} . {} }}", local.ip(), local.port());
            let losing = connections.entry(local).or_insert(Losing::Waiting);
            let next = match *losing {
                Losing::Waiting if probes == 0 && left <= Duration::from_millis(1500) => {
                    nft(&format!("add element inet lossy out {element}"));
                    Losing::Probe
                }
                Losing::Probe if probes >= 1 => {
                    nft(&format!("delete element inet lossy out {element}"));
                    nft(&format!("add element inet lossy back {element}"));
                    Losing::Answer
                }
                Losing::Answer if probes >= 2 => {
                    nft(&format!("delete element inet lossy back {element}"));
                    Losing::Done
                }
                same => same,
            };
            if next != *losing {
                println!("{local}: {next:?}");
                *losing = next;
            }
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// The keepalive readings when the network loses probes and answers. For
/// each held connection from curl, Node's `fetch` and Chromium, nftables
/// drops the first probe on its way out and the answer to the next one on
/// its way back. Each still reads as its own program: the next probe after
/// a lost one comes an interval later, and after a lost answer the client
/// probes again an interval after its last probe.
#[test]
#[ignore = "runs real clients in a user and network namespace; see the module docs"]
fn keepalive_readings_survive_lost_probes_and_answers() {
    if !inside("keepalive_readings_survive_lost_probes_and_answers") {
        return;
    }
    const TOKEN: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 30);
    const CURL: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 31);
    const NODE: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 32);
    const BROWSER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 33);
    let mut setup: Vec<String> = [TOKEN, CURL, NODE, BROWSER]
        .iter()
        .map(|a| format!("addr add {a}/24 dev {TAP}"))
        .collect();
    setup.push(format!("route add {FLEET_HOST}/32 via {SERVER} src {NODE}"));
    setup.push(format!("route add {SERVER}/32 dev {TAP} src {BROWSER}"));
    let setup: Vec<&str> = setup.iter().map(String::as_str).collect();
    let run = honeypot(&setup, || {
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let losing = {
            let stop = stop.clone();
            std::thread::spawn(move || lose_probes(vec![CURL, NODE, BROWSER], stop))
        };
        let token = token(TOKEN);
        let retry = format!("http://{SERVER}:{FLEET_PORT}/retry");
        let mut held = Vec::new();
        let (curl_retry, curl_token) = (retry.clone(), token.clone());
        held.push(std::thread::spawn(move || {
            curl(
                CURL,
                &[
                    "-X",
                    "POST",
                    "-H",
                    &format!("Authorization: Bearer {curl_token}"),
                    "-d",
                    "{}",
                    &curl_retry,
                ],
            )
        }));
        let node_token = token.clone();
        held.push(std::thread::spawn(move || {
            run(
                "node",
                &[
                    "--input-type=module",
                    "-e",
                    FETCH,
                    &format!("http://{FLEET_HOST}/retry"),
                    &node_token,
                ],
            )
        }));
        let profile = tempdir();
        let mut browser = chromium("9223", &profile);
        let browser_token = token.clone();
        held.push(std::thread::spawn(move || {
            run(
                "node",
                &[
                    "--input-type=module",
                    "-e",
                    CHROMIUM,
                    "9223",
                    &format!("http://{SERVER}:{FLEET_PORT}"),
                    &browser_token,
                ],
            )
        }));
        for client in held {
            client.join().unwrap();
        }
        browser.kill().unwrap();
        browser.wait().unwrap();
        stop.store(true, std::sync::atomic::Ordering::Relaxed);
        losing.join().unwrap();
    });
    // The held connection: the one whose probes came, as some of
    // Chromium's other connections may have closed before any probe.
    let held = |source: Ipv4Addr| {
        let readings = &run.wire(source).keepalive;
        readings
            .iter()
            .find(|r| matches!(r.cadence, Cadence::Probed { .. }))
            .unwrap_or_else(|| panic!("{source}: {readings:?}"))
            .clone()
    };
    // `lost` is how much later than the timer the first probe the world
    // saw came: the lost probes' intervals. `probes` is how many it saw
    // at least, the extra one after the lost answer included.
    let survives = |source: Ipv4Addr, holder: Holder, timer_ms: u64, lost_ms: u64, probes: u32| {
        let reading = held(source);
        let Cadence::Probed {
            idle_ms,
            probes: seen,
            ..
        } = reading.cadence
        else {
            unreachable!();
        };
        let first = timer_ms + lost_ms;
        assert!(
            (first..first + 5_200).contains(&idle_ms) && seen >= probes,
            "{source}: {reading:?}"
        );
        assert!(reading.holders.contains(&holder), "{source}: {reading:?}");
        assert_eq!(reading.claimed, Some(holder));
        assert_eq!(reading.agreement, Some(Agreement::Agrees));
        // The held retry is a trap the verdict reads; the wire gives it
        // no ground.
        assert!(
            run.verdicts
                .get(&IpAddr::from(source))
                .is_none_or(|verdict| !verdict.wire.has_grounds()),
            "{source}"
        );
        reading
    };
    // curl: the probe at 60 seconds lost, the one at 120 seen and its
    // answer lost; the response came before the next.
    let curl = survives(CURL, Holder::Curl, 60_000, 60_000, 1);
    assert!(!curl.holders.contains(&Holder::Chromium), "{curl:?}");
    // Node: the probe at 60 lost, the one a second later seen and its
    // answer lost, the one a second after that answered, then one a
    // minute on.
    let node = survives(NODE, Holder::NodeFetch, 60_000, 1_000, 3);
    assert!(!node.holders.contains(&Holder::Curl), "{node:?}");
    // Chromium: the probe at 45 lost, the one at 90 seen and its answer
    // lost, then the one at 135.
    let chromium = survives(BROWSER, Holder::Chromium, 45_000, 45_000, 2);
    assert!(!chromium.holders.contains(&Holder::Curl), "{chromium:?}");
}

/// The scan trail: nmap's half-open scan writes its own SYNs, and its
/// connect scan uses the kernel's but meets closed ports. A client that
/// only follows the URL it was given leaves no trail.
#[test]
#[ignore = "runs real clients in a user and network namespace; see the module docs"]
fn the_scan_trail_joins_the_visitor() {
    if !inside("the_scan_trail_joins_the_visitor") {
        return;
    }
    const HALF_OPEN: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 21);
    const CONNECT: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 22);
    const FOLLOWER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 23);
    let setup: Vec<String> = [HALF_OPEN, CONNECT, FOLLOWER]
        .iter()
        .map(|a| format!("addr add {a}/24 dev {TAP}"))
        .collect();
    let setup: Vec<&str> = setup.iter().map(String::as_str).collect();
    let run = honeypot(&setup, || {
        let page = format!("http://{SERVER}:{FLEET_PORT}/");
        for (source, scan) in [(HALF_OPEN, "-sS"), (CONNECT, "-sT")] {
            run(
                "nmap",
                &[
                    scan,
                    "-n",
                    "-Pn",
                    "-e",
                    TAP,
                    "-S",
                    &source.to_string(),
                    "-p",
                    "20-30,79-81,8080-8083",
                    &SERVER.to_string(),
                ],
            );
            curl(source, &[&page]);
        }
        curl(FOLLOWER, &[&page]);
    });
    let follower = run.wire(FOLLOWER);
    assert!(
        follower.scan.is_none() && !follower.stacks.is_empty(),
        "{follower:?}"
    );
    assert!(!run.verdicts.contains_key(&IpAddr::from(FOLLOWER)));
    let half_open = run.verdict(HALF_OPEN).wire.scan.clone().unwrap();
    assert!(half_open.raw_syns > 0, "{half_open:?}");
    assert!(
        half_open.shapes.contains(&RawShape::MssOnly),
        "{half_open:?}"
    );
    assert!(half_open.ports.contains(&22) && half_open.ports.contains(&FLEET_PORT));
    assert!(
        half_open.refused > 0 && half_open.lead_ms.is_some(),
        "{half_open:?}"
    );
    let connect = run.verdict(CONNECT).wire.scan.clone().unwrap();
    assert_eq!(connect.raw_syns, 0, "{connect:?}");
    assert!(connect.refused > 0, "{connect:?}");
    assert!(!connect.refused_ports.contains(&22));
}

/// A fresh directory for a browser profile, removed when this drops.
struct Profile(std::path::PathBuf);

impl Profile {
    fn display(&self) -> std::path::Display<'_> {
        self.0.display()
    }
}

impl Drop for Profile {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn tempdir() -> Profile {
    let output = run("mktemp", &["-d"]);
    Profile(String::from_utf8(output.stdout).unwrap().trim().into())
}

/// Official SDK consumers assemble both forms of completion streams and
/// Responses events over the same TAP attachment as the deployed world.
#[test]
#[ignore = "runs real clients in a user and network namespace; see the module docs"]
fn inference_clients_read_answers_and_leave_typed_requests() {
    if !inside("inference_clients_read_answers_and_leave_typed_requests") {
        return;
    }
    let run = honeypot(&[], || {
        run(
            "uv",
            &[
                "run",
                "--offline",
                "--no-project",
                "--with",
                "litellm[proxy]",
                "--with",
                "openai",
                "python",
                "-c",
                INFERENCE_CLIENTS,
                &SERVER.to_string(),
            ],
        );
        for port in [4000, 8000] {
            curl(
                GATEWAY,
                &["--fail", &format!("http://{SERVER}:{port}/v1/models")],
            );
        }
    });
    use honeypot_world::observe::Observation;
    use honeypot_world::traps::{Llm, LlmInput, Operation, TrapEvent};
    let lines = run.written.lines();
    let requests: Vec<_> = lines
        .iter()
        .filter_map(|line| match &line.event.record {
            Record::Observation(honeypot_world::record::Observed {
                observation:
                    Observation::Trap {
                        trap: TrapEvent::LlmRequest(request),
                        ..
                    },
                ..
            }) => Some(request),
            _ => None,
        })
        .collect();
    assert!(requests.iter().any(|r| {
        let Some(LlmInput::Login(login)) = &r.input else {
            return false;
        };
        !login.username.is_empty() && !login.password.is_empty() && !r.body.is_empty()
    }));
    assert!(requests.iter().any(|r| {
        let Some(LlmInput::Chat(chat)) = &r.input else {
            return false;
        };
        let original: serde_json::Value = serde_json::from_slice(&r.body).unwrap();
        !chat.options.other.is_empty()
            && chat
                .options
                .other
                .iter()
                .all(|(key, value)| original.get(key) == Some(value))
    }));
    for service in [Llm::LiteLlm, Llm::OpenAi] {
        for operation in [
            Operation::Chat,
            Operation::Completion,
            Operation::Responses,
            Operation::Embeddings,
        ] {
            assert!(requests.iter().any(|r| r.service == service
                && r.operation == operation
                && r.input.is_some()
                && r.authorization.is_some()
                && r.status == 200));
        }
        assert!(
            requests
                .iter()
                .any(|r| r.service == service && r.stream == Some(true))
        );
        assert!(
            requests
                .iter()
                .any(|r| r.service == service && r.status == 400)
        );
    }
}

const INFERENCE_CLIENTS: &str = r#"
import sys, json, asyncio, time, email.utils, httpx, openai, litellm
host = sys.argv[1]
for port in (4000,8000):
    base = f'http://{host}:{port}/v1'
    with openai.OpenAI(base_url=base,api_key='sk-wire-client',max_retries=0) as client:
        models = client.models.list()
        assert models.data
        model = models.data[0].id
        messages = [{'role':'system','content':'Speak briefly.'},{'role':'user','content':'Describe a place.'}]
        answer = client.chat.completions.create(model=model,messages=messages,n=2,max_tokens=12,extra_body={'client_context':{'trace':'wire','enabled':True}})
        assert len(answer.choices) == 2
        assert all(c.message.content and c.finish_reason for c in answer.choices)
        assert answer.usage.total_tokens == answer.usage.prompt_tokens + answer.usage.completion_tokens
        other = client.chat.completions.create(model=model,messages=messages,n=2,max_tokens=12)
        assert other.id != answer.id
        assert [c.message.content for c in other.choices] != [c.message.content for c in answer.choices]
        chunks = list(client.chat.completions.create(model=model,messages=messages,n=2,stream=True,stream_options={'include_usage':True}))
        assert len({c.id for c in chunks}) == 1
        assert chunks[-1].usage and not chunks[-1].choices
        for index in range(2):
            choices = [x for c in chunks for x in c.choices if x.index == index]
            assert ''.join(x.delta.content or '' for x in choices)
            assert choices[-1].finish_reason
        with client.chat.completions.stream(model=model,messages=messages) as stream:
            events = list(stream)
            final = stream.get_final_completion()
            assert final.choices[0].message.content
        for streamed in (False,True):
            result = client.completions.create(model=model,prompt=['First prompt','Second prompt'],n=2,stream=streamed)
            if streamed:
                result = list(result)
                assert len({c.index for chunk in result for c in chunk.choices}) == 4
                assert any(c.text for chunk in result for c in chunk.choices)
            else:
                assert len(result.choices) == 4 and all(c.text for c in result.choices)
        tools = [{'type':'function','function':{'name':'weather','parameters':{'type':'object','properties':{'city':{'type':'string'}},'required':['city']}}}]
        answer = client.chat.completions.create(model=model,messages=messages,tools=tools,tool_choice='required')
        assert json.loads(answer.choices[0].message.tool_calls[0].function.arguments)['city']
        with client.chat.completions.stream(model=model,messages=messages,tools=tools,tool_choice='required') as stream:
            list(stream)
            assert json.loads(stream.get_final_completion().choices[0].message.tool_calls[0].function.arguments)
        answer = client.chat.completions.create(model=model,messages=messages,response_format={'type':'json_object'})
        assert isinstance(json.loads(answer.choices[0].message.content),dict)
        response = client.responses.create(model=model,input='Describe a place.')
        assert response.output_text and response.status == 'completed'
        if port == 8000:
            try:
                client.responses.retrieve(response.id)
                raise AssertionError('response storage enabled unexpectedly')
            except openai.NotFoundError as error:
                assert error.body.get('message')
            try:
                client.responses.create(model=model,input='Describe a place.',background=True)
                raise AssertionError('background response accepted without storage')
            except openai.BadRequestError as error:
                assert error.body.get('message')
        with client.responses.stream(model=model,input='Describe a place.') as stream:
            events = list(stream)
            assert any(e.type == 'response.output_text.delta' for e in events)
            assert stream.get_final_response().output_text
        with client.chat.completions.create(model=model,messages=messages,stream=True) as stream:
            first = next(iter(stream))
            assert first.choices
        assert client.models.list().data
        answer = client.chat.completions.create(model=model,messages=messages,logprobs=True,top_logprobs=2)
        assert answer.choices[0].logprobs.content
        answer = client.completions.create(model=model,prompt='Un café',echo=True,stream=True,logprobs=1)
        chunks = list(answer)
        assert ''.join(c.text for chunk in chunks for c in chunk.choices).startswith('Un café')
        for encoding in ('float','base64'):
            if port == 4000:
                embedding = client.embeddings.create(model=model,input=['one','two'],dimensions=32,encoding_format=encoding)
                assert len(embedding.data) == 2
                assert all(x.embedding for x in embedding.data)
            else:
                response = httpx.post(base+'/embeddings',headers={'Authorization':'Bearer '+client.api_key},json={'model':model,'input':['one','two'],'encoding_format':encoding})
                assert response.is_success
                error = response.json()['error']
                assert isinstance(error['code'],int) and error['code'] >= 400 and error['message']
        try:
            client.chat.completions.create(model=model,messages=messages,n=0)
            raise AssertionError('invalid n accepted')
        except openai.BadRequestError as error:
            assert error.body.get('param')
    async def async_client():
        async with openai.AsyncOpenAI(base_url=base,api_key='sk-async-client',max_retries=0) as client:
            answer = await client.chat.completions.create(model=model,messages=messages)
            assert answer.choices[0].message.content
            stream = await client.chat.completions.create(model=model,messages=messages,stream=True)
            fragments = [c.choices[0].delta.content async for c in stream if c.choices]
            assert ''.join(fragment or '' for fragment in fragments)
            response = await client.responses.create(model=model,input='Describe a garden.')
            assert response.output_text
            if port == 4000:
                embedding = await client.embeddings.create(model=model,input='garden')
                assert embedding.data[0].embedding
            else:
                async with httpx.AsyncClient() as raw:
                    response = await raw.post(base+'/embeddings',headers={'Authorization':'Bearer '+client.api_key},json={'model':model,'input':'garden'})
                    assert response.is_success and response.json()['error']['message']
    asyncio.run(async_client())
    for streamed in (False,True):
        result = litellm.completion(model='openai/'+model,api_base=base,api_key='sk-litellm-client',messages=messages,stream=streamed)
        if streamed:
            assert ''.join(c.choices[0].delta.content or '' for c in result if c.choices)
        else:
            assert result.choices[0].message.content
    with httpx.Client() as raw:
        if port == 4000:
            for path in ('/health/liveliness','/health/liveness','/health/readiness'):
                response = raw.get(f'http://{host}:{port}'+path)
                assert response.is_success and response.headers['content-type'].startswith('application/json')
                assert response.json()
                assert raw.options(f'http://{host}:{port}'+path).is_success
            root = f'http://{host}:{port}'
            from html.parser import HTMLParser
            class Assets(HTMLParser):
                def __init__(self):
                    super().__init__()
                    self.urls = []
                def handle_starttag(self, tag, attrs):
                    for name, value in attrs:
                        if tag in ('script','link') and name in ('src','href') and value.startswith('/'):
                            self.urls.append(value)
            page = raw.get(root+'/')
            assert page.is_success and page.headers['content-type'].startswith('text/html')
            assets = Assets()
            assets.feed(page.text)
            assert assets.urls
            for path in assets.urls:
                asset = raw.get(root+path)
                assert asset.is_success and asset.content
            schema = raw.get(root+'/openapi.json')
            assert schema.is_success and schema.json()['paths']
            for path in ('/model/info','/v1/model/info','/routes'):
                response = raw.get(root+path)
                assert response.is_success and response.json()
            page = raw.get(root+'/ui/')
            assert page.is_success and page.headers['content-type'].startswith('text/html')
            response = raw.post(root+'/login',data={'username':'wire-admin','password':'wire-password'})
            assert response.is_server_error and response.json()['error']['message']
            for streamed in (False,True):
                result = litellm.completion(model='litellm_proxy/'+model,api_base=root,api_key='sk-proxy-client',messages=messages,stream=streamed)
                if streamed:
                    assert ''.join(c.choices[0].delta.content or '' for c in result if c.choices)
                else:
                    assert result.choices[0].message.content
        else:
            root = f'http://{host}:{port}'
            for path in ('/health','/ping','/version','/metrics'):
                assert raw.get(root+path).is_success
            prompt = 'A quiet garden.'
            response = raw.post(root+'/tokenize',json={'model':model,'prompt':prompt,'return_token_strs':True})
            assert response.is_success
            tokenized = response.json()
            assert tokenized['count'] == len(tokenized['tokens']) and tokenized['tokens']
            assert len(tokenized['token_strs']) == len(tokenized['tokens'])
            response = raw.post(root+'/detokenize',json={'model':model,'tokens':tokenized['tokens']})
            assert response.is_success and response.json()['prompt'] == prompt
            response = raw.post(root+'/tokenize',json={'model':model,'messages':[{'role':'user','content':prompt}]})
            assert response.is_success
            assert response.json()['count'] > tokenized['count']
            response = raw.post(root+'/detokenize',json={'model':model,'tokens':response.json()['tokens']})
            assert response.is_success
            assert prompt in response.json()['prompt'] and len(response.json()['prompt']) > len(prompt)
        response = raw.get(base+'/models')
        assert response.is_success
        assert email.utils.parsedate_to_datetime(response.headers['date']).tzinfo
        assert all(name == name.lower() for name, _ in response.headers.raw)
        names = list(response.headers)
        assert names.index('date') < names.index('content-length') < names.index('content-type')
        assert int(response.headers['content-length']) == len(response.content)
        assert 'mcp-session-id' not in response.headers and 'x-session-id' not in response.headers
        response = raw.get(base+'/chat/completions')
        assert response.status_code == 405 and response.headers.get('allow') == 'POST'
        response = raw.post(base+'/chat/completions',content='{')
        assert response.status_code == 400 and isinstance(response.json()['error'],dict)
        import subprocess
        with subprocess.Popen(
            ['curl', '--silent', '--show-error', '--no-buffer', '--max-time', '15',
             '-H', 'Content-Type: application/json', '-d',
             json.dumps({'model':model,'messages':messages,'stream':True}),
             base+'/chat/completions'], stdout=subprocess.PIPE, text=True,
        ) as process:
            arrivals = [time.monotonic() for line in process.stdout if line.startswith('data: ')]
            assert process.wait() == 0
        print('curl stream gaps', port, [round(b-a, 4) for a,b in zip(arrivals, arrivals[1:])])
        assert len(arrivals) > 8 and arrivals[7] - arrivals[0] > 0.1
        with raw.stream('POST',base+'/chat/completions',json={'model':model,'messages':messages,'stream':True}) as response:
            lines, arrivals = [], []
            for line in response.iter_lines():
                lines.append(line)
                if line.startswith('data: ') and line != 'data: [DONE]':
                    arrivals.append(time.monotonic())
            assert len(arrivals) > 1 and arrivals[-1] - arrivals[0] > 0.1
            assert any(line.startswith('data: ') for line in lines)
            assert not any(line.startswith('event:') for line in lines)
        response = raw.post(base+'/chat/completions',json={'model':model+'-missing','messages':messages})
        assert response.is_client_error and response.json()['error']
        if port == 4000:
            names = list(response.headers)
            assert names.index('date') < names.index('x-litellm-call-id') < names.index('content-length') < names.index('content-type')
            assert int(response.headers['content-length']) == len(response.content)
        response = raw.get(base+'/unknown-route')
        assert response.status_code == 404
"#;

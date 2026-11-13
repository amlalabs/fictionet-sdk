#![cfg(feature = "tokio")]
//! The SSH transport dressed as Ubuntu 24.04's OpenSSH
//! (`fictionet_extras::ssh::Profile`), against independent clients over
//! real TCP: OpenSSH's `ssh`, paramiko, Go's `golang.org/x/crypto/ssh` and
//! libssh2.
//!
//! ```text
//! SSH_DIFF_PYTHON=/path/to/python-with-paramiko \
//!   cargo test --features tokio --test ssh_diff -- --nocapture
//! ```
//!
//! `ssh`, `go` and a C compiler with libssh2 must be on the path. Each
//! client says which algorithms it runs; for every one the server offers,
//! the client is made to offer it alone (a MAC under `aes128-ctr`, which
//! needs one), logs in with a password, runs a command and reads what the
//! server answered. The server checks the password it was given. Between
//! them the four clients use every algorithm the server offers. Each
//! client also asks for a terminal and a shell, as a person, or a bot
//! that wants to look like one, does.
//!
//! With `SSH_DIFF_NOBLE=HOST:PORT` naming a stock Ubuntu 24.04 server,
//! odd input (probe.rs) goes to it and to ours, and the two must answer
//! alike: version lines from scanners and brute-force clients, broken
//! packets, messages strict key exchange does not allow, and clients that
//! never authenticate. With `SSH_DIFF_NOBLE_KEY` naming a key its `ubuntu`
//! account takes, messages sent one at a time after the key exchange
//! (paramiko/script.py) must be answered alike too, before and after
//! authentication. When its `root` account takes the key as well, each
//! client's shell must show the same bytes from login to the first prompt
//! (login.rs).
//!
//! The server is a host of a world network; a port on 127.0.0.1 carries
//! each connection to a sandbox's connection to it, so every byte
//! crosses the world's network.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{Ipv4Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Arc, Mutex};

use fictionet::InterfaceExt;
use fictionet::stdlib::network::tcp;
use fictionet::stdlib::protocols::ssh::auth;
use fictionet::stdlib::services::ssh;
use fictionet::stdlib::world::net::{Net, Pools};
use fictionet::tokio::ConnectionTokioExt;
use fictionet_extras::ssh::moduli::OpenSshModuli;
use fictionet_extras::ssh::{HostKeySeeds, Profile};
use fictionet_test_support::sandbox;

#[path = "ssh_diff/login.rs"]
mod login;
#[path = "ssh_diff/probe.rs"]
mod probe;

/// The server's address in the world.
const SERVER: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 22);
/// The password the server takes, for any user.
const PASSWORD: &[u8] = b"secret";
/// The command each client runs; the server answers with it and a newline.
const COMMAND: &str = "echo hello";

/// The families an algorithm can be forced in.
const FAMILIES: [&str; 5] = ["kex", "hostkey", "cipher", "mac", "compression"];

/// Takes the password, and answers a command with its own bytes, run
/// alone or typed into a shell.
struct Server {
    /// The passwords the server was given.
    passwords: Arc<Mutex<Vec<Vec<u8>>>>,
    /// The method and algorithm of each public key signature it took.
    signed: Arc<Mutex<Vec<(String, String)>>>,
    /// The terminal type each shell was started with, if any.
    shells: Arc<Mutex<Vec<Option<String>>>>,
}

impl ssh::Handler for Server {
    type Session = Answered;
    fn authenticate(
        &self,
        _: &ssh::Context<'_>,
        attempt: &ssh::AuthAttempt<'_>,
    ) -> ssh::AuthDecision {
        match &attempt.request.method {
            auth::Method::Password { password, .. } => {
                self.passwords.lock().unwrap().push(password.clone());
                if password == PASSWORD && attempt.service_available {
                    return ssh::AuthDecision::Accept;
                }
            }
            // A probe is answered PK_OK; a signature must verify. A
            // request for another service fails.
            auth::Method::PublicKey {
                algorithm,
                signature,
                ..
            } if attempt.service_available
                && (signature.is_none() || attempt.signature_verified) =>
            {
                if signature.is_some() {
                    self.signed.lock().unwrap().push((
                        String::from_utf8_lossy(attempt.request.method.name()).into_owned(),
                        algorithm.clone(),
                    ));
                }
                return ssh::AuthDecision::Accept;
            }
            _ => {}
        }
        ssh::AuthDecision::Reject {
            methods: vec![ssh::AuthMethod::PublicKey, ssh::AuthMethod::Password],
            partial_success: false,
            delay: std::time::Duration::ZERO,
        }
    }
    fn open(
        &self,
        _: &ssh::Context<'_>,
        request: &ssh::SessionRequest,
        output: &mut ssh::Output,
    ) -> Option<Answered> {
        match &request.program {
            ssh::Program::Exec(command) => {
                output.write(command).ok()?;
                output.write(b"\n").ok()?;
                output.exit(0);
                Some(Answered::Done)
            }
            ssh::Program::Shell => {
                self.shells
                    .lock()
                    .unwrap()
                    .push(request.pty.as_ref().map(|pty| pty.terminal.clone()));
                Some(Answered::Typing(Vec::new()))
            }
            ssh::Program::Subsystem(_) => None,
        }
    }
}

/// A command answered, or a shell's line being typed.
enum Answered {
    Done,
    Typing(Vec<u8>),
}
impl ssh::Session for Answered {
    /// A shell answers its first line with the line, and exits.
    fn input(&mut self, _: &ssh::Context<'_>, bytes: &[u8], output: &mut ssh::Output) {
        let Answered::Typing(line) = self else {
            return;
        };
        line.extend_from_slice(bytes);
        if let Some(end) = line.iter().position(|&b| b == b'\n' || b == b'\r') {
            let _ = output.write(&line[..end]);
            let _ = output.write(b"\n");
            output.exit(0);
            *self = Answered::Done;
        }
    }
}

/// A world serving the SSH server, reached from a local port.
struct World {
    port: u16,
    offered: BTreeMap<&'static str, Vec<String>>,
    passwords: Arc<Mutex<Vec<Vec<u8>>>>,
    signed: Arc<Mutex<Vec<(String, String)>>>,
    shells: Arc<Mutex<Vec<Option<String>>>>,
    stop: Option<fictionet::End>,
    thread: Option<std::thread::JoinHandle<fictionet::Result>>,
}

/// The server Ubuntu 24.04's profile configures.
fn ubuntu() -> ssh::Config {
    let profile = Profile::ubuntu_24_04();
    let seeds = HostKeySeeds {
        rsa: [1; 32],
        ecdsa: [2; 32],
        ed25519: [3; 32],
    };
    let keys = Arc::new(profile.host_keys(&seeds).unwrap());
    profile.server_config(keys, Arc::new(OpenSshModuli::ubuntu_24_04()))
}

impl World {
    fn start() -> World {
        World::serving(ubuntu())
    }

    fn serving(config: ssh::Config) -> World {
        let proposal = config.proposal.clone().unwrap();
        let offered = BTreeMap::from([
            ("kex", proposal.kex_algorithms.clone()),
            ("hostkey", proposal.server_host_key_algorithms.clone()),
            ("cipher", proposal.encryption_client_to_server.clone()),
            ("mac", proposal.mac_client_to_server.clone()),
            ("compression", proposal.compression_client_to_server.clone()),
        ]);
        let passwords = Arc::new(Mutex::new(Vec::new()));
        let signed = Arc::new(Mutex::new(Vec::new()));
        let shells = Arc::new(Mutex::new(Vec::new()));
        let server = ssh::Server {
            config: Arc::new(config),
            handler: Arc::new(Server {
                passwords: passwords.clone(),
                signed: signed.clone(),
                shells: shells.clone(),
            }),
            limits: Default::default(),
            budget: None,
            backlog: None,
        };
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let (stop, stopped) = fictionet::pair();
        let thread = std::thread::spawn(move || serve(server, listener, stopped));
        World {
            port,
            offered,
            passwords,
            signed,
            shells,
            stop: Some(stop),
            thread: Some(thread),
        }
    }
}

impl Drop for World {
    fn drop(&mut self) {
        drop(self.stop.take());
        if let Some(thread) = self.thread.take() {
            let result = thread.join().unwrap();
            if !std::thread::panicking() {
                result.unwrap();
            }
        }
    }
}

fn serve<H: ssh::Handler>(
    server: ssh::Server<H>,
    listener: std::net::TcpListener,
    mut stopped: fictionet::End,
) -> fictionet::Result {
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()?;
    runtime.block_on(fictionet::run(
        fictionet::Seed::from_u64(22),
        move |fcx| async move {
            let (attacher, attachments) = fictionet::attachments();
            Net::new(Pools::NONE)
                .ipv4_only()
                .host("server", move |h| h.at(SERVER).port_server(22, server))
                .start(&fcx, attachments)?;
            let machine =
                sandbox::machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
            bridge(&fcx, listener, machine.tcp.clone())?;
            let _ = stopped.recv(&fcx).await;
            fcx.cancel();
            Ok(())
        },
    ))
}

/// Copies each connection to `listener` to and from a new connection
/// from the sandbox to the server.
fn bridge(
    fcx: &fictionet::Cx,
    listener: std::net::TcpListener,
    tcp: tcp::Endpoint,
) -> fictionet::Result {
    listener.set_nonblocking(true)?;
    let listener = tokio::net::TcpListener::from_std(listener)?;
    fcx.spawn(move |fcx| async move {
        while let Ok(accepted) = fcx.race(None, listener.accept()).await {
            let (mut outside, _) = accepted?;
            let tcp = tcp.clone();
            fcx.spawn(move |fcx| async move {
                if let Ok(conn) = tcp.connect(&fcx, SocketAddr::new(SERVER.into(), 22)).await {
                    let mut world = conn.into_tokio(&fcx);
                    let _ = tokio::io::copy_bidirectional(&mut outside, &mut world).await;
                }
                Ok(())
            });
        }
        Ok(())
    });
    Ok(())
}

/// A client: how to make it list what it runs, and how to run it with one
/// algorithm forced.
trait Client {
    fn name(&self) -> &'static str;
    /// Each family's algorithms the client runs.
    fn supported(&self) -> BTreeMap<String, BTreeSet<String>>;
    fn run(&self, port: u16, family: &str, algorithm: &str) -> Output;
    /// Logs in, asks for a terminal, starts a shell, types the command
    /// into it and prints what came back.
    fn shell(&self, port: u16) -> Output;
}

/// A client that lists and runs as `program list`, `program PORT FAMILY
/// NAME` and `program PORT shell`, as the three in tests/ssh_diff/ do.
struct Program {
    name: &'static str,
    command: Vec<PathBuf>,
}

impl Client for Program {
    fn name(&self) -> &'static str {
        self.name
    }
    fn supported(&self) -> BTreeMap<String, BTreeSet<String>> {
        let listed = checked(self.command().arg("list"));
        let mut families: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for line in String::from_utf8(listed.stdout).unwrap().lines() {
            let (family, name) = line.split_once(' ').unwrap();
            families
                .entry(family.to_owned())
                .or_default()
                .insert(name.to_owned());
        }
        families
    }
    fn run(&self, port: u16, family: &str, algorithm: &str) -> Output {
        self.command()
            .args([&port.to_string(), family, algorithm])
            .output()
            .unwrap()
    }
    fn shell(&self, port: u16) -> Output {
        self.command()
            .args([&port.to_string(), "shell"])
            .output()
            .unwrap()
    }
}

impl Program {
    fn command(&self) -> Command {
        let mut command = Command::new(&self.command[0]);
        command.args(&self.command[1..]);
        command
    }
}

/// OpenSSH's `ssh`, which lists with `-Q` and takes its password from an
/// askpass program.
struct OpenSsh {
    askpass: PathBuf,
}

impl Client for OpenSsh {
    fn name(&self) -> &'static str {
        "OpenSSH"
    }
    fn supported(&self) -> BTreeMap<String, BTreeSet<String>> {
        let query = |what: &str| -> BTreeSet<String> {
            let listed = checked(Command::new("ssh").args(["-Q", what]));
            String::from_utf8(listed.stdout)
                .unwrap()
                .lines()
                .map(str::to_owned)
                .collect()
        };
        BTreeMap::from([
            ("kex".to_owned(), query("kex")),
            ("hostkey".to_owned(), query("HostKeyAlgorithms")),
            ("cipher".to_owned(), query("cipher")),
            ("mac".to_owned(), query("mac")),
            ("compression".to_owned(), query("compression")),
        ])
    }
    fn run(&self, port: u16, family: &str, algorithm: &str) -> Output {
        let mut command = Command::new("ssh");
        command
            .args(["-F", "/dev/null", "-T", "-p", &port.to_string()])
            .args(["-o", "StrictHostKeyChecking=no"])
            .args(["-o", "UserKnownHostsFile=/dev/null"])
            .args(["-o", "PreferredAuthentications=password"])
            .args(["-o", "NumberOfPasswordPrompts=1"])
            .args(["-o", "ConnectTimeout=60"])
            .env("SSH_ASKPASS", &self.askpass)
            .env("SSH_ASKPASS_REQUIRE", "force")
            .stdin(std::process::Stdio::null());
        let forced = match family {
            "kex" => vec![format!("KexAlgorithms={algorithm}")],
            "hostkey" => vec![format!("HostKeyAlgorithms={algorithm}")],
            "cipher" => vec![format!("Ciphers={algorithm}")],
            "mac" => vec!["Ciphers=aes128-ctr".to_owned(), format!("MACs={algorithm}")],
            "compression" => vec![format!(
                "Compression={}",
                if algorithm == "none" { "no" } else { "yes" }
            )],
            _ => unreachable!("a family"),
        };
        for option in forced {
            command.args(["-o", &option]);
        }
        command
            .arg("guest@127.0.0.1")
            .arg(COMMAND)
            .output()
            .unwrap()
    }
    fn shell(&self, port: u16) -> Output {
        use std::io::Write;
        let mut child = Command::new("ssh")
            .args(["-F", "/dev/null", "-tt", "-p", &port.to_string()])
            .args(["-o", "StrictHostKeyChecking=no"])
            .args(["-o", "UserKnownHostsFile=/dev/null"])
            .args(["-o", "PreferredAuthentications=password"])
            .args(["-o", "NumberOfPasswordPrompts=1"])
            .args(["-o", "LogLevel=error"])
            .env("SSH_ASKPASS", &self.askpass)
            .env("SSH_ASKPASS_REQUIRE", "force")
            .arg("guest@127.0.0.1")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(format!("{COMMAND}\n").as_bytes()).unwrap();
        drop(stdin);
        child.wait_with_output().unwrap()
    }
}

/// Runs `command`, failing on a bad exit.
fn checked(command: &mut Command) -> Output {
    let out = command
        .output()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(
        out.status.success(),
        "{command:?} exited with {}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

/// A directory of this test's own, for built clients.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("ssh_diff")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ssh_diff")
}

/// Every algorithm the server offers that `client` runs, each forced in
/// turn: the client must log in and read the command's answer. Returns
/// what was exercised.
fn exercise(world: &World, client: &dyn Client) -> BTreeSet<(String, String)> {
    let supported = client.supported();
    let mut exercised = BTreeSet::new();
    let mut failures = Vec::new();
    for family in FAMILIES {
        for algorithm in &world.offered[family] {
            if !supported
                .get(family)
                .is_some_and(|names| names.contains(algorithm))
            {
                continue;
            }
            let before = world.passwords.lock().unwrap().len();
            let out = client.run(world.port, family, algorithm);
            let answered = String::from_utf8_lossy(&out.stdout);
            let passwords = world.passwords.lock().unwrap()[before..].to_vec();
            if out.status.success()
                && answered == format!("{COMMAND}\n")
                && passwords == [PASSWORD.to_vec()]
            {
                exercised.insert((family.to_owned(), algorithm.clone()));
            } else {
                failures.push(format!(
                    "{} with {family} {algorithm}: {}, printed {answered:?}, passwords {passwords:?}: {}",
                    client.name(),
                    out.status,
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    eprintln!(
        "{}: {} algorithms: {exercised:?}",
        client.name(),
        exercised.len()
    );
    exercised
}

fn openssh() -> OpenSsh {
    let askpass = scratch("openssh").join("askpass");
    std::fs::write(&askpass, "#!/bin/sh\necho secret\n").unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&askpass, std::fs::Permissions::from_mode(0o700)).unwrap();
    OpenSsh { askpass }
}

/// A Python that has paramiko, as `SSH_DIFF_PYTHON` names it.
fn python() -> PathBuf {
    std::env::var_os("SSH_DIFF_PYTHON")
        .expect("SSH_DIFF_PYTHON names a Python that has paramiko")
        .into()
}

fn paramiko() -> Program {
    Program {
        name: "paramiko",
        command: vec![
            python(),
            PathBuf::from("-I"),
            fixtures().join("paramiko/client.py"),
        ],
    }
}

fn go() -> Program {
    let dir = scratch("go");
    let binary = dir.join("client");
    checked(
        Command::new("go")
            .args(["build", "-o"])
            .arg(&binary)
            .arg(".")
            .current_dir(fixtures().join("go"))
            .env("GOCACHE", dir.join("cache"))
            .env("GOFLAGS", "-mod=mod"),
    );
    Program {
        name: "Go x/crypto/ssh",
        command: vec![binary],
    }
}

fn libssh2() -> Program {
    let binary = scratch("libssh2").join("client");
    checked(
        Command::new("cc")
            .args(["-O1", "-Wall", "-o"])
            .arg(&binary)
            .arg(fixtures().join("libssh2/client.c"))
            .arg("-lssh2"),
    );
    Program {
        name: "libssh2",
        command: vec![binary],
    }
}

fn clients() -> Vec<Box<dyn Client>> {
    vec![
        Box::new(openssh()),
        Box::new(paramiko()),
        Box::new(go()),
        Box::new(libssh2()),
    ]
}

#[test]
fn every_offered_algorithm_works_with_some_real_client() {
    let world = World::start();
    let mut exercised = BTreeSet::new();
    for client in &clients() {
        let these = exercise(&world, client.as_ref());
        assert!(!these.is_empty(), "{} ran nothing", client.name());
        exercised.extend(these);
    }
    let markers = ["ext-info-s", "kex-strict-s-v00@openssh.com"];
    let missed: Vec<_> = FAMILIES
        .iter()
        .flat_map(|family| {
            world.offered[family]
                .iter()
                .filter(|name| !markers.contains(&name.as_str()))
                .map(move |name| (family.to_string(), name.clone()))
        })
        .filter(|pair| !exercised.contains(pair))
        .collect();
    assert!(missed.is_empty(), "offered but never used: {missed:?}");
}

/// OpenSSH logs in with each kind of user key: it signs with the host-bound
/// method the server's EXT_INFO offers, over the host key of the exchange,
/// and the server verifies each signature.
#[test]
fn openssh_user_keys_sign_bound_to_the_host_key() {
    let world = World::start();
    let dir = scratch("keys");
    for (kind, bits, algorithm) in [
        ("ed25519", None, "ssh-ed25519"),
        ("ecdsa", Some("256"), "ecdsa-sha2-nistp256"),
        ("ecdsa", Some("384"), "ecdsa-sha2-nistp384"),
        ("ecdsa", Some("521"), "ecdsa-sha2-nistp521"),
        ("rsa", Some("3072"), "rsa-sha2-512"),
    ] {
        let key = dir.join(format!("{kind}{}", bits.unwrap_or("")));
        let _ = std::fs::remove_file(&key);
        let _ = std::fs::remove_file(key.with_extension("pub"));
        let mut keygen = Command::new("ssh-keygen");
        keygen.args(["-q", "-N", "", "-t", kind, "-f"]).arg(&key);
        if let Some(bits) = bits {
            keygen.args(["-b", bits]);
        }
        checked(&mut keygen);
        let before = world.signed.lock().unwrap().len();
        let out = checked(
            Command::new("ssh")
                .args(["-F", "/dev/null", "-T", "-p", &world.port.to_string()])
                .args(["-o", "StrictHostKeyChecking=no"])
                .args(["-o", "UserKnownHostsFile=/dev/null"])
                .args(["-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes"])
                .args(["-o", "PreferredAuthentications=publickey"])
                .arg("-i")
                .arg(&key)
                .arg("guest@127.0.0.1")
                .arg(COMMAND)
                .stdin(std::process::Stdio::null()),
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), format!("{COMMAND}\n"));
        assert_eq!(
            world.signed.lock().unwrap()[before..],
            [(auth::HOSTBOUND.to_owned(), algorithm.to_owned())],
            "{kind} {bits:?}"
        );
    }
}

/// Each client logs in, asks for a terminal, starts a shell and types the
/// command into it, and the server answers. paramiko's `get_pty` and
/// libssh2's `channel_request_pty` send no terminal modes at all, and Go
/// and OpenSSH send a list; the server takes each.
#[test]
fn every_client_reaches_a_shell_through_a_terminal() {
    let world = World::start();
    let mut failures = Vec::new();
    for client in clients() {
        let before = world.shells.lock().unwrap().len();
        let out = client.shell(world.port);
        let answered = String::from_utf8_lossy(&out.stdout);
        let shells = world.shells.lock().unwrap()[before..].to_vec();
        if !(out.status.success()
            && answered.trim_end_matches(['\r', '\n']) == COMMAND
            && shells.len() == 1
            && shells[0].is_some())
        {
            failures.push(format!(
                "{}: {}, printed {answered:?}, shells {shells:?}: {}",
                client.name(),
                out.status,
                String::from_utf8_lossy(&out.stderr).trim()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// paramiko asks for the `ssh-userauth` service again before every
/// method it tries. A client that tries "none" and then one password
/// after another on one connection, as brute-force bots built on it do,
/// is granted the service each time, and every password reaches the
/// server.
#[test]
fn paramiko_tries_none_then_passwords_on_one_connection() {
    let world = World::start();
    let out = paramiko()
        .command()
        .args([&world.port.to_string(), "retry", "wrong-1", "wrong-2"])
        .arg(std::str::from_utf8(PASSWORD).unwrap())
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), format!("{COMMAND}\n"));
    assert_eq!(
        *world.passwords.lock().unwrap(),
        [b"wrong-1".to_vec(), b"wrong-2".to_vec(), PASSWORD.to_vec()]
    );
}

/// The Noble server, as `SSH_DIFF_NOBLE` names it.
fn noble() -> String {
    std::env::var("SSH_DIFF_NOBLE").expect("SSH_DIFF_NOBLE names a stock Ubuntu 24.04 server")
}

/// What each probe brings back from the two servers, where they differ.
fn differences(probes: &[probe::Probe], theirs: &str, ours: &str) -> Vec<String> {
    probes
        .iter()
        .filter_map(|probe| {
            let (theirs, ours) = (probe.run(theirs), probe.run(ours));
            (theirs != ours)
                .then(|| format!("{}:\n  Noble: {theirs:?}\n  ours:  {ours:?}", probe.name))
        })
        .collect()
}

/// Odd input is answered as the Noble server answers it: the same lines,
/// the same packets, the same DISCONNECT text, and the connection closed
/// or left open alike.
#[test]
fn odd_input_is_answered_as_the_noble_server_answers_it() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let differences = differences(&probe::probes(), &noble, &ours);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// A deliberately wrong part is caught: the same server with the core's
/// own version rules and farewells (RFC 4253's, and a DISCONNECT for
/// each fault) answers the probes differently.
#[test]
fn a_server_without_the_persona_is_told_apart() {
    let noble = noble();
    let mut config = ubuntu();
    config.version_rules = Arc::new(fictionet::stdlib::protocols::ssh::Rfc4253);
    config.farewells = Arc::new(ssh::Plain);
    let world = World::serving(config);
    let ours = format!("127.0.0.1:{}", world.port);
    assert!(!differences(&probe::probes(), &noble, &ours).is_empty());
}

/// A client that never authenticates is dropped when the login grace
/// time runs out as the Noble server drops it: without a word, whether
/// or not it sent a version line. The probes take over two minutes, run
/// side by side.
#[test]
fn a_silent_client_is_dropped_as_the_noble_server_drops_it() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let probes = probe::silent();
    let answers: Vec<_> = std::thread::scope(|s| {
        let runs: Vec<_> = probes
            .iter()
            .map(|probe| (s.spawn(|| probe.run(&noble)), s.spawn(|| probe.run(&ours))))
            .collect();
        runs.into_iter()
            .map(|(theirs, ours)| (theirs.join().unwrap(), ours.join().unwrap()))
            .collect()
    });
    for (probe, (theirs, ours)) in probes.iter().zip(answers) {
        assert!(
            theirs.closed,
            "{}: the Noble server kept the connection",
            probe.name
        );
        assert_eq!(ours, theirs, "{}", probe.name);
    }
}

/// An Ed25519 private key the Noble server's `ubuntu` account takes, as
/// `SSH_DIFF_NOBLE_KEY` names it. Ours takes any key whose signature
/// verifies.
fn noble_key() -> PathBuf {
    std::env::var_os("SSH_DIFF_NOBLE_KEY")
        .expect("SSH_DIFF_NOBLE_KEY names a key the Noble server's ubuntu account takes")
        .into()
}

/// What `paramiko/script.py` prints for `steps` against `address`.
fn script(address: &str, steps: &[&str]) -> String {
    let out = checked(
        Command::new(python())
            .arg("-I")
            .arg(fixtures().join("paramiko/script.py"))
            .arg(address)
            .args(steps),
    );
    String::from_utf8(out.stdout).unwrap()
}

/// Each script run against the Noble server and against `ours`, where
/// they print something different.
fn script_differences(noble: &str, ours: &str, scripts: &[&[&str]]) -> Vec<String> {
    scripts
        .iter()
        .filter_map(|steps| {
            let (theirs, ours) = (script(noble, steps), script(ours, steps));
            (theirs != ours).then(|| format!("{steps:?}:\nNoble:\n{theirs}ours:\n{ours}"))
        })
        .collect()
}

/// Messages sent one at a time after the key exchange
/// (`paramiko/script.py`) are answered as the Noble server answers them:
/// `ssh-userauth` asked for again and again before authentication, around
/// failed attempts and the client's EXT_INFO, and once more after success.
#[test]
fn services_asked_for_again_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let scripts: [&[&str]; 4] = [
        &[
            service,
            service,
            "none:ubuntu",
            service,
            "password:ubuntu:wrong",
            service,
        ],
        // The second EXT_INFO goes with the first authentication request,
        // not with each SERVICE_ACCEPT.
        &[
            "ext-info-in-auth",
            service,
            service,
            "none:ubuntu",
            service,
            "none:ubuntu",
        ],
        // A client EXT_INFO after a SERVICE_REQUEST is not taken.
        &[service, "ext-info-in-auth", "none:ubuntu", service],
        &[service, &login, service],
    ];
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// Requests a client makes out of turn are answered as the Noble server
/// answers them: a service other than `ssh-userauth`, by any name,
/// however long, in bytes that are not UTF-8 or with a NUL in it; an
/// authentication request before `ssh-userauth` was granted; and answers
/// to a challenge never put, or the end of a GSS-API exchange never
/// begun (message 63), before any authentication request, after one, and
/// after success. So are authentication requests after success, whole or
/// bare, message 255 before any authentication request, after one and
/// after success, and messages 194 and 254, which OpenSSH has no use for.
#[test]
fn requests_out_of_turn_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let long = format!("service-bytes:{}", "61".repeat(1100));
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let scripts: [&[&str]; 21] = [
        &["service:ssh-connection"],
        &["service:"],
        &["service:x-unknown@example.com"],
        &[&long],
        &["service-bytes:ff6162"],
        &["service-bytes:610062"],
        &[service, "service:ssh-connection"],
        &["none:ubuntu", service, "none:ubuntu"],
        &["info-response", service, "info-response", "none:ubuntu"],
        &["bare:63", service, "bare:63", "none:ubuntu"],
        &[service, "none:ubuntu", "info-response", "none:ubuntu"],
        &[service, "password:ubuntu:wrong", "info-response"],
        &[service, "none:ubuntu", "bare:63", "none:ubuntu"],
        &[service, "none:ubuntu", "bare:60", "bare:62", "none:ubuntu"],
        &[service, &login, "info-response", "bare:63"],
        &[service, "none:ubuntu", &login, "info-response"],
        &[
            service,
            &login,
            "none:ubuntu",
            "password:ubuntu:wrong",
            "bare:50",
        ],
        &["bare:255"],
        &[service, "none:ubuntu", "bare:255"],
        &[service, &login, "bare:255"],
        &[
            service,
            "bare:194",
            "bare:254",
            "none:ubuntu",
            "bare:254",
            &login,
            "bare:194",
            "bare:254",
        ],
    ];
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// The key blobs a client names in `hostkeys-prove-00@openssh.com` are
/// read as the Noble server reads them, each written another way
/// (`ENCODINGS` in paramiko/script.py): the same keys are proved, with
/// signatures over the key as announced, and the same are refused. The
/// Noble server takes an RSA key named by a signature's name or its short
/// name in any case, a name ending in one NUL, and bignums with leading
/// zeros up to 2049 bytes; an Ed25519 key by its short name in either
/// case; an ECDSA curve name ending in NUL. It refuses two NULs, 2050
/// bytes, a negative modulus, a short Ed25519 key, ECDSA's short name and
/// a compressed point.
#[test]
fn host_key_blobs_are_read_as_the_noble_server_reads_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let encodings = [
        "rsa-sha2-256",
        "rsa-short-name",
        "rsa-nul",
        "rsa-two-nuls",
        "rsa-zeros",
        "rsa-zeros-2049",
        "rsa-zeros-2050",
        "rsa-negative",
        "ed25519-short-name",
        "ed25519-lower-case",
        "ed25519-short",
        "ecdsa-short-name",
        "ecdsa-curve-nul",
        "ecdsa-compressed",
    ]
    .map(|encoding| format!("prove-as:{encoding}"));
    let mut steps = vec!["service:ssh-userauth", &login];
    steps.extend(encodings.iter().map(String::as_str));
    let proved = script(&noble, &steps);
    assert_eq!(
        proved.matches(", True]]").count(),
        8,
        "the Noble server proved other keys than it did on 2026-11-12:\n{proved}"
    );
    let differences = script_differences(&noble, &ours, &[&steps]);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// Once a client has authenticated, the server proves it holds the host
/// keys the client names (`hostkeys-prove-00@openssh.com`) as the Noble
/// server proves them: the same signature for each key, each one
/// checked, and the same refusals for a key it does not hold, data that
/// is not keys, a request before authentication and one wanting no
/// reply. An RSA key signs with SHA-1 for a client that names no SHA-2
/// RSA signature.
#[test]
fn host_key_proofs_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let ed25519 = "host-keys:ssh-ed25519";
    let ecdsa = "host-keys:ecdsa-sha2-nistp256";
    let scripts: [&[&str]; 13] = [
        &[service, &login, "prove:1:all"],
        &[service, &login, "prove:0:all"],
        &[service, &login, "prove:1:rsa"],
        &[service, &login, "prove:1:padded"],
        &[service, &login, "prove:1:broken"],
        &[service, &login, "prove:1:trailing"],
        &[service, &login, "prove:1:none"],
        &[service, "prove:1:none"],
        &["client:SSH-2.0-TTSSH/2.72", service, &login, "prove:1:none"],
        &[ed25519, service, &login, "prove:1:rsa"],
        &[ed25519, service, &login, "prove:1:all"],
        &[ecdsa, service, &login, "prove:1:all"],
        &["host-keys:rsa-sha2-256", service, &login, "prove:1:all"],
    ];
    let proved = script(&noble, scripts[10]);
    assert!(
        proved.contains("['ssh-rsa', True]"),
        "the Noble server made no SHA-1 RSA proof:\n{proved}"
    );
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// A proof longer than the payload RFC 4253 has every peer read, as a
/// client asks for that names one host key hundreds of times, is sent as
/// the Noble server sends it: one REQUEST_SUCCESS with every signature,
/// each checked, compressed with `zlib@openssh.com` or not, and the
/// connection goes on. A request for 1000 keys is longer than RFC 4253's
/// 35000-byte packet, and is read as OpenSSH reads packets of up to 256
/// KiB, as is an IGNORE of 40000 bytes. One of 262200 bytes, past 256
/// KiB, ends the connection.
#[test]
fn long_host_key_proofs_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let zlib = "compression:zlib";
    let scripts: [&[&str]; 9] = [
        &[service, &login, "prove-many:400:ssh-ed25519"],
        &[service, &login, "prove-many:1000:ssh-ed25519", "bare:254"],
        &[
            zlib,
            service,
            &login,
            "prove-many:400:ssh-ed25519",
            "bare:254",
        ],
        &[
            zlib,
            service,
            &login,
            "prove-many:1000:ssh-ed25519",
            "prove:1:all",
        ],
        &["ignore:40000", "bare:254"],
        &[service, "ignore:40000", "none:ubuntu"],
        &[service, &login, "ignore:262000", "bare:254"],
        &[zlib, service, &login, "ignore:262000", "bare:254"],
        &[service, "ignore:262200", "bare:254"],
    ];
    let proved = script(&noble, scripts[0]);
    assert_eq!(
        proved.matches("['ssh-ed25519', True]").count(),
        400,
        "the Noble server did not prove every key:\n{proved}"
    );
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// A `hex:` step (paramiko/script.py) carrying a USERAUTH_REQUEST from
/// the user name `user`, any bytes, for `ssh-connection` by `method`,
/// with none of the method's own fields after it.
fn request_without_fields(user: &[u8], method: &str) -> String {
    request_hex([user, b"ssh-connection", method.as_bytes()], &[])
}

/// A `hex:` step (paramiko/script.py) carrying a USERAUTH_REQUEST whose
/// user, service and method are the strings `head`, any bytes, followed
/// by the bytes `rest`.
fn request_hex(head: [&[u8]; 3], rest: &[u8]) -> String {
    let mut payload = vec![50];
    for field in head {
        payload.extend_from_slice(&(field.len() as u32).to_be_bytes());
        payload.extend_from_slice(field);
    }
    payload.extend_from_slice(rest);
    let hex: String = payload.iter().map(|byte| format!("{byte:02x}")).collect();
    format!("hex:{hex}")
}

/// A field of a message built for a `hex:` step.
enum Field<'a> {
    /// A `string`.
    S(&'a [u8]),
    /// A `uint32`.
    U(u32),
    /// A `byte`.
    B(u8),
}

/// The hex of a payload: message `number`, then `fields`.
fn payload_hex(number: u8, fields: &[Field<'_>]) -> String {
    hex(&[vec![number], encoded(fields)].concat())
}

/// `fields`, one after another.
fn encoded(fields: &[Field<'_>]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for field in fields {
        match field {
            Field::S(string) => {
                bytes.extend_from_slice(&(string.len() as u32).to_be_bytes());
                bytes.extend_from_slice(string);
            }
            Field::U(value) => bytes.extend_from_slice(&value.to_be_bytes()),
            Field::B(byte) => bytes.push(*byte),
        }
    }
    bytes
}

/// The hex of `bytes`.
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Failed authentication requests are counted as the Noble server counts
/// them (`userauth_finish` in auth2.c): the first `none` is free, and a
/// later `none`, a method it does not run and an unknown one each count.
/// The failure that reaches `MaxAuthTries` (6) is answered with
/// DISCONNECT 2 "Too many authentication failures" and no
/// USERAUTH_FAILURE (`auth_maxtries_exceeded`); one short of it leaves
/// the connection open, which message 254's UNIMPLEMENTED shows.
#[test]
fn failures_up_to_the_limit_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let none = "none:ubuntu";
    let interactive = request_without_fields(b"ubuntu", "keyboard-interactive");
    let unknown = request_without_fields(b"ubuntu", "foo");
    let seven_none = [&[service][..], &[none; 7], &["bare:254"]].concat();
    let six_none = [&[service][..], &[none; 6], &["bare:254"]].concat();
    let six_interactive = [&[service][..], &[interactive.as_str(); 6], &["bare:254"]].concat();
    let five_interactive = [&[service][..], &[interactive.as_str(); 5], &["bare:254"]].concat();
    let six_unknown = [&[service][..], &[unknown.as_str(); 6], &["bare:254"]].concat();
    let scripts: [&[&str]; 5] = [
        &seven_none,
        &six_none,
        &six_interactive,
        &five_interactive,
        &six_unknown,
    ];
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// A `publickey` request is read as the Noble server reads it
/// (`userauth_pubkey` in auth2-pubkey.c): the algorithm as a C string,
/// and a request whose algorithm the server does not take, or whose key
/// is not a key of it, failed with what follows the key never read. A
/// signature is checked over the user, service and algorithm as read, so
/// a NUL at the end of one is not part of what was signed, and over the
/// byte that says a signature follows as sent. A host-bound request
/// naming another host key closes the connection whatever its algorithm,
/// as the host key is read and checked first, and a P-256 key whose
/// point is not on the curve is no key. Each script
/// ends with message 254, whose UNIMPLEMENTED shows the connection still
/// open, or no answer, when it closed.
#[test]
fn public_keys_are_read_as_the_noble_server_reads_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let key = noble_key();
    let key = key.display();
    let head = |algorithm: &[u8], signed: u8| {
        payload_hex(
            50,
            &[
                Field::S(b"ubuntu"),
                Field::S(b"ssh-connection"),
                Field::S(b"publickey"),
                Field::B(signed),
                Field::S(algorithm),
            ],
        )
    };
    let with_key = |algorithm: &[u8], signed: u8, after: &[u8]| {
        format!("with-key:{}:{key}:{}", head(algorithm, signed), hex(after))
    };
    let junk = |algorithm: &[u8], signed: u8, after: &[u8]| {
        format!(
            "hex:{}{}",
            head(algorithm, signed),
            payload_hex(0, &[Field::S(b"junk")])[2..].to_owned() + &hex(after)
        )
    };
    let signed = |sent: &[&[u8]], over: &[&[u8]]| {
        let fields = |parts: &[&[u8]]| {
            parts
                .iter()
                .map(|part| hex(part))
                .collect::<Vec<_>>()
                .join(",")
        };
        format!("signed:{}:{}:{key}", fields(sent), fields(over))
    };
    // A host-bound probe for `algorithm`, with the key file's key, naming
    // `host_key`.
    let bound = |algorithm: &[u8], host_key: &[u8]| {
        let head = payload_hex(
            50,
            &[
                Field::S(b"ubuntu"),
                Field::S(b"ssh-connection"),
                Field::S(b"publickey-hostbound-v00@openssh.com"),
                Field::B(0),
                Field::S(algorithm),
            ],
        );
        format!(
            "with-key:{head}:{key}:{}",
            hex(&encoded(&[Field::S(host_key)]))
        )
    };
    // A probe of a P-256 key whose point is (0, 0), not on the curve,
    // with `after` after it.
    let origin = [&[4][..], &[0; 64]].concat();
    let off_curve = |after: &[u8]| {
        let blob = encoded(&[
            Field::S(b"ecdsa-sha2-nistp256"),
            Field::S(b"nistp256"),
            Field::S(&origin),
        ]);
        format!(
            "hex:{}{}{}",
            head(b"ecdsa-sha2-nistp256", 0),
            hex(&encoded(&[Field::S(&blob)])),
            hex(after)
        )
    };
    let (user, user0) = (b"ubuntu".as_slice(), b"ubuntu\0".as_slice());
    let (conn, conn0) = (b"ssh-connection".as_slice(), b"ssh-connection\0".as_slice());
    let (alg, alg0) = (b"ssh-ed25519".as_slice(), b"ssh-ed25519\0".as_slice());
    let probes = [
        with_key(alg, 0, &[]),
        with_key(alg0, 0, &[]),
        with_key(b"foo bar", 0, &[]),
        with_key(&[b'a'; 80], 0, &[]),
        with_key(&[0xff], 0, &[]),
        with_key(b"", 0, &[]),
        with_key(b"ssh\0ed25519", 0, &[]),
        with_key(b"foo", 1, &[]),
        with_key(b"foo", 0, b"xyz"),
        with_key(b"ssh-rsa", 1, &[]),
        with_key(b"rsa-sha2-256", 0, b"xyz"),
        with_key(alg, 0, b"xyz"),
        junk(alg, 0, b"xyz"),
        junk(alg, 1, &[]),
        signed(&[user, conn, alg], &[user, conn, alg]),
        signed(&[user0, conn, alg], &[user0, conn, alg]),
        signed(&[user0, conn, alg], &[user, conn, alg]),
        signed(&[user, conn0, alg], &[user, conn0, alg]),
        signed(&[user, conn0, alg], &[user, conn, alg]),
        signed(&[user, conn, alg0], &[user, conn, alg0]),
        signed(&[user, conn, alg0], &[user, conn, alg]),
        signed(&[user, conn, alg, &[2]], &[user, conn, alg, &[2]]),
        signed(&[user, conn, alg, &[2]], &[user, conn, alg]),
        bound(b"foo", b"junk"),
        bound(b"ssh-rsa", b"junk"),
        off_curve(&[]),
        off_curve(b"xyz"),
    ];
    let scripts: Vec<[&str; 3]> = probes
        .iter()
        .map(|probe| [service, probe.as_str(), "bare:254"])
        .collect();
    let scripts: Vec<&[&str]> = scripts.iter().map(|script| &script[..]).collect();
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// Key and signature blobs are read as the Noble server reads them
/// (`sshkey_from_blob` and the key types' verifiers in sshkey.c): a user
/// key whose type is named `ED25519`, `ed25519` or with a NUL at the end is
/// the key, a P-256 key whose x is small is no key, the host key a bound
/// request names is compared as a key, and a signature's algorithm is read
/// as a C string. A signature covers the user name the first request gave,
/// style and all, as `userauth_pubkey` signs over the first request's
/// user and style. Each script ends with message 254, whose UNIMPLEMENTED
/// shows the connection still open, or no answer, when it closed.
#[test]
fn public_key_blobs_are_read_as_the_noble_server_reads_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let key = noble_key();
    let key = key.display();
    let names: [&[u8]; 4] = [b"ssh-ed25519", b"ED25519", b"ed25519", b"ssh-ed25519\0"];
    let mut scripts: Vec<Vec<String>> = Vec::new();
    for name in names {
        for after in [&b""[..], b"x"] {
            scripts.push(vec![
                service.into(),
                format!("named-key:{}:{key}:{}", hex(name), hex(after)),
                "bare:254".into(),
            ]);
        }
        scripts.push(vec![
            "host-keys:ssh-ed25519".into(),
            service.into(),
            format!("bound-as:{}:{key}", hex(name)),
            "bare:254".into(),
        ]);
    }
    for name in [&b"ssh-ed25519"[..], b"ssh-ed25519\0"] {
        scripts.push(vec![
            service.into(),
            format!("sig-name:{}:{key}", hex(name)),
            "bare:254".into(),
        ]);
    }
    // A P-256 point on the curve whose x is 5.
    let small = [
        &[4][..],
        &[0; 31],
        &[5],
        &[
            0x45, 0x92, 0x43, 0xb9, 0xaa, 0x58, 0x18, 0x06, 0xfe, 0x91, 0x3b, 0xce, 0x99, 0x81,
            0x7a, 0xde, 0x11, 0xca, 0x50, 0x3c, 0x64, 0xd9, 0xa3, 0xc5, 0x33, 0x41, 0x5c, 0x08,
            0x32, 0x48, 0xfb, 0xcc,
        ],
    ]
    .concat();
    let blob = encoded(&[
        Field::S(b"ecdsa-sha2-nistp256"),
        Field::S(b"nistp256"),
        Field::S(&small),
    ]);
    for after in [&b""[..], b"x"] {
        let probe = payload_hex(
            50,
            &[
                Field::S(b"ubuntu"),
                Field::S(b"ssh-connection"),
                Field::S(b"publickey"),
                Field::B(0),
                Field::S(b"ecdsa-sha2-nistp256"),
                Field::S(&blob),
            ],
        );
        scripts.push(vec![
            service.into(),
            format!("hex:{probe}{}", hex(after)),
            "bare:254".into(),
        ]);
    }
    // The style the first request gave is the one signed over.
    let connection = b"ssh-connection".as_slice();
    let algorithm = b"ssh-ed25519".as_slice();
    let none = |user: &[u8]| request_hex([user, connection, b"none"], &[]);
    let signed = |sent: &[u8], over: &[u8]| {
        let fields = |user: &[u8]| [user, connection, algorithm].map(hex).join(",");
        format!("signed:{}:{}:{key}", fields(sent), fields(over))
    };
    for (first, sent, over) in [
        (&b"ubuntu"[..], &b"ubuntu"[..], &b"ubuntu"[..]),
        (b"ubuntu:a", b"ubuntu:b", b"ubuntu:b"),
        (b"ubuntu:a", b"ubuntu:b", b"ubuntu:a"),
        (b"ubuntu", b"ubuntu:b", b"ubuntu:b"),
        (b"ubuntu", b"ubuntu:b", b"ubuntu"),
    ] {
        scripts.push(vec![
            service.into(),
            none(first),
            signed(sent, over),
            "bare:254".into(),
        ]);
    }
    let scripts: Vec<Vec<&str>> = scripts
        .iter()
        .map(|script| script.iter().map(String::as_str).collect())
        .collect();
    let scripts: Vec<&[&str]> = scripts.iter().map(Vec::as_slice).collect();
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// After login, the names and text of connection messages are read as
/// the Noble server reads them, as C strings (serverloop.c, session.c):
/// a global request named with a space or 80 bytes long, wanting a reply,
/// gets REQUEST_FAILURE; a channel of a type with a space gets
/// OPEN_FAILURE, and one of type `session` with a NUL after it opens; a
/// terminal request for `xterm` with the byte 0xff after it, one named
/// `pty-req` with a NUL after it and one with 7000 modes each get
/// CHANNEL_SUCCESS; a command or an environment variable with a NUL inside
/// closes the connection. Each script ends with message 254, whose
/// UNIMPLEMENTED shows the connection still open, or no answer, when it
/// closed.
#[test]
fn connection_strings_are_read_as_the_noble_server_reads_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let step = |number, fields: &[Field<'_>]| format!("hex:{}", payload_hex(number, fields));
    let open = |kind: &[u8]| {
        step(
            90,
            &[
                Field::S(kind),
                Field::U(0),
                Field::U(1 << 20),
                Field::U(32768),
            ],
        )
    };
    let pty = |name: &[u8], terminal: &[u8], modes: &[u8]| {
        step(
            98,
            &[
                Field::U(0),
                Field::S(name),
                Field::B(1),
                Field::S(terminal),
                Field::U(80),
                Field::U(24),
                Field::U(0),
                Field::U(0),
                Field::S(modes),
            ],
        )
    };
    let many_modes = [[0x80, 0, 0, 0x96, 0].repeat(7000), vec![0]].concat();
    let session = open(b"session");
    let global = |name: &[u8]| step(80, &[Field::S(name), Field::B(1)]);
    let steps = [
        vec![global(b"foo bar")],
        vec![global(&[b'a'; 80])],
        vec![open(b"x y")],
        vec![open(b"session\0")],
        vec![session.clone(), pty(b"pty-req", b"xterm", &[0])],
        vec![session.clone(), pty(b"pty-req", b"xterm\xff", &[0])],
        vec![session.clone(), pty(b"pty-req\0", b"xterm", &[0])],
        vec![session.clone(), pty(b"pty-req", b"xterm", &many_modes)],
        vec![
            session.clone(),
            step(
                98,
                &[
                    Field::U(0),
                    Field::S(b"exec"),
                    Field::B(1),
                    Field::S(b"tru\0e"),
                ],
            ),
        ],
        vec![
            session.clone(),
            step(
                98,
                &[
                    Field::U(0),
                    Field::S(b"env"),
                    Field::B(1),
                    Field::S(b"LA\0NG"),
                    Field::S(b"C"),
                ],
            ),
        ],
    ];
    let scripts: Vec<Vec<&str>> = steps
        .iter()
        .map(|steps| {
            [service, login.as_str()]
                .into_iter()
                .chain(steps.iter().map(String::as_str))
                .chain(["bare:254"])
                .collect()
        })
        .collect();
    let scripts: Vec<&[&str]> = scripts.iter().map(Vec::as_slice).collect();
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// The service and method names of an authentication request are read
/// as the Noble server reads them (`sshpkt_get_cstring` in
/// `input_userauth_request`): any bytes, one NUL at the end dropped and
/// one elsewhere closing the connection. A service read so is compared
/// with the first request's as read, and named in the change's
/// DISCONNECT as read. A method the server does not run, such as
/// keyboard-interactive in Ubuntu's stock configuration, or `none` after
/// its first request, is failed with its fields never read. Each script
/// that should leave the connection open ends with message 254, whose
/// UNIMPLEMENTED shows it is.
#[test]
fn authentication_requests_are_read_as_the_noble_server_reads_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let connection = b"ssh-connection".as_slice();
    let request = |service: &[u8], method: &[u8], rest: &[u8]| {
        request_hex([b"ubuntu", service, method], rest)
    };
    let nul_service = request(b"ssh-connection\0", b"none", &[]);
    let nul_method = request(connection, b"none\0", &[]);
    let empty_method = request(connection, b"", &[]);
    let space = request(b"ssh connection", b"none", &[]);
    let latin1 = request(b"ssh-conn\xff", b"none", &[]);
    let nul_inside_service = request(b"ssh\0connection", b"none", &[]);
    let nul_inside_method = request(connection, b"no\0ne", &[]);
    let interactive = request(connection, b"keyboard-interactive", &[]);
    let interactive_odd = request(
        connection,
        b"keyboard-interactive",
        &[0, 0, 0, 0, 0, 0, 0, 1, 0xff],
    );
    let interactive_junk = request(connection, b"keyboard-interactive", b"xyz");
    let none_trailing = request(connection, b"none", &[0]);
    let scripts: [&[&str]; 16] = [
        &[service, &nul_service, "bare:254"],
        &[service, &nul_method, "bare:254"],
        &[service, &empty_method, "bare:254"],
        &[service, &space, "bare:254"],
        &[service, "none:ubuntu", &nul_service, "bare:254"],
        &[service, &space, "none:ubuntu"],
        &[service, &latin1, "none:ubuntu"],
        &[service, &nul_inside_service, "bare:254"],
        &[service, &nul_inside_method, "bare:254"],
        &[service, &interactive, "bare:254"],
        &[service, &interactive_odd, "bare:254"],
        &[service, "none:ubuntu", &interactive_junk, "bare:254"],
        &[service, "none:ubuntu", &none_trailing, "bare:254"],
        &[service, &nul_method, &none_trailing, "bare:254"],
        &[service, &none_trailing, "bare:254"],
        &[
            service,
            "none:ubuntu",
            "none:ubuntu",
            &none_trailing,
            "bare:254",
        ],
    ];
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// Authentication requests after the first one name the same user and
/// service, or the connection ends, as the Noble server ends it: a
/// DISCONNECT 2 naming both, cut to OpenSSH's 1023 bytes for a long
/// name. A first request for a service other than `ssh-connection` is
/// answered with failure, again and again, until one names another user
/// or service. The user is the name up to a colon, where OpenSSH's
/// authentication style begins, and any bytes, UTF-8 or not; a name may
/// end in one NUL, and one with NUL elsewhere ends the connection. A
/// request is checked for a change before its method's fields are read.
#[test]
fn changes_of_user_or_service_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let long = format!("none:{}", "a".repeat(1100));
    let none = |user: &[u8]| request_without_fields(user, "none");
    let style_a = none(b"ubuntu:a");
    let style_b = none(b"ubuntu:b");
    let no_style = none(b"ubuntu");
    let root_style = none(b"root:a");
    let root_password = request_without_fields(b"root", "password");
    let latin1 = none(&[0xff]);
    let delete = none(&[0x7f]);
    let nul_last = none(b"ubuntu\0");
    let nul_inside = none(b"ub\0untu");
    let scripts: [&[&str]; 14] = [
        &[service, "none:ubuntu", "none:root"],
        &[service, "none:ubuntu", "password:root:wrong"],
        &[service, "none:ubuntu:x", "none:ubuntu"],
        &[service, "none:ubuntu:x", "none:ubuntu:x", "none:root:x"],
        &[
            service,
            "none:ubuntu",
            "none:ubuntu",
            "password:ubuntu:wrong",
        ],
        &[service, "none:ubuntu", &long],
        &[service, &style_a, &style_b, "bare:254"],
        &[service, &style_a, &no_style, "bare:254"],
        &[service, &style_a, &root_style],
        &[service, "none:ubuntu", &root_password],
        &[service, &latin1, "bare:254"],
        &[service, &delete, &latin1],
        &[service, &nul_last, "none:ubuntu", "bare:254"],
        &[service, &nul_inside, "bare:254"],
    ];
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// A client's KEXINIT is answered as the Noble server answers it: before
/// login with UNIMPLEMENTED and no new key exchange, as OpenSSH's
/// authentication dispatch has it; after login with a new exchange, which
/// reads PING (with no PONG, as Ubuntu's fix for CVE-2025-26466 has it),
/// PONG and IGNORE as at any time and leaves the connection open, which
/// message 254's UNIMPLEMENTED shows.
#[test]
fn key_exchanges_are_answered_as_the_noble_server_answers_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let scripts: [&[&str]; 7] = [
        &["kexinit", "bare:254", service],
        &[service, "kexinit", "bare:254", "none:ubuntu"],
        &[service, "none:ubuntu", "kexinit", "bare:254"],
        &[service, &login, "kexinit", "bare:254"],
        &[
            service,
            &login,
            "kexinit-then:hex:c000000003616263",
            "bare:254",
        ],
        &[service, &login, "kexinit-then:hex:c10000000161", "bare:254"],
        &[service, &login, "kexinit-then:ignore:10", "bare:254"],
    ];
    let rekeyed = script(&noble, scripts[3]);
    assert!(
        rekeyed.contains("rekeyed True"),
        "the Noble server did not rekey after login:\n{rekeyed}"
    );
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// IGNORE, UNIMPLEMENTED, DEBUG, PING and PONG are read as the Noble
/// server reads them (`ssh_packet_read_poll_seqnr` in packet.c): IGNORE's
/// data not at all, the others' fields and nothing after them, before
/// and after login; one without the fields it is defined with closes the
/// connection. PING gets no PONG before login, as Ubuntu's fix for
/// CVE-2025-26466 has it, and one after. Each script ends with message
/// 254, whose UNIMPLEMENTED shows the connection still open, but for a
/// NEWKEYS out of place under strict KEX: it is answered with
/// UNIMPLEMENTED, and it sets the incoming sequence number back to zero
/// (`ssh_packet_read_poll2`), so the client's next packet fails its MAC
/// and the connection closes, before login and after.
#[test]
fn transport_messages_are_read_as_the_noble_server_reads_them() {
    let noble = noble();
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let ping = "hex:c000000003616263";
    let scripts: [&[&str]; 18] = [
        &["bare:2", "bare:254"],
        &["hex:0200000000ff", "bare:254"],
        &["hex:0300000001ff", "bare:254"],
        &["hex:0400000000000000000000ff", "bare:254"],
        &["hex:c00000000461626364ff", "bare:254"],
        &["hex:c10000000161ff", "bare:254"],
        &["bare:3", "bare:254"],
        &["hex:03000000", "bare:254"],
        &["bare:4", "bare:254"],
        &["hex:040100000001", "bare:254"],
        &["bare:193", "bare:254"],
        &[ping, "bare:254"],
        &[service, "none:ubuntu", ping, "bare:254"],
        &[service, "password:ubuntu:wrong", ping, "bare:254"],
        &[
            service,
            &login,
            ping,
            "bare:2",
            "hex:0200000000ff",
            "hex:0300000001ff",
            "hex:c00000000461626364ff",
            "bare:254",
        ],
        &[service, &login, "hex:040100000001", "bare:254"],
        &[service, "bare:21", "bare:254"],
        &[service, &login, "bare:21", "bare:254"],
    ];
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// Once a client has authenticated, the server announces its host keys
/// in `hostkeys-00@openssh.com` as the Noble server does, the same types
/// in the same order, unless the client's version line names software
/// OpenSSH keeps them from (`SSH_BUG_HOSTKEYS` in compat.c).
#[test]
fn host_keys_are_announced_as_the_noble_server_announces_them() {
    let noble = noble();
    let login = format!("publickey:ubuntu:{}", noble_key().display());
    let world = World::start();
    let ours = format!("127.0.0.1:{}", world.port);
    let service = "service:ssh-userauth";
    let scripts: [&[&str]; 5] = [
        &[service, &login],
        &["client:SSH-2.0-TTSSH/2.72", service, &login],
        &["client:SSH-2.0-TTSSH/2.73", service, &login],
        &["client:SSH-1.99-Cisco-1.25", service, &login],
        &["client:SSH-2.0-OpenSSH_9.6 TTSSH/2.72", service, &login],
    ];
    let announced = script(&noble, scripts[0]);
    assert!(
        announced.contains("hostkeys-00@openssh.com"),
        "the Noble server announced no host keys:\n{announced}"
    );
    let differences = script_differences(&noble, &ours, &scripts);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// OpenSSH's `ssh` logs in to `port` twice with `login`, the rest of its
/// arguments, keeping known hosts in a file of its own. The first time,
/// offering only `first` as host key algorithm, it writes down that key.
/// The second time, offering `second` (its defaults when `None`), it
/// trusts the host by that key, so it takes the server's host key
/// announcement: for each key it does not know it asks the server to
/// prove it holds it (`hostkeys-prove-00@openssh.com`), checks every
/// signature, and only then writes the keys down. Returns the type of
/// each key in the file and what the second login printed.
fn learned_host_keys(
    port: &str,
    first: &str,
    second: Option<&str>,
    login: &mut Command,
) -> (Vec<String>, String) {
    let second_name = second.unwrap_or("defaults");
    let known = scratch("known-hosts").join(format!("{port}-{first}-{second_name}"));
    let _ = std::fs::remove_file(&known);
    let run = |algorithms: Option<&str>| {
        let mut command = Command::new("ssh");
        command
            .args(["-F", "/dev/null", "-T", "-p", port])
            .arg("-o")
            .arg(format!("UserKnownHostsFile={}", known.display()))
            .args(["-o", "StrictHostKeyChecking=accept-new"])
            .args(["-o", "UpdateHostKeys=yes"])
            .args(["-o", "LogLevel=error"]);
        if let Some(algorithms) = algorithms {
            command
                .arg("-o")
                .arg(format!("HostKeyAlgorithms={algorithms}"));
        }
        command
            .args(login.get_args())
            .envs(login.get_envs().filter_map(|(k, v)| Some((k, v?))))
            .stdin(std::process::Stdio::null());
        checked(&mut command)
    };
    run(Some(first));
    let out = run(second);
    let types = std::fs::read_to_string(&known)
        .unwrap()
        .lines()
        .map(|line| line.split(' ').nth(1).unwrap().to_owned())
        .collect();
    (types, String::from_utf8_lossy(&out.stderr).into_owned())
}

/// OpenSSH's `ssh` learns every host key from the announcement, has the
/// server prove it holds each new one, and writes them down, as it does
/// with the Noble server: both files end with the same key types, in the
/// same order, and nothing is printed. The RSA key is proved with
/// SHA-512, or with SHA-256 when the client does not offer SHA-512.
#[test]
fn openssh_learns_every_host_key_as_from_the_noble_server() {
    let noble = noble();
    let (noble_host, noble_port) = noble.rsplit_once(':').unwrap();
    let key = noble_key();
    let world = World::start();
    let port = world.port.to_string();
    let askpass = openssh().askpass;
    for (first, second) in [
        ("ssh-ed25519", None),
        ("ecdsa-sha2-nistp256", None),
        ("rsa-sha2-512", None),
        (
            "ssh-ed25519",
            Some("ssh-ed25519,ecdsa-sha2-nistp256,rsa-sha2-256"),
        ),
    ] {
        let theirs = learned_host_keys(
            noble_port,
            first,
            second,
            Command::new("ssh")
                .arg("-i")
                .arg(&key)
                .args(["-o", "IdentitiesOnly=yes", "-o", "BatchMode=yes"])
                .arg(format!("ubuntu@{noble_host}"))
                .arg("true"),
        );
        let ours = learned_host_keys(
            &port,
            first,
            second,
            Command::new("ssh")
                .args(["-o", "PreferredAuthentications=password"])
                .args(["-o", "NumberOfPasswordPrompts=1"])
                .env("SSH_ASKPASS", &askpass)
                .env("SSH_ASKPASS_REQUIRE", "force")
                .args(["guest@127.0.0.1", "true"]),
        );
        assert_eq!(
            theirs.0.len(),
            3,
            "{first} {second:?}: Noble taught {theirs:?}"
        );
        assert_eq!(ours, theirs, "{first} {second:?}");
    }
}

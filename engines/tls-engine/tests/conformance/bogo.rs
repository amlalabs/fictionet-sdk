//! The `BoGo` shim protocol (`BoringSSL` `ssl/test/runner`, PORTING.md): the
//! runner starts this binary with flags, the shim connects to the runner's
//! port, sends its 64-bit shim id, and serves the handshake. Exit code 0
//! is success, 1 failure and 89 a flag this shim does not implement, which
//! the runner reports as unimplemented rather than passed.
//!
//! Both roles and only TLS 1.3 are implemented. Every flag is either
//! honoured exactly or refused with 89: a flag that changes what the
//! runner checks is never ignored.

use super::client;
use super::der;
use super::keys::{GROUPS, Signer};
use super::server::{App, ClientAuth, Config, Outcome, serve};
use std::io::Write as _;
use std::net::TcpStream;
use std::time::Duration;

/// Exit code for an unimplemented flag.
pub const UNIMPLEMENTED: i32 = 89;

const TLS13: i64 = 0x0304;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    All,
    Initial,
    Resume,
}

/// Flags that take no value.
const SWITCHES: [&str; 9] = [
    "-server",
    "-ipv6",
    "-shim-writes-first",
    "-shim-shuts-down",
    "-require-any-client-certificate",
    "-verify-peer",
    "-no-ticket",
    "-expect-session-miss",
    "-check-close-notify",
];

/// Flags that take one value.
const VALUED: [&str; 14] = [
    "-host-name",
    "-trust-cert",
    "-port",
    "-shim-id",
    "-cert-file",
    "-key-file",
    "-min-version",
    "-max-version",
    "-expect-version",
    "-resume-count",
    "-curves",
    "-expect-curve-id",
    "-expect-cipher",
    "-cipher",
];

struct Flag {
    scope: Scope,
    name: String,
    value: Option<String>,
}

fn split(args: &[String]) -> Result<Vec<Flag>, String> {
    let mut flags = Vec::new();
    let mut index = 0;
    while index < args.len() {
        let raw = &args[index];
        let (scope, name) = match (
            raw.strip_prefix("-on-initial"),
            raw.strip_prefix("-on-resume"),
        ) {
            (Some(rest), _) => (Scope::Initial, rest.to_owned()),
            (None, Some(rest)) => (Scope::Resume, rest.to_owned()),
            (None, None) => (Scope::All, raw.clone()),
        };
        index += 1;
        if SWITCHES.contains(&name.as_str()) {
            flags.push(Flag {
                scope,
                name,
                value: None,
            });
        } else if VALUED.contains(&name.as_str()) {
            let value = args
                .get(index)
                .ok_or_else(|| format!("{raw} needs a value"))?
                .clone();
            index += 1;
            flags.push(Flag {
                scope,
                name,
                value: Some(value),
            });
        } else {
            return Err(raw.clone());
        }
    }
    Ok(flags)
}

fn number(flag: &Flag) -> i64 {
    flag.value.as_deref().unwrap().parse().unwrap()
}

/// The settings for one connection.
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one BoGo shim switch, as the runner passes them"
)]
#[derive(Default)]
struct Settings {
    cert: Option<String>,
    key: Option<String>,
    curves: Vec<u16>,
    client_auth: Option<ClientAuth>,
    no_ticket: bool,
    expect_miss: bool,
    writes_first: bool,
    shuts_down: bool,
    check_close: bool,
    expect_curve: Option<u16>,
    expect_cipher: Option<u16>,
    expect_version: Option<i64>,
    host_name: Option<String>,
}

fn settings(flags: &[Flag], resume: bool) -> Result<Settings, String> {
    let mut settings = Settings::default();
    for flag in flags {
        let applies = match flag.scope {
            Scope::All => true,
            Scope::Initial => !resume,
            Scope::Resume => resume,
        };
        if !applies {
            continue;
        }
        match flag.name.as_str() {
            "-cert-file" => settings.cert.clone_from(&flag.value),
            "-key-file" => settings.key.clone_from(&flag.value),
            "-curves" => {
                let curve = u16::try_from(number(flag)).unwrap();
                if !GROUPS.contains(&curve) {
                    return Err(format!("-curves {curve}"));
                }
                settings.curves.push(curve);
            }
            "-require-any-client-certificate" => settings.client_auth = Some(ClientAuth::Require),
            "-verify-peer" => {
                if settings.client_auth.is_none() {
                    settings.client_auth = Some(ClientAuth::Request);
                }
            }
            "-no-ticket" => settings.no_ticket = true,
            "-expect-session-miss" => settings.expect_miss = true,
            "-check-close-notify" => settings.check_close = true,
            "-shim-writes-first" => settings.writes_first = true,
            "-shim-shuts-down" => settings.shuts_down = true,
            "-expect-curve-id" => {
                settings.expect_curve = Some(u16::try_from(number(flag)).unwrap());
            }
            "-expect-cipher" => settings.expect_cipher = Some(u16::try_from(number(flag)).unwrap()),
            "-expect-version" => settings.expect_version = Some(number(flag)),
            "-host-name" => settings.host_name.clone_from(&flag.value),
            "-min-version" if number(flag) > TLS13 => {
                return Err(format!("{} {}", flag.name, number(flag)));
            }
            "-max-version" if number(flag) < TLS13 => {
                return Err(format!("{} {}", flag.name, number(flag)));
            }
            // -cipher configures TLS 1.2 and older suites only; -trust-cert
            // is the root for -verify-peer as a client, which is refused.
            _ => (),
        }
    }
    Ok(settings)
}

/// The configuration a connection leaves for the next one: its tickets.
enum Carried {
    Nothing,
    Server(Config),
    Client(client::Config),
}

/// Run the shim; the result is the process exit code.
pub fn run(args: &[String]) -> i32 {
    let flags = match split(args) {
        Ok(flags) => flags,
        Err(flag) => {
            eprintln!("unimplemented flag: {flag}");
            return UNIMPLEMENTED;
        }
    };
    let has = |name: &str| flags.iter().any(|flag| flag.name == name);
    let value = |name: &str| flags.iter().find(|flag| flag.name == name).map(number);
    let server_role = has("-server");
    let host = if has("-ipv6") { "[::1]" } else { "127.0.0.1" };
    let address = format!("{host}:{}", value("-port").unwrap());
    let shim_id = u64::try_from(value("-shim-id").unwrap()).unwrap();
    let mut carried = Carried::Nothing;
    for connection in 0..=value("-resume-count").unwrap_or(0) {
        let resume = connection > 0;
        let settings = match settings(&flags, resume) {
            Ok(settings) => settings,
            Err(flag) => {
                eprintln!("unimplemented: {flag}");
                return UNIMPLEMENTED;
            }
        };
        let stream = match dial(&address, shim_id) {
            Ok(stream) => stream,
            Err(problem) => {
                eprintln!("{problem}");
                return 1;
            }
        };
        let outcome = match exchange(stream, &settings, server_role, resume, &mut carried) {
            Ok(outcome) => outcome,
            Err(problem) => {
                eprintln!("unimplemented: {problem}");
                return UNIMPLEMENTED;
            }
        };
        if outcome.legacy {
            // The runner's peer offered or chose only TLS 1.2 or older: the
            // test is one for a version the engine does not implement.
            eprintln!("unimplemented: the peer offered only TLS 1.2 or older");
            return UNIMPLEMENTED;
        }
        if let Err(problem) = judge(&outcome, &settings, resume) {
            eprintln!("connection {connection}: {problem}");
            for line in &outcome.log {
                eprintln!("  {line}");
            }
            return 1;
        }
    }
    0
}

/// Connect to the runner and identify this shim.
fn dial(address: &str, shim_id: u64) -> Result<TcpStream, String> {
    let stream = TcpStream::connect(address).map_err(|error| format!("connect: {error}"))?;
    stream
        .set_read_timeout(Some(Duration::from_secs(30)))
        .unwrap();
    stream.set_nodelay(true).unwrap();
    let mut writer = stream.try_clone().unwrap();
    writer
        .write_all(&shim_id.to_le_bytes())
        .map_err(|error| format!("could not send the shim id: {error}"))?;
    Ok(stream)
}

/// Run one connection in the shim's role; `Err` names what is not
/// implemented.
fn exchange(
    stream: TcpStream,
    settings: &Settings,
    server_role: bool,
    resume: bool,
    carried: &mut Carried,
) -> Result<Outcome, String> {
    let previous = std::mem::replace(carried, Carried::Nothing);
    if server_role {
        let previous = match previous {
            Carried::Server(config) => Some(config),
            _ => None,
        };
        let next = server(settings, previous)
            .ok_or("no certificate, or a key type the harness does not sign with")?;
        let outcome = serve(stream, &next);
        *carried = Carried::Server(next);
        return Ok(outcome);
    }
    if settings.client_auth.is_some() {
        // A client's -verify-peer asks for certificate path validation,
        // which this harness does not do.
        return Err("-verify-peer as a client".into());
    }
    let previous = match previous {
        Carried::Client(config) => Some(config),
        _ => None,
    };
    let next =
        client(settings, previous, resume).ok_or("a key type the harness does not sign with")?;
    let outcome = client::connect(stream, &next);
    *carried = Carried::Client(next);
    Ok(outcome)
}

fn server(settings: &Settings, previous: Option<Config>) -> Option<Config> {
    let (Some(cert), Some(key)) = (&settings.cert, &settings.key) else {
        return None;
    };
    let mut next = Config::new(der::chain(cert), Signer::parse(&der::private_key(key))?);
    if let Some(previous) = previous {
        next.store = previous.store;
    }
    if !settings.curves.is_empty() {
        next.groups.clone_from(&settings.curves);
    }
    next.client_auth = settings.client_auth.unwrap_or(ClientAuth::Off);
    if settings.no_ticket {
        next.tickets = 0;
        next.resumption = false;
    }
    next.app = App::Echo;
    next.writes_first = settings.writes_first;
    next.shuts_down = settings.shuts_down;
    Some(next)
}

fn client(
    settings: &Settings,
    previous: Option<client::Config>,
    resume: bool,
) -> Option<client::Config> {
    let mut next = client::Config::new();
    if let Some(previous) = previous {
        next.tickets = previous.tickets;
    }
    if !settings.curves.is_empty() {
        next.groups.clone_from(&settings.curves);
    }
    if let (Some(cert), Some(key)) = (&settings.cert, &settings.key) {
        next.credential = Some((der::chain(cert), Signer::parse(&der::private_key(key))?));
    }
    next.server_name.clone_from(&settings.host_name);
    next.resume = resume && !settings.no_ticket;
    next.writes_first = settings.writes_first;
    next.shuts_down = settings.shuts_down;
    Some(next)
}

fn judge(outcome: &Outcome, settings: &Settings, resume: bool) -> Result<(), String> {
    if outcome.failed || !outcome.connected {
        return Err("the handshake or connection failed".into());
    }
    // A shim that closed first does not wait for the peer's close_notify
    // unless -check-close-notify asks it to (RFC 8446 section 6.1 lets the
    // initiator close without waiting).
    if !outcome.peer_closed && (!settings.shuts_down || settings.check_close) {
        return Err("the connection ended without close_notify".into());
    }
    if resume && settings.expect_miss && outcome.resumed {
        return Err("resumed although a session miss was expected".into());
    }
    if resume && !settings.expect_miss && !settings.no_ticket && !outcome.resumed {
        return Err("expected to resume".into());
    }
    if let Some(curve) = settings.expect_curve
        && outcome.group != Some(curve)
    {
        return Err(format!("group {:?}, expected {curve}", outcome.group));
    }
    if let Some(cipher) = settings.expect_cipher
        && outcome.suite != Some(cipher)
    {
        return Err(format!("suite {:?}, expected {cipher}", outcome.suite));
    }
    if let Some(version) = settings.expect_version
        && version != TLS13
    {
        return Err(format!("version 0x0304, expected {version:#x}"));
    }
    Ok(())
}

//! Runs one case with one real client, and looks at both ends of it.

use std::io::{self, Read, Write};
use std::os::unix::net::UnixListener;
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};
use std::{fs, thread};

use fictionet_engine_ssh::Method;

use super::cases::{Case, Expect, PASSWORD, USER};
use super::clients::Client;
use super::folder::{Folder, done};
use super::serve;
use super::server::{Config, Tally};
use super::world::{Offer, Services, User};

/// How long a client may take.
const PATIENCE: Duration = Duration::from_secs(60);

struct Seen {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

/// Runs `command`; its input ends `pause` after `input`.
fn run(command: &mut Command, input: &[u8], pause: Duration) -> io::Result<Seen> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().expect("piped");
    let mut stdout = child.stdout.take().expect("piped");
    let mut stderr = child.stderr.take().expect("piped");
    thread::scope(|scope| {
        scope.spawn(move || {
            // A client that has ended reads no more.
            let _ = stdin.write_all(input);
            thread::sleep(pause);
        });
        let out = scope.spawn(move || all(&mut stdout));
        let err = scope.spawn(move || all(&mut stderr));
        let start = Instant::now();
        let status: ExitStatus = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if start.elapsed() > PATIENCE {
                child.kill()?;
            }
            thread::sleep(Duration::from_millis(2));
        };
        Ok(Seen {
            status: status.code(),
            stdout: out.join().expect("reads only")?,
            stderr: err.join().expect("reads only")?,
        })
    })
}

fn all(stream: &mut impl Read) -> io::Result<Vec<u8>> {
    let mut octets = Vec::new();
    stream.read_to_end(&mut octets).map(|_| octets)
}

/// The server's side of `case`.
fn config(case: &Case, folder: &Folder) -> io::Result<Config> {
    let mut offer = Offer::all();
    if !case.strict {
        offer.kex.retain(|name| !name.starts_with("kex-strict"));
    }
    Ok(Config {
        services: Services {
            offer,
            user: User {
                name: USER.to_owned(),
                keys: vec![folder.public_key("user")?, folder.public_key("second")?],
                password: PASSWORD.into(),
                plans: if case.two_keys {
                    vec![vec![Method::Publickey; 2]]
                } else {
                    vec![vec![Method::Publickey], vec![Method::Password]]
                },
            },
            secret: super::secret()?,
        },
        failed_logins: 20,
        channels: 10,
        begins: case.begins,
        rekeys_after: case.server_rekeys,
        asks: case.server_asks,
    })
}

/// Runs the client's side; several sessions of OpenSSH are as many processes
/// that share the connection of a first one.
fn clients(
    client: &Client,
    case: &Case,
    folder: &Folder,
    command: &mut Command,
) -> io::Result<Vec<Seen>> {
    if case.many == 1 || matches!(client, Client::Go(_)) {
        return run(command, &case.input, case.pause).map(|seen| vec![seen]);
    }
    let again = |first: &[&str]| {
        let command = client.command(case, folder, first)?;
        Ok::<_, io::Error>(command.expect("it did before"))
    };
    let first = |options: &[&str]| done(again(options)?.stdin(Stdio::null()).stdout(Stdio::null()));
    first(&["-M", "-N", "-f"])?;
    let seen = thread::scope(|scope| {
        let session = || run(&mut again(&[])?, &case.input, case.pause);
        #[allow(clippy::needless_collect, reason = "spawn all, then join")]
        let sessions: Vec<_> = (0..case.many).map(|_| scope.spawn(session)).collect();
        sessions
            .into_iter()
            .map(|session| session.join().expect("runs a client"))
            .collect()
    });
    first(&["-O", "exit"])?;
    seen
}

/// What went wrong in `case`; `None` when the client cannot do it.
pub fn check(client: &Client, case: &Case, folder: &Folder) -> io::Result<Option<Vec<String>>> {
    let Some(mut command) = client.command(case, folder, &[])? else {
        return Ok(None);
    };
    let listener = UnixListener::bind(folder.socket())?;
    let config = config(case, folder)?;
    let gone = AtomicBool::new(false);
    let (seen, served) = thread::scope(|scope| {
        let server = scope.spawn(|| serve::accept(&listener, config, &gone));
        let seen = clients(client, case, folder, &mut command);
        gone.store(true, Ordering::Relaxed);
        (seen, server.join())
    });
    fs::remove_file(folder.socket())?;
    let mut wrong = match served {
        Ok(Ok(Some(tally))) => server_side(case, tally),
        Ok(Ok(None)) => vec!["the client did not connect".to_owned()],
        Ok(Err(error)) => vec![format!("the server's stream: {error}")],
        Err(_) => vec!["the server panicked".to_owned()],
    };
    for seen in seen? {
        wrong.extend(client_side(client, case, &seen));
    }
    Ok(Some(wrong))
}

/// Whether what the case is about took place at the server.
fn server_side(case: &Case, tally: Tally) -> Vec<String> {
    let rekeys = case.client_rekeys.is_some() || case.server_rekeys.is_some();
    [
        (tally.strict == case.strict, "strict key exchange"),
        ((tally.exchanges > 2) == rekeys, "the number of exchanges"),
        (tally.answered == case.server_asks, "the client's answer"),
    ]
    .into_iter()
    .filter(|&(right, _)| !right)
    .map(|(_, what)| format!("{what} is not as the case has it: {tally:?}"))
    .collect()
}

fn client_side(client: &Client, case: &Case, seen: &Seen) -> Vec<String> {
    // The Go client prints all of its sessions itself.
    let times = match client {
        Client::Go(_) => case.many,
        _ => 1,
    };
    let (statuses, stdout, stderr) = match &case.expect {
        Expect::Exit {
            status,
            stdout,
            stderr,
        } => (
            &[*status][..],
            stdout.repeat(times),
            Some(stderr.repeat(times)),
        ),
        Expect::Killed => (&[client.killed()][..], Vec::new(), None),
        Expect::Refused => (client.refused(), Vec::new(), None),
    };
    let mut wrong = Vec::new();
    if !seen.status.is_some_and(|status| statuses.contains(&status)) {
        wrong.push(format!("status {:?}, not in {statuses:?}", seen.status));
    }
    if seen.stdout != stdout {
        let (got, want) = (brief(&seen.stdout), brief(&stdout));
        wrong.push(format!("standard output: {got}, not {want}"));
    }
    let text = client.without_own(&String::from_utf8_lossy(&seen.stderr));
    if stderr.is_some_and(|stderr| stderr != text.as_bytes()) || !wrong.is_empty() {
        wrong.push(format!("standard error: {text}"));
    }
    wrong
}

/// The length of `octets` and how they begin.
fn brief(octets: &[u8]) -> String {
    let start = String::from_utf8_lossy(&octets[..octets.len().min(60)]);
    format!("{} octets {start:?}", octets.len())
}

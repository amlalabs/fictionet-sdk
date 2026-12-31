//! `--part ssh`: Fictionet's SSH server against other SSH programs.
//!
//! Real clients log in to it and use it (`cases`). Then a client that goes by
//! a script (`script`) says the same to it and to other servers (`rivals`), right
//! and wrong, and `judge` holds each of them to the RFCs. See README.md for how to
//! give the programs.
#![allow(missing_docs, reason = "used by this part alone")]

mod buf;
mod cases;
mod check;
mod cipher;
mod clients;
mod compare;
mod decode;
mod encode;
mod fields;
mod folder;
mod hear;
mod judge;
mod keys;
mod passages;
mod payload;
mod peer;
mod play;
mod program;
mod rivals;
mod rules;
mod script;
mod serve;
mod server;
mod sorts;
mod step;
mod transcript;
mod wall;
mod wire;
mod world;

use std::fmt::Write as _;
use std::io;
use std::path::PathBuf;

use cases::Case;
use clients::Client;
use compare::Setting;
use folder::Folder;
use rivals::Rival;
pub use serve::relay;
use wall::{Account, Wall};

/// Octets that no other run has.
fn secret() -> io::Result<[u8; 32]> {
    let mut octets = [0; 32];
    getrandom::fill(&mut octets).map_err(io::Error::other)?;
    Ok(octets)
}

/// The path in the environment variable `name`.
fn given(name: &str) -> Option<PathBuf> {
    std::env::var_os(name).map(PathBuf::from)
}

/// How much to play.
pub struct Options {
    /// Only the real clients (`clients`), or only the scripts (`scripts`).
    pub only: Option<String>,
    /// The seeds of the scripts.
    pub seeds: Vec<u64>,
    pub threads: usize,
    /// Makes the script of every seed as small as it goes.
    pub shrink: bool,
}

/// The case of the session that isn't read, with OpenSSH's own server. Gives the
/// report.
fn unread_at_openssh(openssh: PathBuf, folder: &Folder, clients: &[Client]) -> io::Result<String> {
    let files = folder.file("sshd");
    std::fs::create_dir(&files)?;
    std::fs::copy(folder.file("user.pub"), files.join("authorized_keys"))?;
    let server = Rival::openssh(openssh, folder, "sshd")?;
    let account = Account::new()?;
    let case = Case {
        user: account.name.clone(),
        ..cases::beside_unread()
    };
    let wall = Wall::new(account, files)?;
    let mut out = String::new();
    for client in clients {
        let found = check::check(client, &case, folder, Some((&server, &wall)))?;
        let _ = match found.as_deref() {
            None => continue,
            Some([]) => writeln!(out, "ssh: {} to sshd: {}: right", client.name(), case.name),
            Some(wrong) => {
                let (name, wrong) = (client.name(), wrong.join("; "));
                writeln!(out, "ssh: {name} to sshd: {}: {wrong}", case.name)
            }
        };
    }
    Ok(out)
}

/// Every case with every client that is there. Gives the report, and whether
/// all went right.
fn real_clients(openssh: PathBuf, folder: &Folder) -> io::Result<(String, bool)> {
    folder.askpass()?;
    let keygen = openssh.join("ssh-keygen");
    let mut clients = vec![Client::OpenSsh(openssh.clone())];
    clients.extend(given("DROPBEAR_DIR").map(Client::Dropbear));
    clients.extend(given("GO_SSH_CLIENT").map(Client::Go));
    for name in ["user", "second", "stranger"] {
        folder.key(&keygen, name)?;
        for client in &clients {
            client.convert(folder, name)?;
        }
    }
    let (mut out, mut ok) = (String::new(), true);
    for client in &clients {
        let (mut right, mut wrong) = (0, 0);
        for case in cases::all() {
            let Some(found) = check::check(client, &case, folder, None)? else {
                continue;
            };
            if found.is_empty() {
                right += 1;
                continue;
            }
            wrong += 1;
            let _ = writeln!(out, "ssh: {}: {}:", client.name(), case.name);
            for one in found {
                let _ = writeln!(out, "  {one}");
            }
        }
        ok &= wrong == 0;
        let name = client.name();
        let _ = writeln!(out, "ssh: {name}: {right} cases right, {wrong} wrong");
    }
    out += &unread_at_openssh(openssh, folder, &clients)?;
    Ok((out, ok))
}

/// What [`Options::only`] can name.
pub const CASES: [&str; 2] = ["clients", "scripts"];

fn run(openssh: PathBuf, options: &Options) -> io::Result<(String, bool)> {
    let folder = Folder::new()?;
    let wants = |name| options.only.as_deref().is_none_or(|only| only == name);
    let (mut out, mut ok) = (String::new(), true);
    if wants("clients") && !options.shrink {
        (out, ok) = real_clients(openssh.clone(), &folder)?;
    }
    if wants("scripts") {
        let setting = Setting::new(openssh, given("DROPBEAR_DIR"), &folder)?;
        if options.shrink {
            for &seed in &options.seeds {
                out += &compare::shrink(&setting, seed)?;
            }
            return Ok((out, true));
        }
        let (text, right) = compare::run(&setting, &options.seeds, options.threads)?;
        out += &text;
        ok &= right;
    }
    Ok((out, ok))
}

/// Runs the part; gives the report, and whether Fictionet did everything
/// right.
#[must_use]
pub fn run_all(options: &Options) -> (String, bool) {
    let Some(openssh) = given("OPENSSH_DIR") else {
        let why = "ssh: OPENSSH_DIR must name the folder OpenSSH was built in\n";
        return (why.to_owned(), false);
    };
    run(openssh, options).unwrap_or_else(|error| (format!("ssh: {error}\n"), false))
}

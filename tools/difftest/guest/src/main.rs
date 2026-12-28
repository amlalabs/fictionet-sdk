//! `/init` of the difftest's Linux guest.
//!
//! It mounts the kernel's file systems, loads the virtio network driver,
//! gives `eth0` the guest's addresses, and then reads commands, one per
//! line, from the virtio serial port named [`COMMAND_PORT`]. Each command
//! runs on its own thread and answers on the same port with its id first:
//!
//! ```text
//! 7 tcp listen port=5001 mode=sink seed=3      ->  7 ready / 7 done rx=... err=none
//! 8 sysctl key=net/ipv4/tcp_sack value=0       ->  8 done
//! 9 mtu value=1280                             ->  9 done
//! 10 frags                                     -> 10 done v4=0,0 v6=0,0
//! 11 ports                                     -> 11 done ports=5001,5002
//! ```
//!
//! The words after the verb are `key=value` options; see `tcp.rs` and
//! `udp.rs` for each command's.

mod boot;
mod netlink;
mod tcp;
mod udp;

use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::sync::{Arc, Mutex};
use std::thread;

use fictionet_difftest_guest::COMMAND_PORT;

/// A command's options, by key.
pub struct Options(HashMap<String, String>);

impl Options {
    fn parse<'a>(words: impl Iterator<Item = &'a str>) -> Self {
        let mut map = HashMap::new();
        for word in words {
            if let Some((key, value)) = word.split_once('=') {
                map.insert(key.to_owned(), value.to_owned());
            } else {
                map.insert(word.to_owned(), String::new());
            }
        }
        Self(map)
    }

    /// The option `key`, if given.
    #[must_use]
    pub fn text(&self, key: &str) -> Option<&str> {
        self.0.get(key).map(String::as_str)
    }

    /// The option `key` as a number, or `default`.
    #[must_use]
    pub fn number(&self, key: &str, default: u64) -> u64 {
        self.text(key)
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    }

    /// Whether the option `key` is given (as `key` or `key=1`).
    #[must_use]
    pub fn flag(&self, key: &str) -> bool {
        matches!(self.text(key), Some("" | "1" | "true"))
    }
}

/// Where a command answers: the command port, shared by every thread.
#[derive(Clone)]
pub struct Reply {
    port: Arc<Mutex<File>>,
    id: String,
}

impl Reply {
    /// Sends `ID text` as one line.
    pub fn send(&self, text: &str) {
        let line = format!("{} {text}\n", self.id);
        if let Ok(mut port) = self.port.lock() {
            let _ = port.write_all(line.as_bytes());
            let _ = port.flush();
        }
    }
}

fn run(reply: &Reply, verb: &str, kind: &str, options: &Options) {
    match (verb, kind) {
        ("sysctl", _) => reply.send(&boot::sysctl(options)),
        ("mtu", _) => reply.send(&boot::mtu(options)),
        ("address", _) => reply.send(&boot::address(options)),
        ("route", _) => reply.send(&boot::route(options)),
        ("frags", _) => reply.send(&boot::frags()),
        ("ports", _) => reply.send(&boot::ports()),
        ("iface", _) => reply.send(&boot::iface(options)),
        ("ping", _) => reply.send("done pong"),
        ("tcp", "listen") => tcp::listen(reply, options),
        ("tcp", "late") => tcp::late(reply, options),
        ("tcp", "connect") => tcp::connect(reply, options),
        ("udp", _) => udp::run(reply, kind, options),
        _ => reply.send(&format!("done err=unknown-command:{verb}")),
    }
}

fn serve(port: File) -> std::io::Result<()> {
    let writer = Arc::new(Mutex::new(port.try_clone()?));
    for line in BufReader::new(port).lines() {
        let line = line?;
        let mut words = line.split_whitespace();
        let Some(id) = words.next() else { continue };
        let verb = words.next().unwrap_or("").to_owned();
        let mut rest: Vec<&str> = words.collect();
        let kind = if rest.first().is_some_and(|w| !w.contains('=')) {
            rest.remove(0).to_owned()
        } else {
            String::new()
        };
        let options = Options::parse(rest.into_iter());
        let reply = Reply {
            port: writer.clone(),
            id: id.to_owned(),
        };
        thread::spawn(move || run(&reply, &verb, &kind, &options));
    }
    Ok(())
}

fn main() {
    if let Err(error) = boot::boot() {
        eprintln!("difftest-guest: boot failed: {error}");
    }
    let Some(path) = boot::port_path(COMMAND_PORT) else {
        eprintln!("difftest-guest: no command port");
        return;
    };
    match OpenOptions::new().read(true).write(true).open(&path) {
        Ok(port) => {
            eprintln!("difftest-guest: ready on {path}");
            if let Err(error) = serve(port) {
                eprintln!("difftest-guest: command port: {error}");
            }
        }
        Err(error) => eprintln!("difftest-guest: {path}: {error}"),
    }
}

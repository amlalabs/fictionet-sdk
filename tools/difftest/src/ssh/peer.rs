//! The servers a script is played to: Fictionet's in this process, and
//! the others as programs of their own.

use std::io::{self, ErrorKind, Read, Write};
use std::net::Shutdown;
use std::os::unix::net::UnixStream;
use std::process::Child;
use std::time::Duration;

use fictionet_core::Time;

use super::server::{Config, Server};

/// How long a server may say nothing when something must come.
const PATIENCE: Duration = Duration::from_secs(30);

/// What came from a server.
pub enum Heard {
    Octets(Vec<u8>),
    Closed,
    /// Nothing, and nothing more will come.
    Silence,
}

pub trait Peer {
    fn send(&mut self, octets: &[u8]);
    /// Says that the client sends no more.
    fn end(&mut self);
    fn receive(&mut self) -> Heard;
}

pub struct Ours(Server);

impl Ours {
    pub fn new(config: Config) -> Self {
        Self(Server::new(config, Time::ZERO))
    }
}

impl Peer for Ours {
    fn send(&mut self, octets: &[u8]) {
        self.0.receive(octets, Time::ZERO);
    }

    fn end(&mut self) {
        self.0.lost(Time::ZERO);
    }

    fn receive(&mut self) -> Heard {
        let octets = self.0.output();
        if !octets.is_empty() {
            return Heard::Octets(octets);
        }
        if self.0.closed() {
            Heard::Closed
        } else {
            Heard::Silence
        }
    }
}

/// A server that is a program of its own, for one connection.
pub struct Remote {
    child: Child,
    stream: UnixStream,
}

impl Remote {
    /// The server that `child` is, at the other end of `stream`.
    pub fn new(child: Child, stream: UnixStream) -> io::Result<Self> {
        stream.set_read_timeout(Some(PATIENCE))?;
        Ok(Self { child, stream })
    }
}

impl Peer for Remote {
    fn send(&mut self, octets: &[u8]) {
        // A server that has closed shows it when it is read.
        let _ = self.stream.write_all(octets);
    }

    fn end(&mut self) {
        let _ = self.stream.shutdown(Shutdown::Write);
    }

    fn receive(&mut self) -> Heard {
        let mut octets = vec![0; 65_536];
        match self.stream.read(&mut octets) {
            Ok(len) if len > 0 => {
                octets.truncate(len);
                Heard::Octets(octets)
            }
            Err(error) if matches!(error.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {
                Heard::Silence
            }
            _ => Heard::Closed,
        }
    }
}

impl Drop for Remote {
    fn drop(&mut self) {
        // It may have ended by itself; then there is nothing to kill.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

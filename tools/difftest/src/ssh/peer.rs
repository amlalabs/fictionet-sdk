//! The servers a script is played to: Fictionet's in this process, and
//! OpenSSH's as a program of its own.

use std::fs;
use std::io::{self, ErrorKind, Read, Write};
use std::net::Shutdown;
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::Duration;

use fictionet_core::Time;

use super::cipher::{CIPHERS, MACS};
use super::folder::Folder;
use super::keys::KEXES;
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
        Self(Server::new(config, Time(0)))
    }
}

impl Peer for Ours {
    fn send(&mut self, octets: &[u8]) {
        self.0.receive(octets, Time(0));
    }

    fn end(&mut self) {
        self.0.lost(Time(0));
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

pub struct Sshd {
    child: Child,
    stream: UnixStream,
}

/// Writes the configuration of a server that lets in only the keys of
/// `authorized_keys`, and gives its path.
pub fn configure(openssh: &Path, folder: &Folder) -> io::Result<PathBuf> {
    let [host, keys] = ["host", "authorized_keys"].map(|name| folder.file(name));
    let text = format!(
        "HostKey {}\n\
         AuthorizedKeysFile {}\n\
         SshdSessionPath {}\n\
         SshdAuthPath {}\n\
         Subsystem echo /bin/cat\n\
         KexAlgorithms {}\n\
         Ciphers {}\n\
         MACs {}\n\
         Compression no\n\
         KbdInteractiveAuthentication no\n\
         StrictModes no\n\
         UsePAM no\n\
         MaxAuthTries 20\n\
         AllowTcpForwarding no\n\
         PermitTTY no\n\
         PermitUserRC no\n\
         PrintLastLog no\n\
         PrintMotd no\n\
         PidFile none\n\
         LogLevel QUIET\n",
        host.display(),
        keys.display(),
        openssh.join("sshd-session").display(),
        openssh.join("sshd-auth").display(),
        KEXES.join(","),
        CIPHERS.join(","),
        MACS.join(","),
    );
    let path = folder.file("sshd_config");
    fs::write(&path, text)?;
    Ok(path)
}

impl Sshd {
    /// The server for one connection, which is the program's standard input
    /// and output. It needs no rights and no port.
    pub fn new(openssh: &Path, config: &Path) -> io::Result<Self> {
        let (stream, theirs) = UnixStream::pair()?;
        stream.set_read_timeout(Some(PATIENCE))?;
        let child = Command::new(openssh.join("sshd"))
            .args(["-i", "-f"])
            .arg(config)
            .stdin(OwnedFd::from(theirs.try_clone()?))
            .stdout(OwnedFd::from(theirs))
            .stderr(Stdio::null())
            .spawn()?;
        Ok(Self { child, stream })
    }
}

impl Peer for Sshd {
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

impl Drop for Sshd {
    fn drop(&mut self) {
        // It may have ended by itself; then there is nothing to kill.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

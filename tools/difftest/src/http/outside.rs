//! Servers that are programs of their own. The harness starts them with an
//! empty environment and talks to them over Unix sockets.

use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use super::link::Link;
use super::scgi;

/// A kind of program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Go's net/http. Its program is the `go` command.
    Go,
    /// Node's http.
    Node,
    /// nginx.
    Nginx,
}

impl Kind {
    /// Every kind.
    pub const ALL: [Self; 3] = [Self::Go, Self::Node, Self::Nginx];

    /// The name in options and the report.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Go => "go",
            Self::Node => "node",
            Self::Nginx => "nginx",
        }
    }

    /// The fields that the program does not hand to its application.
    #[must_use]
    pub const fn hidden(self) -> &'static [&'static str] {
        match self {
            Self::Go => &["transfer-encoding"],
            Self::Node => &[],
            Self::Nginx => &["content-length", "transfer-encoding"],
        }
    }
}

/// A running program. It ends with this value.
#[derive(Debug)]
pub struct Program {
    /// Which one it is.
    pub kind: Kind,
    child: Child,
    folder: PathBuf,
}

impl Program {
    /// Starts the program at `path`.
    ///
    /// # Panics
    ///
    /// When it does not start.
    #[must_use]
    pub fn start(kind: Kind, path: &Path) -> Self {
        let name = format!("difftest-http-{}-{}", kind.name(), std::process::id());
        let folder = std::env::temp_dir().join(name);
        fs::create_dir(&folder).expect("a folder for the program");
        let child = command(kind, path, &folder)
            .current_dir(&folder)
            .env_clear()
            .stdin(Stdio::null())
            .spawn()
            .expect("the program starts");
        let program = Self {
            kind,
            child,
            folder,
        };
        let start = Instant::now();
        while UnixStream::connect(program.folder.join("server")).is_err() {
            assert!(
                start.elapsed() < Duration::from_mins(1),
                "{} does not listen",
                kind.name()
            );
            std::thread::sleep(Duration::from_millis(20));
        }
        program
    }

    /// Opens a connection. Its other side counts as quiet after `patience`.
    ///
    /// # Panics
    ///
    /// When the program no longer listens.
    #[must_use]
    pub fn connect(&self, patience: Duration) -> Socket {
        let stream = UnixStream::connect(self.folder.join("server"));
        Socket {
            stream: stream.expect("the program listens"),
            patience,
            output: Vec::new(),
            closed: false,
        }
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.folder);
    }
}

/// Builds a Go program in `folder` with the `go` command at `path`.
///
/// # Panics
///
/// When it does not build.
#[must_use]
pub fn build_go(path: &Path, folder: &Path, source: &str) -> PathBuf {
    fs::write(folder.join("program.go"), source).expect("the folder takes a file");
    let built = Command::new(path)
        .args(["build", "-o", "program", "program.go"])
        .current_dir(folder)
        .env_clear()
        .env("GOCACHE", folder.join("cache"))
        .env("GOPATH", folder.join("path"))
        .env("GOTOOLCHAIN", "local")
        .status();
    assert!(built.is_ok_and(|status| status.success()), "go builds");
    folder.join("program")
}

/// The command that runs a server on the socket `server` in `folder`.
fn command(kind: Kind, path: &Path, folder: &Path) -> Command {
    let write = |name: &str, text: &str| {
        fs::write(folder.join(name), text).expect("the folder takes a file");
    };
    match kind {
        Kind::Go => {
            let source = include_str!("../../http-peers/server.go");
            let mut command = Command::new(build_go(path, folder, source));
            command.arg("server");
            command
        }
        Kind::Node => {
            write("server.js", include_str!("../../http-peers/server.js"));
            let mut command = Command::new(path);
            command.args(["server.js", "server"]);
            command
        }
        Kind::Nginx => {
            write("nginx.conf", include_str!("../../http-peers/nginx.conf"));
            scgi::serve(&folder.join("application"));
            let mut command = Command::new(path);
            command.args(["-e", "error.log", "-c", "nginx.conf", "-p"]);
            command.arg(folder);
            command
        }
    }
}

/// A connection to a program.
pub struct Socket {
    stream: UnixStream,
    patience: Duration,
    output: Vec<u8>,
    closed: bool,
}

impl Link for Socket {
    fn send(&mut self, octets: &[u8]) {
        // A server that has closed takes nothing more. Its end is read later.
        let _ = self.stream.write_all(octets);
        // Lets the server read this piece before the next one comes.
        std::thread::sleep(Duration::from_micros(200));
    }

    fn finish(&mut self) {
        let _ = self.stream.shutdown(std::net::Shutdown::Write);
    }

    fn wait(&mut self, enough: &dyn Fn(&[u8]) -> bool) {
        let limit = self.stream.set_read_timeout(Some(self.patience));
        limit.expect("the patience is not zero");
        let mut octets = [0; 16384];
        while !self.closed && !enough(&self.output) {
            match self.stream.read(&mut octets) {
                Ok(0) => self.closed = true,
                Ok(length) => self.output.extend_from_slice(&octets[..length]),
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                Err(error) if error.kind() == ErrorKind::WouldBlock => break,
                Err(_) => self.closed = true,
            }
        }
    }

    fn output(&self) -> &[u8] {
        &self.output
    }

    fn closed(&self) -> bool {
        self.closed
    }
}

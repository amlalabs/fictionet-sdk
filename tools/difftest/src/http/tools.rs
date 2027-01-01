//! Clients that are programs of their own, with Fictionet's server behind a
//! Unix socket. Each run starts the program once, in a folder of its own.

use std::ffi::OsString;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::ffi::OsStringExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};

use super::ask::{AUTHORITY, Ask, Got};
use super::link::Link;
use super::ours::Server;
use super::outside::build_go;
use super::seen::Seen;
use super::talk::Talk;

/// A kind of client.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The curl command.
    Curl,
    /// Go's net/http. Its program is the `go` command.
    Go,
}

impl Kind {
    /// Every kind.
    pub const ALL: [Self; 2] = [Self::Curl, Self::Go];

    /// The name in options and the report.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Curl => "curl",
            Self::Go => "go",
        }
    }
}

/// A client's program, ready to run.
#[derive(Debug)]
pub struct Tool {
    /// Which one it is.
    pub kind: Kind,
    program: PathBuf,
    folder: PathBuf,
}

impl Tool {
    /// The client of `kind`, from the command at `path`.
    ///
    /// # Panics
    ///
    /// When there is no place for its files, or Go cannot build it.
    #[must_use]
    pub fn new(kind: Kind, path: &Path) -> Self {
        let name = format!(
            "difftest-http-client-{}-{}",
            kind.name(),
            std::process::id()
        );
        let folder = std::env::temp_dir().join(name);
        fs::create_dir(&folder).expect("a folder for the client");
        let program = match kind {
            Kind::Curl => path.to_path_buf(),
            Kind::Go => build_go(path, &folder, include_str!("../../http-peers/client.go")),
        };
        Self {
            kind,
            program,
            folder,
        }
    }

    /// Lets the client send `asks` to Fictionet's server, whose application is
    /// `late` or not. Gives the connections and what the client understood.
    ///
    /// # Errors
    ///
    /// With its words, when the client fails.
    ///
    /// # Panics
    ///
    /// When there is no place for the files of the run.
    pub fn run(
        &self,
        seed: u64,
        asks: &[Ask],
        late: bool,
    ) -> Result<(Vec<Talk>, Vec<Got>), String> {
        let folder = self.folder.join(seed.to_string());
        fs::create_dir(&folder).expect("a folder for the run");
        let socket = folder.join("server");
        let listener = UnixListener::bind(&socket).expect("a socket for the server");
        for (i, ask) in asks.iter().enumerate() {
            fs::write(folder.join(format!("ask{i}")), &ask.seen.content).expect("a file");
        }
        let mut command = crate::client(&self.program).map_err(|e| e.to_string())?;
        command.env_clear().current_dir(&folder);
        match self.kind {
            Kind::Curl => command.args(curl(asks)),
            Kind::Go => command.arg("server").args(go(asks)),
        };
        let (talks, output) = std::thread::scope(|scope| {
            let talks = scope.spawn(|| serve(&listener, late));
            let output = command.output().expect("the client runs");
            // A connection without a request ends the server.
            drop(UnixStream::connect(&socket));
            (talks.join().expect("the server runs"), output)
        });
        let words = String::from_utf8_lossy(&output.stdout);
        let got = words.lines().enumerate().map(|(i, line)| {
            let (status, said) = line.split_once(' ').unwrap_or_default();
            Got {
                status: status.parse().unwrap_or_default(),
                seen: Seen::read(said),
                // curl makes no file when there is no content.
                content: fs::read(folder.join(format!("got{i}"))).unwrap_or_default(),
            }
        });
        let got = got.collect();
        fs::remove_dir_all(&folder).expect("the folder of the run goes");
        if output.status.success() {
            Ok((talks, got))
        } else {
            Err(String::from_utf8_lossy(&output.stderr).into_owned())
        }
    }
}

impl Drop for Tool {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.folder);
    }
}

/// One argument from its parts.
fn join(parts: &[&[u8]]) -> OsString {
    OsString::from_vec(parts.concat())
}

fn curl(asks: &[Ask]) -> Vec<OsString> {
    let mut all: Vec<OsString> = vec!["-q".into()];
    for (i, ask) in asks.iter().enumerate() {
        if i > 0 {
            all.push("--next".into());
        }
        let plain = "-sS -g --path-as-is --http1.1 --unix-socket server --expect100-timeout 60";
        all.extend(plain.split(' ').map(OsString::from));
        all.extend(["-w", "%{http_code} %header{seen}\\n", "-o"].map(OsString::from));
        // For HEAD curl would write the head there.
        let head = ask.seen.method == b"HEAD";
        all.push(if head {
            "/dev/null".into()
        } else {
            format!("got{i}").into()
        });
        // Without these it adds fields of its own.
        for name in ["User-Agent:", "Accept:", "Content-Type:"] {
            all.extend(["-H".into(), name.into()]);
        }
        for (name, value) in ask.lines() {
            // This is how curl is told of an empty value.
            let line = if value.is_empty() {
                join(&[&name, b";"])
            } else {
                join(&[&name, b": ", &value])
            };
            all.extend(["-H".into(), line]);
        }
        if ask.chunked {
            all.extend(["-H", "Transfer-Encoding: chunked"].map(OsString::from));
        }
        if !ask.seen.content.is_empty() {
            all.extend(["--data-binary".into(), format!("@ask{i}").into()]);
        }
        if head {
            all.push("--head".into());
        } else {
            all.extend(["-X".into(), join(&[&ask.seen.method])]);
        }
        all.push(join(&[b"http://", AUTHORITY.as_bytes(), &ask.seen.target]));
    }
    all
}

fn go(asks: &[Ask]) -> Vec<OsString> {
    let of = |(i, ask): (usize, &Ask)| {
        let framing = if ask.chunked { "chunked" } else { "length" };
        let lines = ask.lines();
        let lines = lines.iter().flat_map(|(n, v)| [n, &b":"[..], v, b"\n"]);
        [
            join(&[&ask.seen.method]),
            join(&[&ask.seen.target]),
            framing.into(),
            format!("ask{i}").into(),
            join(&lines.collect::<Vec<_>>()),
        ]
    };
    asks.iter().enumerate().flat_map(of).collect()
}

/// Serves one connection after the other, up to one without a request.
fn serve(listener: &UnixListener, late: bool) -> Vec<Talk> {
    let mut talks = Vec::new();
    for stream in listener.incoming().flatten() {
        let talk = answer(stream, late);
        if talk.sent.is_empty() {
            break;
        }
        talks.push(talk);
    }
    talks
}

fn answer(mut stream: UnixStream, late: bool) -> Talk {
    let mut server = Server::new(late);
    let mut sent = Vec::new();
    let mut written = 0;
    let mut octets = [0; 4096];
    while !server.closed() {
        let length = stream.read(&mut octets).unwrap_or(0);
        if length == 0 {
            server.finish();
        } else {
            sent.extend_from_slice(&octets[..length]);
            server.send(&octets[..length]);
        }
        let output = server.output();
        // A client that has closed takes nothing more.
        let _ = stream.write_all(&output[written..]);
        written = output.len();
        if length == 0 {
            break;
        }
    }
    Talk::new(sent, server.output())
}

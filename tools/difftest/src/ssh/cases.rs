//! What every real client is asked to do, and what must come of it.

use std::time::Duration;

use super::cipher::{self, CIPHERS, MACS};
use super::keys::KEXES;

pub const USER: &str = "someone";
pub const PASSWORD: &str = "a word";

/// A command that never reads its input.
pub const DEAF: &str = "sleep infinity";
/// The octets in each packet to a session that isn't read.
pub const SMALL: usize = 100;

/// What the client logs in with.
#[derive(Clone, Copy)]
pub enum Login {
    /// The keys in the files of these names, one after the other.
    Keys(&'static [&'static str]),
    Password(&'static str),
}

/// What it asks for in its session.
#[derive(Clone, Copy)]
pub enum Use {
    Exec(&'static str),
    Shell,
    Subsystem(&'static str),
}

impl Use {
    /// What follows the server's name in the client's command.
    pub const fn words(self) -> Option<&'static str> {
        match self {
            Self::Exec(words) | Self::Subsystem(words) => Some(words),
            Self::Shell => None,
        }
    }
}

/// How the client must end, and what it must print.
#[derive(Clone)]
pub enum Expect {
    Exit {
        status: i32,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
    /// The program was ended by a signal.
    Killed,
    /// The server did not let the client in.
    Refused,
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "each switches one thing on by itself"
)]
#[derive(Clone)]
pub struct Case {
    pub name: String,
    /// The user's name as the client writes it.
    pub user: String,
    pub login: Login,
    /// Whether the server asks for two keys.
    pub two_keys: bool,
    pub wants: Use,
    pub input: Vec<u8>,
    /// How long the client's input stays open after that.
    pub pause: Duration,
    pub expect: Expect,
    pub kex: &'static str,
    pub cipher: &'static str,
    pub mac: &'static str,
    /// Whether the server offers strict key exchange. The clients all do.
    pub strict: bool,
    /// Whether the server sends its KEXINIT without waiting for the client's.
    pub begins: bool,
    /// After how many octets each side exchanges keys again.
    pub server_rekeys: Option<u64>,
    pub client_rekeys: Option<u64>,
    /// Whether the client asks if the server is still there. All of them give
    /// up after three questions a second apart without an answer.
    pub alive: bool,
    /// Whether the server asks the client the same.
    pub server_asks: bool,
    /// Sessions at once in one connection.
    pub many: usize,
    /// The octets in small packets that another session of the connection gets
    /// first, which runs [`DEAF`]. They are all of its window.
    pub unread: u32,
}

fn exit(status: i32, stdout: &[u8], stderr: &[u8]) -> Expect {
    let (stdout, stderr) = (stdout.to_vec(), stderr.to_vec());
    Expect::Exit {
        status,
        stdout,
        stderr,
    }
}

/// `words` run after a login by key.
fn exec(name: &str, words: &'static str, input: &[u8], expect: Expect) -> Case {
    Case {
        name: name.to_owned(),
        user: USER.to_owned(),
        two_keys: false,
        login: Login::Keys(&["user"]),
        wants: Use::Exec(words),
        input: input.to_vec(),
        pause: Duration::ZERO,
        expect,
        kex: KEXES[0],
        cipher: cipher::CHACHA,
        mac: cipher::SHA256,
        strict: true,
        begins: true,
        server_rekeys: None,
        client_rekeys: None,
        alive: false,
        server_asks: false,
        many: 1,
        unread: 0,
    }
}

/// `cat`, with `input` going in and coming back.
fn echo(name: &str, input: &[u8]) -> Case {
    exec(name, "cat", input, exit(0, input, b""))
}

/// A command that prints on both streams and ends with a status of its own.
fn run(name: &str) -> Case {
    let words = "echo out; echo err >&2; exit 3";
    exec(name, words, b"", exit(3, b"out\n", b"err\n"))
}

/// RFC 4254 section 5: "Channels are flow-controlled." A session whose program
/// doesn't read holds up no other one.
pub fn beside_unread() -> Case {
    Case {
        // OpenSSH's window.
        unread: 2 << 20,
        ..echo("beside a session that isn't read", b"still there")
    }
}

/// Each way of using the server, under one choice of algorithms.
fn uses(much: &[u8]) -> Vec<Case> {
    vec![
        run("key"),
        Case {
            login: Login::Password(PASSWORD),
            ..run("password")
        },
        Case {
            login: Login::Password("another word"),
            expect: Expect::Refused,
            ..run("wrong password")
        },
        Case {
            login: Login::Keys(&["stranger"]),
            expect: Expect::Refused,
            ..run("wrong key")
        },
        Case {
            login: Login::Keys(&["user", "second"]),
            two_keys: true,
            ..run("two keys")
        },
        Case {
            two_keys: true,
            expect: Expect::Refused,
            ..run("one key for two")
        },
        Case {
            user: "SomeOne".to_owned(),
            ..run("name in other letters")
        },
        Case {
            wants: Use::Shell,
            input: b"echo one\necho two >&2\nexit 7\n".to_vec(),
            expect: exit(7, b"one\n", b"two\n"),
            ..run("shell")
        },
        Case {
            wants: Use::Subsystem("sftp"),
            ..echo("subsystem", b"to and fro")
        },
        exec("killed", "kill -TERM $$", b"", Expect::Killed),
        echo("empty input", b""),
        echo("full windows both ways", much),
        exec("full window in", "wc -c", much, exit(0, b"2400000\n", b"")),
        exec(
            "full window out",
            "head -c 2400000 /dev/zero",
            b"",
            exit(0, &vec![0; 2_400_000], b""),
        ),
        exec("ends with input left", "exit 4", much, exit(4, b"", b"")),
        Case {
            alive: true,
            pause: Duration::from_secs(5),
            ..echo("client asks", b"still there")
        },
        Case {
            server_asks: true,
            pause: Duration::from_secs(5),
            ..echo("server asks", b"still here")
        },
        Case {
            many: 8,
            ..echo("many sessions", &much[..400_000])
        },
        beside_unread(),
    ]
}

/// Each choice of algorithms, with keys exchanged once and often.
fn algorithms(much: &[u8]) -> Vec<Case> {
    let mut cases = Vec::new();
    for (cipher, mac) in CIPHERS
        .into_iter()
        .flat_map(|cipher| MACS.map(|mac| (cipher, mac)))
    {
        // Only aes128-ctr has a MAC of its own to choose.
        if cipher != cipher::CTR && mac != cipher::SHA256 {
            continue;
        }
        for strict in [true, false] {
            let name = |what: &str| format!("{what}, {cipher}, {mac}, strict {strict}");
            let suite = |case| Case {
                cipher,
                mac,
                strict,
                ..case
            };
            cases.extend(KEXES.map(|kex| Case {
                kex,
                begins: false,
                ..suite(run(&name(kex)))
            }));
            cases.push(Case {
                client_rekeys: Some(300_000),
                ..suite(echo(&name("client rekeys"), much))
            });
            cases.push(Case {
                server_rekeys: Some(300_000),
                ..suite(echo(&name("server rekeys"), much))
            });
            cases.push(Case {
                client_rekeys: Some(300_000),
                server_rekeys: Some(300_000),
                ..suite(echo(&name("both rekey"), much))
            });
        }
    }
    cases
}

pub fn all() -> Vec<Case> {
    // More than any window, and no two parts of it alike.
    let much: Vec<u8> = (0u32..600_000).flat_map(u32::to_be_bytes).collect();
    let mut cases = uses(&much);
    cases.extend(algorithms(&much));
    cases
}

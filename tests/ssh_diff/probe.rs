//! Odd input sent to an SSH server over TCP, and what the server answers
//! as far as anyone sees it before keys are installed: lines of text, the
//! number of each packet, DISCONNECT's reason and text, and whether it
//! closed the connection.

use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::time::Duration;

/// One thing a server sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    /// A line of text, without its line ending.
    Line(String),
    /// A packet other than DISCONNECT: its message number.
    Packet(u8),
    /// SSH_MSG_DISCONNECT.
    Disconnect { reason: u32, description: String },
    /// Bytes that are neither.
    Unreadable(Vec<u8>),
}

/// Everything a server sent after its version line, and whether it closed
/// the connection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    pub replies: Vec<Reply>,
    pub closed: bool,
}

/// What to send once the server's version line has come.
pub struct Probe {
    pub name: String,
    pub input: Vec<u8>,
    /// Whether to end the input once it is sent.
    pub finish: bool,
    /// How long the server may stay quiet before the probe stops waiting.
    pub quiet: Duration,
}

impl Probe {
    fn new(name: impl Into<String>, input: Vec<u8>) -> Probe {
        Probe {
            name: name.into(),
            input,
            finish: false,
            quiet: Duration::from_secs(2),
        }
    }

    /// Sends the probe to `address` and reads the answer.
    pub fn run(&self, address: &str) -> Answer {
        let mut stream = TcpStream::connect(address).unwrap();
        stream.set_nodelay(true).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(10)))
            .unwrap();
        let mut byte = [0];
        loop {
            stream.read_exact(&mut byte).unwrap();
            if byte[0] == b'\n' {
                break;
            }
        }
        stream.write_all(&self.input).unwrap();
        if self.finish {
            stream.shutdown(Shutdown::Write).unwrap();
        }
        stream.set_read_timeout(Some(self.quiet)).unwrap();
        let mut received = Vec::new();
        let mut chunk = [0; 4096];
        let closed = loop {
            match stream.read(&mut chunk) {
                Ok(0) => break true,
                Ok(n) => received.extend_from_slice(&chunk[..n]),
                Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {
                    break false;
                }
                // A server that closes with input unread resets.
                Err(e) if e.kind() == ErrorKind::ConnectionReset => break true,
                Err(e) => panic!("{}: {e}", self.name),
            }
        };
        Answer {
            replies: replies(&received),
            closed,
        }
    }
}

/// Splits what a server sent into lines and unencrypted packets.
fn replies(mut bytes: &[u8]) -> Vec<Reply> {
    let mut replies = Vec::new();
    while !bytes.is_empty() {
        let length = bytes
            .get(..4)
            .map(|b| u32::from_be_bytes(b.try_into().unwrap()) as usize);
        match length {
            Some(length) if length <= 35000 && bytes.len() >= 4 + length && length >= 2 => {
                let padding = usize::from(bytes[4]);
                let payload = &bytes[5..(4 + length).saturating_sub(padding).max(5)];
                replies.push(packet(payload));
                bytes = &bytes[4 + length..];
            }
            _ => match bytes.iter().position(|&b| b == b'\n') {
                Some(end) => {
                    let line = &bytes[..end];
                    let line = line.strip_suffix(b"\r").unwrap_or(line);
                    replies.push(Reply::Line(String::from_utf8_lossy(line).into_owned()));
                    bytes = &bytes[end + 1..];
                }
                None => {
                    replies.push(Reply::Unreadable(bytes.to_vec()));
                    break;
                }
            },
        }
    }
    replies
}

fn packet(payload: &[u8]) -> Reply {
    match payload {
        [1, rest @ ..] if rest.len() >= 8 => {
            let reason = u32::from_be_bytes(rest[..4].try_into().unwrap());
            let length = u32::from_be_bytes(rest[4..8].try_into().unwrap()) as usize;
            let text = rest.get(8..8 + length).unwrap_or_default();
            Reply::Disconnect {
                reason,
                description: String::from_utf8_lossy(text).into_owned(),
            }
        }
        [number, ..] => Reply::Packet(*number),
        [] => Reply::Unreadable(Vec::new()),
    }
}

/// An unencrypted packet around `payload`, padded to eight bytes with at
/// least four bytes of padding, or with exactly `padding` bytes.
fn framed(payload: &[u8], padding: Option<usize>) -> Vec<u8> {
    let least = 8 - (5 + payload.len()) % 8;
    let padding = padding.unwrap_or(if least < 4 { least + 8 } else { least });
    let mut packet = ((1 + payload.len() + padding) as u32)
        .to_be_bytes()
        .to_vec();
    packet.push(padding as u8);
    packet.extend_from_slice(payload);
    packet.extend(std::iter::repeat_n(0, padding));
    packet
}

fn string(bytes: &[u8]) -> Vec<u8> {
    [&(bytes.len() as u32).to_be_bytes()[..], bytes].concat()
}

/// A KEXINIT offering `kex` with algorithms the server has for the rest.
fn kexinit(kex: impl AsRef<[u8]>) -> Vec<u8> {
    let mut payload = vec![20];
    payload.extend_from_slice(&[0x11; 16]);
    for list in [
        kex.as_ref(),
        b"ssh-ed25519",
        b"aes128-ctr",
        b"aes128-ctr",
        b"hmac-sha2-256",
        b"hmac-sha2-256",
        b"none",
        b"none",
        b"",
        b"",
    ] {
        payload.extend(string(list));
    }
    payload.extend_from_slice(&[0, 0, 0, 0, 0]);
    framed(&payload, None)
}

const VERSION: &[u8] = b"SSH-2.0-probe_1.0\r\n";
const STRICT: &str = "curve25519-sha256,kex-strict-c-v00@openssh.com";
const GEX: &str = "diffie-hellman-group-exchange-sha256";

/// The probes: version lines that scanners and brute-force clients send
/// and some that no client should; packets whose framing is broken;
/// messages strict key exchange does not allow; and group exchange
/// requests out of order.
pub fn probes() -> Vec<Probe> {
    let mut probes = Vec::new();
    for line in [
        &b"SSH-2.0-libssh-0.6.3"[..],
        b"SSH-2.0-libssh_0.10.6",
        b"SSH-2.0-JSCH-0.1.54",
        b"SSH-2.0-JSCH_0.2.21",
        b"SSH-2.0-sshlib-0.1",
        b"SSH-2.0-Nmap-SSH2-Hostkey",
        b"SSH-2.0-OpenSSH-keyscan",
        b"SSH-2.0-Go",
        b"SSH-2.0-paramiko_3.4.0",
        b"SSH-2.0-PUTTY",
        b"SSH-2.0-ZGrab ZGrab SSH Survey",
        b"SSH-2.0-AsyncSSH_2.14.2",
        b"SSH-2.0-OpenSSH_7.4",
        b"SSH-2.0-dropbear_2020.81",
        b"SSH-1.99-Cisco-1.25",
        b"SSH-1.5-x",
        b"SSH-3.0-x",
        b"SSH-2.0-",
        b"SSH-2.0- x",
        b"SSH- 2.0-x",
        b"SSH-+2.0-x",
        b"SSH-2.00-x",
        b"SSH-2.0x-y",
        b"SSH-2-x",
        b"SSH--1.0-x",
        b"SSH-2.0-a\tb",
        b"SSH-2.0-\xc3\xa9",
        b"hello",
        b"SSH-2.0-Probe-x",
        b"SSH-2.0-x_SSH_Version_Mapper",
        b"SSH-2.0-x\rb",
        b"SSH-2.0-x\0",
        b"SSH-2.0-x \xff\xfe",
        b"SSH-2.0-\xff",
    ] {
        probes.push(Probe::new(
            format!("version {:?}", String::from_utf8_lossy(line)),
            [line, b"\r\n"].concat(),
        ));
    }
    // Longer than RFC 4253's 255 bytes; up to 8192 bytes of text, the
    // most OpenSSH reads, and one byte past it.
    for text in [300, 8192, 8193] {
        let mut line = b"SSH-2.0-".to_vec();
        line.resize(text, b'x');
        probes.push(Probe::new(
            format!("version of {text} bytes"),
            [&line[..], b"\r\n"].concat(),
        ));
    }
    // Lines that have not ended: whether the server answers before the
    // LF comes, or waits for it.
    let unended = |text: usize, start: &[u8]| {
        let mut line = start.to_vec();
        line.resize(text, b'x');
        line
    };
    for (name, input) in [
        ("8192 bytes of a version line", unended(8192, b"SSH-2.0-")),
        ("8193 bytes of a version line", unended(8193, b"SSH-2.0-")),
        ("2000 bytes of a line that is not one", unended(2000, b"")),
        ("8193 bytes of a line that is not one", unended(8193, b"")),
        (
            "a version line with CR, then a byte",
            b"SSH-2.0-x\rb".to_vec(),
        ),
        ("a version line with CR", b"SSH-2.0-x\r".to_vec()),
        (
            "a version line with two CRs, then a byte",
            b"SSH-2.0-x\r\rb".to_vec(),
        ),
        ("a version line with two CRs", b"SSH-2.0-x\r\r".to_vec()),
        (
            "8192 bytes of a version line with CR",
            [&unended(8192, b"SSH-2.0-")[..], b"\r"].concat(),
        ),
        (
            "a line that is not one with CR, then a byte",
            b"hello\rx".to_vec(),
        ),
        ("a line that is not one with NUL", b"hel\0lo".to_vec()),
    ] {
        probes.push(Probe::new(format!("unended: {name}"), input));
    }
    // How a line may end, and what may come before the version line.
    let crs = [&b"SSH-2.0-x"[..], &[b'\r'; 40_000], b"\n"].concat();
    for (name, input) in [
        ("two CRs", b"SSH-2.0-x\r\r\n".to_vec()),
        ("40000 CRs, more than a packet", crs),
        ("LF alone", b"SSH-2.0-OpenSSH_9.6\n".to_vec()),
        ("an empty line first", b"\r\nSSH-2.0-x\r\n".to_vec()),
        ("two version lines", b"SSH-2.0-a\r\nSSH-2.0-b\r\n".to_vec()),
        ("SSH- alone", b"SSH-\r\n".to_vec()),
        ("a tab before the software", b"SSH-2.0-\tx\r\n".to_vec()),
    ] {
        probes.push(Probe::new(format!("ending: {name}"), input));
    }
    let after_version = |input: &[u8]| [VERSION, input].concat();
    for (name, input) in [
        ("length 0xffffffff", [&[0xff; 4][..], &[0; 12]].concat()),
        ("length 0", vec![0; 16]),
        (
            "length 40000",
            [&40000u32.to_be_bytes()[..], &[0; 12]].concat(),
        ),
        (
            "padding of 3",
            framed(&[&[2][..], &string(b"ab")].concat(), Some(3)),
        ),
        (
            "length not a multiple of the block",
            [&[0, 0, 0, 13, 4, 2][..], &[0; 11]].concat(),
        ),
        (
            "message 0",
            [kexinit("curve25519-sha256"), framed(&[0], None)].concat(),
        ),
        (
            "strict, then IGNORE",
            [
                kexinit(STRICT),
                framed(&[&[2][..], &string(b"x")].concat(), None),
            ]
            .concat(),
        ),
        (
            "strict group exchange, then message 30",
            [
                kexinit(&format!("{GEX},kex-strict-c-v00@openssh.com")),
                framed(&[&[30][..], &2048u32.to_be_bytes()].concat(), None),
            ]
            .concat(),
        ),
        (
            "strict, then a user authentication request",
            [
                kexinit(STRICT),
                framed(&[&[50][..], &string(b"x")].concat(), None),
            ]
            .concat(),
        ),
        (
            "IGNORE, then strict",
            [
                framed(&[&[2][..], &string(b"x")].concat(), None),
                kexinit(STRICT),
            ]
            .concat(),
        ),
        (
            "not strict, then IGNORE",
            [
                kexinit("curve25519-sha256"),
                framed(&[&[2][..], &string(b"x")].concat(), None),
            ]
            .concat(),
        ),
        (
            "not strict, then a user authentication request",
            [
                kexinit("curve25519-sha256"),
                framed(&[&[50][..], &string(b"x")].concat(), None),
            ]
            .concat(),
        ),
        (
            "not strict, then message 200",
            [kexinit("curve25519-sha256"), framed(&[200], None)].concat(),
        ),
        ("no key exchange in common", kexinit("none-such")),
    ] {
        probes.push(Probe::new(name, after_version(&input)));
    }
    // Messages out of place during the first exchange, and PING and PONG,
    // which the server reads at any time but during a strict exchange.
    let not_strict = || kexinit("curve25519-sha256");
    let ping = framed(&[&[192][..], &string(b"abc")].concat(), None);
    let pong = framed(&[&[193][..], &string(b"abc")].concat(), None);
    let service = framed(&[&[5][..], &string(b"ssh-userauth")].concat(), None);
    for (name, input) in [
        (
            "not strict, then PING",
            [not_strict(), ping.clone()].concat(),
        ),
        ("not strict, then PONG", [not_strict(), pong].concat()),
        (
            "PING, then not strict",
            [ping.clone(), not_strict()].concat(),
        ),
        ("PING, then strict", [ping, kexinit(STRICT)].concat()),
        (
            "not strict, then PING without its data",
            [not_strict(), framed(&[192], None)].concat(),
        ),
        (
            "not strict, then a service request",
            [not_strict(), service.clone()].concat(),
        ),
        (
            "a service request, then not strict",
            [service, not_strict()].concat(),
        ),
        (
            "not strict, then EXT_INFO",
            [not_strict(), framed(&[7, 0, 0, 0, 0], None)].concat(),
        ),
        (
            "not strict, then KEXINIT again",
            [not_strict(), not_strict()].concat(),
        ),
        (
            "not strict, then a KEXINIT with no fields",
            [not_strict(), framed(&[20], None)].concat(),
        ),
        (
            "not strict, then NEWKEYS",
            [not_strict(), framed(&[21], None)].concat(),
        ),
        (
            "not strict, then message 49",
            [not_strict(), framed(&[49], None)].concat(),
        ),
        (
            "group exchange, then message 30",
            [
                kexinit(GEX),
                framed(&[&[30][..], &2048u32.to_be_bytes()].concat(), None),
            ]
            .concat(),
        ),
    ] {
        probes.push(Probe::new(name, after_version(&input)));
    }
    // Packets longer than RFC 4253's 35000 bytes, up to OpenSSH's
    // PACKET_MAX_SIZE of 256 KiB, and one past it.
    let ignore = |len: usize| framed(&[&[2][..], &string(&vec![0; len])].concat(), None);
    let names = (0..6000).map(|i| format!("x{i:05}")).collect::<Vec<_>>();
    for (name, input) in [
        ("an IGNORE of 40000 bytes", ignore(40_000)),
        ("an IGNORE of 262000 bytes", ignore(262_000)),
        (
            "not strict, then an IGNORE of 40000 bytes",
            [not_strict(), ignore(40_000)].concat(),
        ),
        (
            "a KEXINIT of 42000 bytes",
            kexinit(format!("curve25519-sha256,{}", names.join(","))),
        ),
        // OpenSSH reads each name-list as a C string and splits it at
        // the commas, up to the first empty entry (`match_list`), so
        // entries that are not RFC 4251 names match nothing and the
        // exchange goes on, but a list that starts with a comma matches
        // nothing at all.
        ("a list ending in a comma", kexinit("curve25519-sha256,")),
        (
            "a list ending in ext-info-c and a comma",
            kexinit("curve25519-sha256,ext-info-c,"),
        ),
        (
            "a list starting with a comma",
            kexinit(",curve25519-sha256"),
        ),
        ("empty names in a list", kexinit("curve25519-sha256,,x")),
        ("a name with a space", kexinit("curve25519-sha256,a b")),
        (
            "a name of 70 bytes",
            kexinit(format!("curve25519-sha256,{}", "a".repeat(70))),
        ),
        (
            "a name that is not UTF-8",
            kexinit(&b"curve25519-sha256,\xff"[..]),
        ),
        ("a name with two @", kexinit("curve25519-sha256,a@b@c")),
        ("a list ending in NUL", kexinit(&b"curve25519-sha256\0"[..])),
        (
            "a list with NUL inside",
            kexinit(&b"curve25519-sha256\0,x"[..]),
        ),
        (
            "length 262148",
            [&262_148u32.to_be_bytes()[..], &[0; 12]].concat(),
        ),
    ] {
        probes.push(Probe::new(name, after_version(&input)));
    }
    let mut truncated = Probe::new(
        "a packet cut short, then the end of input",
        after_version(&[&100u32.to_be_bytes()[..], &[0; 20]].concat()),
    );
    truncated.finish = true;
    probes.push(truncated);
    for (min, preferred, max) in [(2000, 1500, 8192), (2048, 9000, 8500), (3100, 3100, 3500)] {
        let request = [
            &[34][..],
            &u32::to_be_bytes(min),
            &u32::to_be_bytes(preferred),
            &u32::to_be_bytes(max),
        ]
        .concat();
        probes.push(Probe::new(
            format!("group exchange request {min} {preferred} {max}"),
            after_version(&[kexinit(GEX), framed(&request, None)].concat()),
        ));
    }
    probes
}

/// Clients that never authenticate, waited on past the login grace time:
/// one that sends nothing, and one that stops after its version line.
pub fn silent() -> Vec<Probe> {
    [
        ("nothing", Vec::new()),
        ("a version line", VERSION.to_vec()),
    ]
    .into_iter()
    .map(|(name, input)| Probe {
        name: format!("{name}, then silence"),
        input,
        finish: false,
        quiet: Duration::from_secs(125),
    })
    .collect()
}

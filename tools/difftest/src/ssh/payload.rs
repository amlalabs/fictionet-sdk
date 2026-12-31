//! The octets of each step's message.

use num_bigint::BigUint;

use super::fields::Writer;
use super::keys;
use super::step::{Ask, Kind, Login, Method, Port, Reply, Run, Share, Step};
use super::wire::{Suite, Wire};

const LOOPBACK: &[u8] = b"127.0.0.1";

impl Port {
    /// The port's number, when the server picked `picked` last.
    pub const fn number(self, picked: u32) -> u32 {
        match self {
            Self::Low => 9,
            Self::First => 7001,
            Self::Second => 7002,
            Self::Picked => picked,
        }
    }
}

impl Step {
    /// The payload; `recipient` is the server's number of the channel, and
    /// `picked` the port that the server picked.
    pub fn payload(
        &self,
        wire: &Wire,
        suite: Suite,
        login: &Login,
        recipient: u32,
        picked: u32,
    ) -> Vec<u8> {
        let written = match *self {
            Self::KexInit {
                strict,
                follows,
                lacks,
            } => kexinit(suite, strict, follows, lacks),
            Self::DhInit(share) => Writer::message(30).mpint(&value(share, wire, suite)),
            Self::NewKeys => Writer::message(21),
            Self::Ignore => Writer::message(2).string(b"nothing"),
            Self::Debug => (Writer::message(4).boolean(false))
                .string(b"nothing")
                .string(b""),
            Self::Unimplemented => Writer::message(3).uint32(0),
            Self::Disconnect => (Writer::message(1).uint32(11)).string(b"").string(b""),
            Self::Unknown(number) => Writer::message(number).string(b"anything"),
            Self::ServerOnly(number) => server_only(number),
            Self::Service(name) => Writer::message(5).string(name.as_bytes()),
            Self::Auth {
                user,
                service,
                method,
            } => auth(wire, login, user, service, method),
            _ => self.connection(recipient, picked),
        };
        written.0
    }

    /// The messages of RFC 4254.
    fn connection(&self, recipient: u32, picked: u32) -> Writer {
        let start = |number| Writer::message(number).uint32(recipient);
        match *self {
            Self::Global { ask, want_reply } => {
                let start = |name: &[u8]| Writer::message(80).string(name).boolean(want_reply);
                match ask {
                    Ask::Forward(Port::Picked) => {
                        start(b"tcpip-forward").string(LOOPBACK).uint32(0)
                    }
                    Ask::Forward(port) => {
                        (start(b"tcpip-forward").string(LOOPBACK)).uint32(port.number(picked))
                    }
                    Ask::Cancel(port) => (start(b"cancel-tcpip-forward").string(LOOPBACK))
                        .uint32(port.number(picked)),
                    Ask::Unknown => start(b"nothing@fictionet.com"),
                }
            }
            Self::Open {
                channel,
                kind,
                window,
                most,
            } => open(channel, kind, window, most, picked),
            Self::Run(_, run) => {
                let name: &[u8] = match run {
                    Run::Subsystem | Run::NoSubsystem => b"subsystem",
                    _ => b"exec",
                };
                let head = start(98).string(name).boolean(true);
                head.string(run.command().as_bytes())
            }
            Self::Request { want_reply, .. } => {
                (start(98).string(b"nothing@fictionet.com")).boolean(want_reply)
            }
            Self::Env(_) => (start(98).string(b"env").boolean(true))
                .string(b"NAME")
                .string(b"value"),
            Self::WindowChange(_) => (start(98).string(b"window-change").boolean(false))
                .uint32(80)
                .uint32(24)
                .uint32(0)
                .uint32(0),
            Self::Data { len, fill, .. } => start(94).string(&vec![fill; len as usize]),
            Self::Extended { code, len, .. } => {
                start(95).uint32(code).string(&vec![b'x'; len as usize])
            }
            Self::Adjust(_, octets) => start(93).uint32(octets),
            Self::Eof(_) => start(96),
            Self::Close(_) => start(97),
            Self::Unasked(_, reply) => match reply {
                Reply::Global(good) => Writer::message(if good { 81 } else { 82 }),
                Reply::Channel(good) => start(if good { 99 } else { 100 }),
                Reply::Open(true) => start(91).uint32(0).uint32(1000).uint32(1000),
                Reply::Open(false) => start(92).uint32(1).string(b"").string(b""),
            },
            _ => unreachable!("{self:?} is no message of a channel"),
        }
    }
}

fn kexinit(suite: Suite, strict: bool, follows: bool, lacks: Option<usize>) -> Writer {
    let Suite { kex, cipher, mac } = suite;
    let lists = [
        kex,
        "ssh-ed25519",
        cipher,
        cipher,
        mac,
        mac,
        "none",
        "none",
        "",
        "",
    ];
    let start = Writer::message(20).raw(&[7; 16]);
    let write = |to: Writer, (place, &name): (usize, &&str)| {
        let name = if lacks == Some(place) {
            "nothing@fictionet.com"
        } else {
            name
        };
        let mut names = vec![name];
        if place == 0 && strict {
            names.push("kex-strict-c-v00@openssh.com");
        }
        to.names(&names)
    };
    let written = lists.iter().enumerate().fold(start, write);
    written.boolean(follows).uint32(0)
}

fn value(share: Share, wire: &Wire, suite: Suite) -> BigUint {
    let prime = keys::prime(suite.group());
    match share {
        Share::Good => wire.public(),
        Share::Zero => BigUint::ZERO,
        Share::One => BigUint::from(1u8),
        Share::Last => prime - 1u8,
        Share::Prime => prime,
    }
}

/// `SERVICE_ACCEPT`, `KEXDH_REPLY` or `USERAUTH_SUCCESS`.
fn server_only(number: u8) -> Writer {
    let start = Writer::message(number);
    match number {
        6 => start.string(b"ssh-userauth"),
        31 => start.string(b"key").string(b"\x01").string(b"signature"),
        _ => start,
    }
}

/// RFC 4252 sections 5, 7 and 8.
fn auth(wire: &Wire, login: &Login, user: bool, service: bool, method: Method) -> Writer {
    let user = if user { &login.user } else { "no-such-user" };
    let service: &[u8] = if service {
        b"ssh-connection"
    } else {
        b"nothing@fictionet.com"
    };
    let start = Writer::message(50).string(user.as_bytes()).string(service);
    let key = match method {
        Method::QueryStranger | Method::SignedStranger => &login.stranger,
        _ => &login.key,
    };
    let blob = keys::blob(&key.verifying_key());
    let with_key = |start: Writer, signed| {
        let head = start.string(b"publickey").boolean(signed);
        head.string(keys::ED25519).string(&blob)
    };
    match method {
        Method::None => start.string(b"none"),
        Method::Password => (start.string(b"password").boolean(false)).string(b"not the password"),
        Method::Unknown => start.string(b"nothing@fictionet.com"),
        Method::Query | Method::QueryStranger => with_key(start, false),
        Method::Signed | Method::SignedStranger | Method::SignedWrong => {
            let request = with_key(start, true);
            let mut signed = Writer::default().string(&wire.session).raw(&request.0).0;
            if method == Method::SignedWrong {
                signed.push(0);
            }
            request.string(&keys::sign(key, &signed))
        }
    }
}

/// RFC 4254 sections 5.1 and 7.2; `picked` is as in [`Step::payload`].
fn open(channel: u32, kind: Kind, window: u32, most: u32, picked: u32) -> Writer {
    let name: &[u8] = match kind {
        Kind::Session => b"session",
        Kind::Forward(_) => b"direct-tcpip",
        Kind::Unknown => b"nothing@fictionet.com",
    };
    let head = Writer::message(90).string(name).uint32(channel);
    let head = head.uint32(window).uint32(most);
    let Kind::Forward(port) = kind else {
        return head;
    };
    let to = head.string(LOOPBACK).uint32(port.number(picked));
    to.string(LOOPBACK).uint32(9)
}

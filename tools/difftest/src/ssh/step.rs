//! What the scripted client can do, one message at a time.

use ed25519_dalek::SigningKey;

/// The value that the client offers in `KEXDH_INIT`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Share {
    Good,
    Zero,
    One,
    /// The prime less one.
    Last,
    Prime,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    None,
    /// A password that is not the user's.
    Password,
    /// Asks whether the user's own key would do.
    Query,
    /// Asks the same for a key the server does not know.
    QueryStranger,
    Signed,
    /// Signed with the user's key, but not over this request.
    SignedWrong,
    SignedStranger,
    /// A method that nothing knows.
    Unknown,
}

/// A program that the client asks for. What it prints is worked out in
/// `judge`, from the client's input alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run {
    Cat,
    Count,
    Zeros(u32),
    Exit(u8),
    Stderr,
    Kill,
    /// The subsystem `sftp`, which is `cat` here.
    Subsystem,
    /// A subsystem that the server does not have.
    NoSubsystem,
}

/// A message with a reply that nothing asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    Global(bool),
    Channel(bool),
    Open(bool),
}

/// A port of the machine that the server runs on. All servers have it for
/// themselves, so only what the client forwards listens there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Port {
    /// One that only a privileged user may have.
    Low,
    First,
    Second,
    /// Any that is free, when it is to be forwarded. After that, the one that
    /// the server picked last.
    Picked,
}

/// What a global request is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ask {
    Forward(Port),
    Cancel(Port),
    /// Nothing that anybody knows.
    Unknown,
}

/// The number of the channel for the far end of a connection: what the
/// client sends into its channel `n` to a port that it had forwarded comes
/// back in the channel `far(n)`, and the other way round.
pub const fn far(channel: u32) -> u32 {
    channel + 1000
}

/// What a channel is opened for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Session,
    /// A connection to a port of the server's machine.
    Forward(Port),
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// `lacks` is the place of a name-list without a name that the server
    /// knows; `follows` says that a guessed packet comes next.
    KexInit {
        strict: bool,
        follows: bool,
        lacks: Option<usize>,
    },
    DhInit(Share),
    NewKeys,
    Ignore,
    Debug,
    Unimplemented,
    Disconnect,
    /// A message number without a meaning here.
    Unknown(u8),
    /// A message that only servers send.
    ServerOnly(u8),
    Service(&'static str),
    Auth {
        user: bool,
        service: bool,
        method: Method,
    },
    Global {
        ask: Ask,
        want_reply: bool,
    },
    Open {
        channel: u32,
        kind: Kind,
        window: u32,
        most: u32,
    },
    Run(u32, Run),
    /// A request with a name that nothing knows.
    Request {
        channel: u32,
        want_reply: bool,
    },
    Env(u32),
    WindowChange(u32),
    Data {
        channel: u32,
        len: u32,
        fill: u8,
    },
    /// Data of the type `code`.
    Extended {
        channel: u32,
        code: u32,
        len: u32,
    },
    Adjust(u32, u32),
    Eof(u32),
    Close(u32),
    Unasked(u32, Reply),
}

/// What is wrong with a message's size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    /// So many octets are missing at the end.
    Cut(usize),
    /// So many are too many.
    Longer(usize),
}

/// Who logs in.
pub struct Login {
    pub user: String,
    pub key: SigningKey,
    /// A key the servers do not know.
    pub stranger: SigningKey,
}

impl Run {
    /// The program without its numbers.
    pub const fn kind(self) -> Self {
        match self {
            Self::Zeros(_) => Self::Zeros(0),
            Self::Exit(_) => Self::Exit(0),
            other => other,
        }
    }

    pub fn command(self) -> String {
        match self {
            Self::Cat => "cat".to_owned(),
            Self::Count => "wc -c".to_owned(),
            Self::Zeros(count) => format!("head -c {count} /dev/zero"),
            Self::Exit(status) => format!("exit {status}"),
            Self::Stderr => "echo out; echo err >&2".to_owned(),
            Self::Kill => "kill -TERM $$".to_owned(),
            Self::Subsystem => "sftp".to_owned(),
            Self::NoSubsystem => "nothing".to_owned(),
        }
    }
}

impl Step {
    /// The step without the numbers that differ from seed to seed.
    pub const fn kind(self) -> Self {
        match self {
            Self::Open { kind, .. } => Self::Open {
                channel: 0,
                kind,
                window: 0,
                most: 0,
            },
            Self::Run(_, run) => Self::Run(0, run.kind()),
            Self::Request { want_reply, .. } => Self::Request {
                channel: 0,
                want_reply,
            },
            Self::Data { .. } => Self::Data {
                channel: 0,
                len: 0,
                fill: 0,
            },
            Self::Extended { .. } => Self::Extended {
                channel: 0,
                code: 0,
                len: 0,
            },
            Self::Env(_) => Self::Env(0),
            Self::WindowChange(_) => Self::WindowChange(0),
            Self::Adjust(..) => Self::Adjust(0, 0),
            Self::Eof(_) => Self::Eof(0),
            Self::Close(_) => Self::Close(0),
            Self::Unasked(_, reply) => Self::Unasked(0, reply),
            other => other,
        }
    }

    /// The number that the client gives a new channel.
    pub const fn opens(&self) -> Option<u32> {
        match *self {
            Self::Open { channel, .. } => Some(channel),
            _ => None,
        }
    }

    /// The channel that the message names, by the client's number.
    pub const fn channel(&self) -> Option<u32> {
        match *self {
            Self::Run(channel, _)
            | Self::Request { channel, .. }
            | Self::Env(channel)
            | Self::WindowChange(channel)
            | Self::Data { channel, .. }
            | Self::Extended { channel, .. }
            | Self::Adjust(channel, _)
            | Self::Eof(channel)
            | Self::Close(channel)
            | Self::Unasked(channel, Reply::Channel(_) | Reply::Open(_)) => Some(channel),
            _ => None,
        }
    }
}

//! What a server answered to a script.

use std::collections::{BTreeMap, BTreeSet};

use super::passages::Passage;

/// What a server says to a step.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Answer {
    KexInit,
    DhReply,
    NewKeys,
    /// The server does not know the message.
    Unimplemented,
    Service,
    AuthFailure,
    AuthSuccess,
    KeyOk,
    Global(bool),
    /// Success, with a port that the server picked.
    Bound,
    Opened,
    /// The channel stays closed, for this reason.
    NotOpened(u32),
    Request(bool),
    /// Another message, by its number.
    Other(u8),
}

/// How the connection ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum End {
    /// With a DISCONNECT for this reason.
    Disconnect(u32),
    /// The server closed it without a word.
    Closed,
    /// With text in place of its first packet.
    Text,
    /// Not at all: the server said nothing when it had to say something.
    Silence,
}

/// How a program ended.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Exit {
    Status(u32),
    Signal(String),
}

/// What came out of a channel.
#[derive(Clone, Default)]
pub struct Stream {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit: Option<Exit>,
    pub eof: bool,
    pub closed: bool,
}

/// What the client knew of the step's channel when it sent the step.
#[derive(Clone, Copy, Default)]
pub struct Known {
    /// How much it was allowed to send, and how much in one packet.
    pub room: u64,
    pub most: u32,
    /// How much it had allowed the server and not received.
    pub granted: u64,
    /// Whether the server had closed the channel.
    pub closed: bool,
}

#[derive(Default)]
pub struct Transcript {
    /// The answers, by the step after which they came. Steps without a probe
    /// share the entry of the next one that has it, or of the last step.
    pub answers: BTreeMap<usize, Vec<Answer>>,
    pub known: Vec<Known>,
    /// The steps that the server said it does not know.
    pub unimplemented: BTreeSet<usize>,
    /// How the server ended the connection, if it did before the client.
    pub end: Option<End>,
    /// The place in `answers` where it did, if it was at a step.
    pub ended_at: Option<usize>,
    /// Whether all the steps were sent and all the channels closed.
    pub finished: bool,
    pub streams: BTreeMap<u32, Stream>,
    /// What no script makes right.
    pub wrong: BTreeSet<(&'static Passage, String)>,
}

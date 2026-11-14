//! What a connection holds, read by explorations of the code that drives
//! it, and the rules an exploration may break on purpose.
//!
//! An exploration walks every state a piece of code reaches under every
//! choice its environment makes, and takes two states as one when they hold
//! the same. A [`Snapshot`] is what a connection holds that decides what it
//! does next: its handshake state, its record layer's keys and sequence
//! numbers, its flags and the bytes it keeps. Two connections of one
//! handshake with equal snapshots behave alike from here on.
//!
//! A [`Mutation`] breaks one rule of the connection, so that an
//! exploration can show that its check fails without the rule. Only this
//! feature builds either.

use alloc::vec::Vec;
use core::mem::Discriminant;

/// A rule of a connection taken out, chosen at run time with
/// `set_mutation`. The explorer runs a connection with each, and must
/// find the property the rule keeps broken.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Mutation {
    /// Every rule kept.
    #[default]
    None,
    /// A fatal or warning alert is still queued after this side sent its
    /// `close_notify` or a fatal alert (RFC 8446 sections 6.1 and 6.2).
    LoudAfterClose,
}

/// What a connection holds that decides what it does next.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Snapshot {
    pub(crate) state: StateId,
    pub(crate) record: Record,
    pub(crate) common: Common,
    pub(crate) deframer: Deframer,
    /// The input a buffered connection holds, not yet processed.
    pub(crate) input: Vec<u8>,
    /// What an unbuffered connection keeps between calls.
    pub(crate) unbuffered: Option<Unbuffered>,
    /// The client's hello an accepted connection holds until it is
    /// answered.
    pub(crate) hello: Option<HeldHello>,
}

/// A client's hello held by an accepted connection: the message as it was
/// read, which the answer goes on from, and whether its state is paid.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct HeldHello {
    pub(crate) version: u16,
    pub(crate) message: Vec<u8>,
    pub(crate) state_paid: bool,
}

/// Which state the handshake is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum StateId {
    Client(Discriminant<crate::client::state::NextState<'static>>),
    Server(Discriminant<crate::server::state::NextState<'static>>),
    /// No state: a server waiting for the hello that picks its config, or
    /// a connection that failed.
    None,
}

/// The record layer: whether each direction has keys and uses them, how
/// many keys it has had, and where its sequence numbers are.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Record {
    pub(crate) write_seq: u64,
    pub(crate) write_seq_max: u64,
    pub(crate) read_seq: u64,
    pub(crate) write_keys: u64,
    pub(crate) read_keys: u64,
    pub(crate) encrypting: crate::record_layer::DirectionState,
    pub(crate) decrypting: crate::record_layer::DirectionState,
    pub(crate) has_decrypted: bool,
    pub(crate) trial_decryption: Option<usize>,
}

/// The common state's flags and the bytes it keeps.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Common {
    pub(crate) flags: Flags,
    pub(crate) sendable: Vec<u8>,
    pub(crate) received: Vec<u8>,
    pub(crate) key_update: Option<Vec<u8>>,
    pub(crate) temper: [u8; 4],
    pub(crate) tickets_received: u32,
    pub(crate) mutation: Mutation,
}

/// The common state's flags, by name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Flags {
    pub(crate) aligned_handshake: bool,
    pub(crate) may_send_application_data: bool,
    pub(crate) may_receive_application_data: bool,
    pub(crate) early_traffic: bool,
    pub(crate) sending_closed: bool,
    pub(crate) has_sent_close_notify: bool,
    pub(crate) has_received_close_notify: bool,
    pub(crate) has_seen_eof: bool,
    pub(crate) plaintext_kept: bool,
    pub(crate) wants_budget: bool,
    pub(crate) output_unpaid: bool,
    pub(crate) refresh_traffic_keys_pending: bool,
}

/// Where the handshake deframer stands: how far into the input the
/// messages it holds reach, and how many it holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Deframer {
    pub(crate) outer_discard: usize,
    pub(crate) spans: usize,
    pub(crate) empty_fragments: u8,
}

/// What an unbuffered connection keeps between calls.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Unbuffered {
    pub(crate) wants_write: bool,
    pub(crate) emitted_peer_closed_state: bool,
}

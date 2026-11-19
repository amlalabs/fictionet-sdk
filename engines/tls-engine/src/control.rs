//! Connection state used by the local TLS control paths.

use alloc::vec::Vec;
use fictionet_core::{Piece, byte_stream::octets::Octets};

use crate::exporter::Exporters;
use crate::record::{self, AlertRecord, FrameError, Header, WireRecord};
use crate::transport::{ReadState, Session, Transport};

/// Endpoint role in the TLS handshake.
#[derive(Clone, Copy)]
pub enum Side {
    /// Initiates the connection.
    Client,
    /// Accepts the connection.
    Server,
}

/// The first `ClientHello` is retained across a retry. The Finished flags
/// are set only after sending or validating the main handshake messages.
pub struct Progress<B> {
    /// Local endpoint role.
    pub side: Side,
    /// Original encoded client hello retained across a retry.
    pub first_hello: Option<Octets<B>>,
    /// Whether the client's Finished has been sent locally or validated from the peer.
    pub client_finished: bool,
    /// Whether the server's Finished has been sent locally or validated from the peer.
    pub server_finished: bool,
    /// Whether the local write direction has closed.
    pub write_closed: bool,
}

impl<B> Progress<B> {
    /// Begins a handshake in the supplied role.
    #[must_use]
    pub const fn new(side: Side) -> Self {
        Self {
            side,
            first_hello: None,
            client_finished: false,
            server_finished: false,
            write_closed: false,
        }
    }

    pub(crate) const fn local_finished(&self) -> bool {
        match self.side {
            Side::Client => self.client_finished,
            Side::Server => self.server_finished,
        }
    }

    const fn ccs_allowed(&self) -> bool {
        !self.write_closed && self.first_hello.is_some() && !self.local_finished()
    }

    const fn reads_records(&self) -> bool {
        match self.side {
            Side::Client => !self.server_finished || self.client_finished,
            Side::Server => true,
        }
    }

    /// Only the peer's Finished closes the inbound CCS window.
    pub(crate) const fn peer_ccs_window(&self) -> bool {
        let peer_finished = match self.side {
            Side::Client => self.server_finished,
            Side::Server => self.client_finished,
        };
        self.first_hello.is_some() && !peer_finished
    }
}

/// The handshake and record state owned by the live endpoint. `S` owns
/// the fields outside the local control paths.
pub struct Connection<B, S> {
    /// Handshake progress and directional closure.
    pub progress: Progress<B>,
    /// Exporter secrets installed by the handshake.
    pub exporters: Exporters,
    /// Remaining endpoint state.
    pub state: S,
}

/// Effects produced by TLS record and control operations.
pub enum Output<E> {
    /// The fixed plaintext compatibility record from RFC 8446 Appendix D.4.
    ChangeCipherSpec,
    /// Derived keying material requested by the application.
    Exported {
        /// Requested output bytes.
        bytes: Vec<u8>,
        /// Whether the early exporter secret was used.
        early: bool,
    },
    /// An encoded TLS alert.
    Alert(AlertRecord),
    /// A sealed application record whose backing can be used for another send.
    Record(WireRecord),
    /// A diagnostic alert description.
    Log(u8),
    /// An effect produced by the remaining protocol state.
    Protocol(E),
}

/// Plaintext compatibility change cipher spec record.
pub const CCS_RECORD: [u8; 6] = [20, 3, 3, 0, 1, 1];

/// Classification before parsing or mutating an owned incoming record.
pub enum RecordAdmission<B> {
    /// The read direction no longer accepts records.
    Ignored,
    /// Processing must wait for local handshake progress.
    Blocked(Piece<B>),
    /// The record may be framed and processed.
    Read(Piece<B>),
}

/// Result of admission and outer framing, before record checks or opening.
pub enum FramedRecord<B> {
    /// The read direction no longer accepts records.
    Ignored,
    /// Processing must wait for local handshake progress.
    Blocked(Piece<B>),
    /// Framing failed with the supplied alert description.
    Malformed(u8),
    /// One complete record with its parsed outer envelope.
    Complete {
        /// Parsed record envelope.
        header: Header,
        /// Original encoded record.
        wire: Piece<B>,
    },
}

impl<B, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, S>, P, T>, Output<E>, N>
{
    const fn ccs_allowed(&self) -> bool {
        match self.read_state() {
            ReadState::Open(session) | ReadState::Closed(session) => {
                session.state.progress.ccs_allowed()
            }
            ReadState::Failed => false,
        }
    }

    /// A compatibility CCS consumes one queue slot and changes neither
    /// transcript nor traffic sequence. A read half-close is immaterial.
    pub fn change_cipher_spec(&mut self) -> bool {
        if !self.outgoing.is_empty() {
            return false;
        }
        if !self.ccs_allowed() {
            return false;
        }
        self.emit(Output::ChangeCipherSpec).is_ok()
    }

    /// A client holds 0.5-RTT records in the transport pending its own
    /// Finished. A closed read direction discards the record.
    pub fn admit_record(&self, wire: Piece<B>) -> RecordAdmission<B> {
        match self.read_state() {
            ReadState::Open(session) => {
                if session.state.progress.reads_records() {
                    RecordAdmission::Read(wire)
                } else {
                    RecordAdmission::Blocked(wire)
                }
            }
            ReadState::Closed(_) | ReadState::Failed => RecordAdmission::Ignored,
        }
    }

    /// Applies admission rules and validates one complete record envelope.
    pub fn frame_record(&self, wire: Piece<B>) -> FramedRecord<B>
    where
        B: AsRef<[u8]>,
    {
        let wire = match self.admit_record(wire) {
            RecordAdmission::Ignored => return FramedRecord::Ignored,
            RecordAdmission::Blocked(wire) => return FramedRecord::Blocked(wire),
            RecordAdmission::Read(wire) => wire,
        };
        match record::decode(wire.as_ref()) {
            Ok(header) => FramedRecord::Complete { header, wire },
            Err(FrameError::Overflow) => FramedRecord::Malformed(22),
            Err(FrameError::Length) => FramedRecord::Malformed(50),
        }
    }
}

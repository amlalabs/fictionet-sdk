//! Connection state used by the local TLS control paths.

use alloc::vec::Vec;
use fictionet_core::{Piece, byte_stream::octets::Octets};

use crate::exporter::Exporters;
use crate::record::{self, AlertRecord, FrameError, Header, WireRecord};
use crate::transport::{ReadState, Session, Transport};

#[derive(Clone, Copy)]
pub enum Side {
    Client,
    Server,
}

/// The first ClientHello is retained across a retry. The Finished flags
/// are set only after sending or validating the main handshake messages.
pub struct Progress<B> {
    pub side: Side,
    pub first_hello: Option<Octets<B>>,
    pub client_finished: bool,
    pub server_finished: bool,
    pub write_closed: bool,
}

impl<B> Progress<B> {
    pub fn new(side: Side) -> Self {
        Self {
            side,
            first_hello: None,
            client_finished: false,
            server_finished: false,
            write_closed: false,
        }
    }

    pub(crate) fn local_finished(&self) -> bool {
        match self.side {
            Side::Client => self.client_finished,
            Side::Server => self.server_finished,
        }
    }

    fn ccs_allowed(&self) -> bool {
        !self.write_closed & self.first_hello.is_some() & !self.local_finished()
    }

    fn reads_records(&self) -> bool {
        match self.side {
            Side::Client => !self.server_finished | self.client_finished,
            Side::Server => true,
        }
    }

    /// Only the peer's Finished closes the inbound CCS window.
    pub(crate) fn peer_ccs_window(&self) -> bool {
        let peer_finished = match self.side {
            Side::Client => self.server_finished,
            Side::Server => self.client_finished,
        };
        self.first_hello.is_some() & !peer_finished
    }
}

/// The handshake and record state owned by the live endpoint. `S` owns
/// the fields outside the local control paths.
pub struct Connection<B, S> {
    pub progress: Progress<B>,
    pub exporters: Exporters,
    pub state: S,
}

pub enum Output<E> {
    /// The fixed plaintext compatibility record from RFC 8446 Appendix D.4.
    ChangeCipherSpec,
    Exported {
        bytes: Vec<u8>,
        early: bool,
    },
    Alert(AlertRecord),
    /// A sealed application record whose backing can be used for another send.
    Record(WireRecord),
    Log(u8),
    Protocol(E),
}

pub const CCS_RECORD: [u8; 6] = [20, 3, 3, 0, 1, 1];

/// Classification before parsing or mutating an owned incoming record.
pub enum RecordAdmission<B> {
    Ignored,
    Blocked(Piece<B>),
    Read(Piece<B>),
}

/// Result of admission and outer framing, before record checks or opening.
pub enum FramedRecord<B> {
    Ignored,
    Blocked(Piece<B>),
    Malformed(u8),
    Complete { header: Header, wire: Piece<B> },
}

impl<B, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, S>, P, T>, Output<E>, N>
{
    fn ccs_allowed(&self) -> bool {
        match self.read_state() {
            ReadState::Open(session) => session.state.progress.ccs_allowed(),
            ReadState::Closed(session) => session.state.progress.ccs_allowed(),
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

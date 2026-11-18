//! Record header validation after framing and compatibility CCS handling.

use fictionet_core::Piece;

use crate::control::{Connection, Output};
use crate::handshake::Epoch;
use crate::record::{Aead, CIPHERTEXT_LIMIT, Header, PLAINTEXT_LIMIT, Traffic};
use crate::transport::{ReadState, Session, Transport};
use crate::write::{RecordIntake, Write};

/// Record protection for the regular inbound direction.
pub enum ReadKey<A> {
    /// The peer has yet to establish protected traffic keys.
    Plaintext,
    /// The peer has established handshake or application traffic keys.
    Protected {
        /// The TLS epoch of records opened by this key.
        epoch: Epoch,
        /// The installed AEAD and sequence number.
        traffic: Traffic<A>,
    },
}

/// Whether early records affect selection or header processing.
#[derive(Clone, Copy)]
pub enum EarlyReception {
    /// Process records with the regular direction.
    Regular,
    /// Prefer the accepted early key until EndOfEarlyData.
    Accepted,
    /// Discard rejected early application records before ServerHello.
    SkipBeforeServerHello,
    /// After ServerHello, try the handshake key before discarding a record.
    TrialAfterServerHello,
}

/// Receive direction and the state owned by the remaining handshake paths.
pub struct Read<A, S> {
    /// The non-early inbound key and epoch.
    pub key: ReadKey<A>,
    /// The installed inbound early key, if any.
    pub early_key: Option<Traffic<A>>,
    /// Current policy for records offered as early data.
    pub early: EarlyReception,
    /// Ciphertext octets already discarded as rejected early data.
    pub early_skipped_bytes: u64,
    /// Limit on the ciphertext octets that may be discarded.
    pub early_skip_limit_bytes: u64,
    /// Handshake state outside this record direction.
    pub state: S,
}

enum Protection {
    Plaintext,
    Ciphertext,
}

enum EarlyRecord {
    ForDelivery,
    Skipped,
    LimitExceeded,
}

impl<A, S> Read<A, S> {
    fn protection(&self) -> Protection {
        let early = self.early;
        if matches!(early, EarlyReception::Accepted) & self.early_key.is_some() {
            return Protection::Ciphertext;
        }
        match self.key {
            ReadKey::Plaintext => Protection::Plaintext,
            ReadKey::Protected { .. } => Protection::Ciphertext,
        }
    }

    fn header_fault(&self, header: Header) -> Option<u8> {
        let early = self.early;
        if matches!(
            early,
            EarlyReception::SkipBeforeServerHello | EarlyReception::TrialAfterServerHello
        ) & (header.kind == 23)
        {
            if header.length > CIPHERTEXT_LIMIT {
                return Some(22);
            }
            return None;
        }
        header_fault(header, self.protection())
    }

    fn skip_before_server_hello(&mut self, header: Header) -> EarlyRecord {
        let early = self.early;
        if matches!(early, EarlyReception::SkipBeforeServerHello) & (header.kind == 23) {
            let skipped = match self.early_skipped_bytes.checked_add(header.length as u64) {
                Some(skipped) => skipped,
                None => return EarlyRecord::LimitExceeded,
            };
            if skipped > self.early_skip_limit_bytes {
                return EarlyRecord::LimitExceeded;
            }
            self.early_skipped_bytes = skipped;
            return EarlyRecord::Skipped;
        }
        EarlyRecord::ForDelivery
    }
}

fn header_fault(header: Header, protection: Protection) -> Option<u8> {
    match protection {
        Protection::Plaintext => {
            if header.length > PLAINTEXT_LIMIT {
                return Some(22);
            }
            if header.kind == 23 {
                return Some(10);
            }
        }
        Protection::Ciphertext => {
            if header.length > CIPHERTEXT_LIMIT {
                return Some(22);
            }
            if header.kind != 23 {
                return Some(10);
            }
        }
    }
    None
}

impl<B, A: Aead, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, Write<A, Read<A, S>>>, P, T>, Output<E>, N>
{
    /// Admit one record and check its outer type and length under the selected
    /// read epoch. A returned body still needs opening, cleartext delivery,
    /// or rejected early-data processing.
    pub fn receive_record_header(&mut self, wire: Piece<B>) -> RecordIntake<B>
    where
        B: AsRef<[u8]>,
    {
        match self.receive_record_prefix(wire) {
            RecordIntake::Body { header, wire } => self.receive_content_header(header, wire),
            other => other,
        }
    }

    fn receive_content_header(&mut self, header: Header, wire: Piece<B>) -> RecordIntake<B> {
        let description = match self.content_header_fault(header) {
            Some(code) => code,
            None => return RecordIntake::Body { header, wire },
        };
        if self.abort(description) {
            RecordIntake::Taken
        } else {
            unreachable!("only a live endpoint can admit a framed record")
        }
    }

    fn content_header_fault(&self, header: Header) -> Option<u8> {
        match self.read_state() {
            ReadState::Open(s) => s.state.state.state.header_fault(header),
            ReadState::Closed(_) | ReadState::Failed => None,
        }
    }

    /// Consume rejected early application records before ServerHello. The
    /// remaining checked bodies go to decryption or cleartext processing.
    pub fn receive_record_before_open(&mut self, wire: Piece<B>) -> RecordIntake<B>
    where
        B: AsRef<[u8]>,
    {
        match self.receive_record_header(wire) {
            RecordIntake::Body { header, wire } => self.receive_before_server_hello(header, wire),
            other => other,
        }
    }

    fn receive_before_server_hello(&mut self, header: Header, wire: Piece<B>) -> RecordIntake<B> {
        let result = match self.live_mut() {
            Some(session) => session.state.state.state.skip_before_server_hello(header),
            None => unreachable!("a checked header belongs to a live endpoint"),
        };
        match result {
            EarlyRecord::ForDelivery => RecordIntake::Body { header, wire },
            EarlyRecord::Skipped => RecordIntake::Taken,
            EarlyRecord::LimitExceeded => {
                if self.abort(10) {
                    RecordIntake::Taken
                } else {
                    unreachable!("a checked header belongs to a live endpoint")
                }
            }
        }
    }
}

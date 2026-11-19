//! Record validation and authenticated content staging.

use alloc::vec::Vec;
use fictionet_core::{Piece, Source};

use crate::control::{Connection, Output};
use crate::handshake::Epoch;
use crate::record::{
    Aead, CIPHERTEXT_LIMIT, HEADER, Header, PLAINTEXT_LIMIT, ProtectError, Traffic,
};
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
    /// Prefer the accepted early key until `EndOfEarlyData`.
    Accepted,
    /// Discard rejected early application records before `ServerHello`.
    SkipBeforeServerHello,
    /// After `ServerHello`, try the handshake key before discarding a record.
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

/// The direction whose sequence number delivery must commit.
pub enum OpenedWith {
    /// The record was unprotected.
    Plaintext,
    /// The record authenticated with the current regular key.
    Regular,
    /// The record authenticated with the accepted early key.
    Early,
}

/// A checked record's content and protection.
pub struct RecordContent {
    /// The content type, after stripping any protected padding.
    pub kind: u8,
    /// The number of content octets immediately after the outer header.
    pub content_bytes: usize,
    /// The record's decryption epoch.
    pub epoch: Epoch,
    /// The direction that must be committed if the record is delivered.
    pub opened_with: OpenedWith,
}

/// A ready record kept over its complete original buffer range until delivery.
///
/// When output room was short at opening, `saved` holds the record as
/// received, so a delivery that cannot take place returns it unchanged.
pub struct ReadyRecord<B> {
    content: RecordContent,
    wire: Piece<B>,
    saved: Option<Vec<u8>>,
}

impl<B> ReadyRecord<B> {
    /// The type, length and key of the staged content.
    pub const fn content(&self) -> &RecordContent {
        &self.content
    }

    pub(crate) fn into_saved(self) -> (Piece<B>, Option<Vec<u8>>) {
        (self.wire, self.saved)
    }

    /// Recover the entire range of the opened buffer, including its header.
    /// Protected content in the returned buffer is already decrypted.
    pub fn into_opened_buffer(self) -> Piece<B> {
        self.wire
    }
}

impl<B: AsRef<[u8]>> ReadyRecord<B> {
    /// The opened content, read in place in the original backing buffer.
    pub fn payload(&self) -> &[u8] {
        &self.wire.as_ref()[HEADER..HEADER + self.content.content_bytes]
    }

    /// Give the content to its consumer in the original backing buffer.
    pub fn into_content(self) -> (RecordContent, Piece<B>) {
        let mut wire = self.wire;
        Source::<u8>::skip(&mut wire, HEADER);
        wire.truncate(self.content.content_bytes);
        (self.content, wire)
    }
}

/// Disposition of an incoming record before content delivery.
pub enum RecordDelivery<B> {
    /// Intake consumed or discarded the record, or issued a fatal alert.
    Taken,
    /// The untouched record is held by the caller pending local Finished.
    Blocked(Piece<B>),
    /// The record is ready for application, alert or handshake processing.
    Ready(ReadyRecord<B>),
}

enum BodyCheck {
    Ready(RecordContent),
    RejectedEarly,
    Fatal(u8),
}

impl<A, S> Read<A, S> {
    const fn protection(&self) -> Protection {
        let early = self.early;
        if matches!(early, EarlyReception::Accepted) & self.early_key.is_some() {
            return Protection::Ciphertext;
        }
        match self.key {
            ReadKey::Plaintext => Protection::Plaintext,
            ReadKey::Protected { .. } => Protection::Ciphertext,
        }
    }

    const fn header_fault(&self, header: Header) -> Option<u8> {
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
        header_fault(header, &self.protection())
    }

    const fn skip_before_server_hello(&mut self, header: Header) -> EarlyRecord {
        let early = self.early;
        if matches!(early, EarlyReception::SkipBeforeServerHello) & (header.kind == 23) {
            return self.spend_skip_budget(header.length);
        }
        EarlyRecord::ForDelivery
    }

    const fn spend_skip_budget(&mut self, ciphertext_bytes: usize) -> EarlyRecord {
        let Some(skipped) = self
            .early_skipped_bytes
            .checked_add(ciphertext_bytes as u64)
        else {
            return EarlyRecord::LimitExceeded;
        };
        if skipped > self.early_skip_limit_bytes {
            return EarlyRecord::LimitExceeded;
        }
        self.early_skipped_bytes = skipped;
        EarlyRecord::Skipped
    }
}

impl<A: Aead, S> Read<A, S> {
    fn inspect_body(&self, header: Header, wire: &mut [u8]) -> BodyCheck {
        match self.early {
            EarlyReception::Accepted => match &self.early_key {
                Some(key) => Self::inspect_early(key, header.length, wire),
                None => self.inspect_regular(header, wire),
            },
            _ => self.inspect_regular(header, wire),
        }
    }

    fn inspect_regular(&self, header: Header, wire: &mut [u8]) -> BodyCheck {
        match &self.key {
            ReadKey::Plaintext => BodyCheck::Ready(RecordContent {
                kind: header.kind,
                content_bytes: header.length,
                epoch: Epoch::Plaintext,
                opened_with: OpenedWith::Plaintext,
            }),
            ReadKey::Protected { epoch, traffic } => {
                match traffic.inspect_ciphertext(wire, header.length) {
                    Ok(opened) => BodyCheck::Ready(RecordContent {
                        kind: opened.kind,
                        content_bytes: opened.content,
                        epoch: *epoch,
                        opened_with: OpenedWith::Regular,
                    }),
                    Err(ProtectError::BadMac) => {
                        if matches!(self.early, EarlyReception::TrialAfterServerHello) {
                            BodyCheck::RejectedEarly
                        } else {
                            BodyCheck::Fatal(20)
                        }
                    }
                    Err(error) => BodyCheck::Fatal(inner_alert(error)),
                }
            }
        }
    }

    fn inspect_early(key: &Traffic<A>, ciphertext_bytes: usize, wire: &mut [u8]) -> BodyCheck {
        match key.inspect_ciphertext(wire, ciphertext_bytes) {
            Ok(opened) => BodyCheck::Ready(RecordContent {
                kind: opened.kind,
                content_bytes: opened.content,
                epoch: Epoch::Early,
                opened_with: OpenedWith::Early,
            }),
            Err(ProtectError::BadMac) => BodyCheck::Fatal(20),
            Err(error) => BodyCheck::Fatal(inner_alert(error)),
        }
    }
}

const fn inner_alert(error: ProtectError) -> u8 {
    match error {
        ProtectError::Overflow => 22,
        ProtectError::SequenceLimit => 80,
        _ => 10,
    }
}

const fn header_fault(header: Header, protection: &Protection) -> Option<u8> {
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
        let Some(description) = self.content_header_fault(header) else {
            return RecordIntake::Body { header, wire };
        };
        if self.abort(description) {
            RecordIntake::Taken
        } else {
            RecordIntake::Blocked(wire)
        }
    }

    const fn content_header_fault(&self, header: Header) -> Option<u8> {
        match self.read_state() {
            ReadState::Open(s) => s.state.state.state.header_fault(header),
            ReadState::Closed(_) | ReadState::Failed => None,
        }
    }

    /// Consume rejected early application records before `ServerHello`. The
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
                    RecordIntake::Blocked(wire)
                }
            }
        }
    }

    /// Stage checked plaintext or authenticate and open a protected record in
    /// place. Successful opening leaves the sequence unchanged for delivery.
    pub fn receive_record_for_delivery(&mut self, wire: Piece<B>) -> RecordDelivery<B>
    where
        B: AsRef<[u8]> + AsMut<[u8]>,
    {
        match self.receive_record_before_open(wire) {
            RecordIntake::Taken => RecordDelivery::Taken,
            RecordIntake::Blocked(wire) => RecordDelivery::Blocked(wire),
            RecordIntake::Body { header, wire } => self.receive_checked_body(header, wire),
        }
    }

    /// Whether every outcome of a record fits: a delivery needs at most two
    /// slots, and a fatal alert needs room behind the queued records.
    fn room_for_any_outcome(&self) -> bool {
        self.output_room(2) & self.alert_room()
    }

    fn receive_checked_body(&mut self, header: Header, mut wire: Piece<B>) -> RecordDelivery<B>
    where
        B: AsRef<[u8]> + AsMut<[u8]>,
    {
        // Opening is in place. Without room for every outcome the record may
        // have to wait, so it is copied first and restored on refusal.
        let saved = if self.room_for_any_outcome() {
            None
        } else {
            Some(wire.as_ref().to_vec())
        };
        let verdict = match self.read_state() {
            ReadState::Open(session) => session
                .state
                .state
                .state
                .inspect_body(header, wire.as_mut()),
            _ => unreachable!("only an open read direction can admit a checked body"),
        };
        match verdict {
            BodyCheck::Ready(content) => RecordDelivery::Ready(ReadyRecord {
                content,
                wire,
                saved,
            }),
            BodyCheck::RejectedEarly => self.skip_after_server_hello(header.length, wire, saved),
            BodyCheck::Fatal(alert) => self.reject_checked_body(alert, wire, saved),
        }
    }

    /// The record as received, after a refused outcome. A refusal happens
    /// only without room for every outcome, when the record was copied.
    pub(crate) fn restore(mut wire: Piece<B>, saved: Option<Vec<u8>>) -> Piece<B>
    where
        B: AsRef<[u8]> + AsMut<[u8]>,
    {
        match saved {
            Some(saved) => wire.as_mut().copy_from_slice(&saved),
            None => unreachable!("a record that can be refused was copied"),
        }
        wire
    }

    fn skip_after_server_hello(
        &mut self,
        ciphertext_bytes: usize,
        wire: Piece<B>,
        saved: Option<Vec<u8>>,
    ) -> RecordDelivery<B>
    where
        B: AsRef<[u8]> + AsMut<[u8]>,
    {
        let result = match self.live_mut() {
            Some(session) => session
                .state
                .state
                .state
                .spend_skip_budget(ciphertext_bytes),
            None => unreachable!("a checked body belongs to a live endpoint"),
        };
        match result {
            EarlyRecord::Skipped => RecordDelivery::Taken,
            EarlyRecord::LimitExceeded => self.reject_checked_body(10, wire, saved),
            EarlyRecord::ForDelivery => unreachable!("trial decryption rejected the record"),
        }
    }

    fn reject_checked_body(
        &mut self,
        alert: u8,
        wire: Piece<B>,
        saved: Option<Vec<u8>>,
    ) -> RecordDelivery<B>
    where
        B: AsRef<[u8]> + AsMut<[u8]>,
    {
        if self.abort(alert) {
            RecordDelivery::Taken
        } else {
            RecordDelivery::Blocked(Self::restore(wire, saved))
        }
    }
}

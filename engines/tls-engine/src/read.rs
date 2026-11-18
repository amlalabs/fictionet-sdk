//! Record validation and authenticated content staging.

use alloc::{vec, vec::Vec};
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

/// The direction whose sequence number delivery must commit.
pub enum OpenedWith {
    /// The record was unprotected.
    Plaintext,
    /// The record authenticated with the current regular key.
    Regular,
    /// The record authenticated with the accepted early key.
    Early,
    /// An alert authenticated with the regular handshake fallback key.
    HandshakeAlert,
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
pub struct ReadyRecord<B> {
    content: RecordContent,
    wire: Piece<B>,
}

impl<B> ReadyRecord<B> {
    /// The type, length and key of the staged content.
    pub fn content(&self) -> &RecordContent {
        &self.content
    }

    /// Recover the entire range of the opened buffer, including its header.
    /// Protected content in the returned buffer is already decrypted.
    pub fn into_opened_buffer(self) -> Piece<B> {
        self.wire
    }
}

impl<B: AsRef<[u8]>> ReadyRecord<B> {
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

/// Reusable storage for checking a record while its original owner is held.
pub struct RecordScratch {
    bytes: Vec<u8>,
}

impl RecordScratch {
    /// Allocate storage for the largest TLS 1.3 record envelope.
    #[must_use]
    pub fn new() -> Self {
        Self {
            bytes: vec![0; HEADER + CIPHERTEXT_LIMIT],
        }
    }
}

impl Default for RecordScratch {
    fn default() -> Self {
        Self::new()
    }
}

/// A staged record whose original wire image is still available for retry.
pub struct RecordPreview<B> {
    original: Piece<B>,
    scratch: RecordScratch,
    content: RecordContent,
}

impl<B> RecordPreview<B> {
    /// The type, length and key of the staged content.
    pub fn content(&self) -> &RecordContent {
        &self.content
    }

    /// The plaintext content to use when checking delivery room.
    pub fn payload(&self) -> &[u8] {
        &self.scratch.bytes[HEADER..HEADER + self.content.content_bytes]
    }

    /// Return the untouched input and reuse the staging storage on the retry.
    pub fn defer(self) -> (Piece<B>, RecordScratch) {
        (self.original, self.scratch)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> RecordPreview<B> {
    /// Transfer the inspected payload to its original backing after the
    /// caller has reserved output space. The returned range owns the payload.
    pub fn into_content(mut self) -> (RecordContent, Piece<B>, RecordScratch) {
        let end = HEADER + self.content.content_bytes;
        self.original.as_mut()[HEADER..end].copy_from_slice(&self.scratch.bytes[HEADER..end]);
        let (content, payload) = ReadyRecord {
            wire: self.original,
            content: self.content,
        }
        .into_content();
        (content, payload, self.scratch)
    }
}

/// Record intake with storage returned for reuse on all completed paths.
pub enum PreviewResult<B> {
    /// Intake consumed or discarded the record, or issued a fatal alert.
    Taken(RecordScratch),
    /// The untouched record is held by the caller pending local Finished.
    Blocked(Piece<B>, RecordScratch),
    /// Checked content and its untouched original wire image.
    Ready(RecordPreview<B>),
}

enum BodyCheck {
    Ready(RecordContent),
    RejectedEarly,
    Fatal(u8),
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
            return self.spend_skip_budget(header.length);
        }
        EarlyRecord::ForDelivery
    }

    fn spend_skip_budget(&mut self, ciphertext_bytes: usize) -> EarlyRecord {
        let skipped = match self
            .early_skipped_bytes
            .checked_add(ciphertext_bytes as u64)
        {
            Some(skipped) => skipped,
            None => return EarlyRecord::LimitExceeded,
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
                Some(key) => self.inspect_early(key, header.length, wire),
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

    fn inspect_early(
        &self,
        key: &Traffic<A>,
        ciphertext_bytes: usize,
        wire: &mut [u8],
    ) -> BodyCheck {
        match key.inspect_ciphertext(wire, ciphertext_bytes) {
            Ok(opened) => BodyCheck::Ready(RecordContent {
                kind: opened.kind,
                content_bytes: opened.content,
                epoch: Epoch::Early,
                opened_with: OpenedWith::Early,
            }),
            Err(ProtectError::BadMac) => self.inspect_handshake_alert(ciphertext_bytes, wire),
            Err(error) => BodyCheck::Fatal(inner_alert(error)),
        }
    }

    fn inspect_handshake_alert(&self, ciphertext_bytes: usize, wire: &mut [u8]) -> BodyCheck {
        let ReadKey::Protected {
            epoch: Epoch::Handshake,
            traffic,
        } = &self.key
        else {
            return BodyCheck::Fatal(20);
        };
        match traffic.inspect_ciphertext(wire, ciphertext_bytes) {
            Ok(opened) if opened.kind == 21 => BodyCheck::Ready(RecordContent {
                kind: opened.kind,
                content_bytes: opened.content,
                epoch: Epoch::Handshake,
                opened_with: OpenedWith::HandshakeAlert,
            }),
            Ok(_) | Err(ProtectError::AllZero) => BodyCheck::Fatal(10),
            Err(ProtectError::Overflow) => BodyCheck::Fatal(22),
            Err(_) => BodyCheck::Fatal(20),
        }
    }
}

fn inner_alert(error: ProtectError) -> u8 {
    match error {
        ProtectError::Overflow => 22,
        ProtectError::SequenceLimit => 80,
        _ => 10,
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

    /// Stage checked plaintext or authenticate and open a protected record in
    /// place. Successful opening leaves the sequence unchanged for delivery.
    /// Use [`Self::preview_record`] when delivery may wait for output room.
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

    /// Stage a record for a delivery that may run out of output space. The
    /// input owner is kept intact during authentication, including a trial
    /// under the handshake key. The sequence number is committed by delivery.
    pub fn preview_record(&mut self, wire: Piece<B>, scratch: RecordScratch) -> PreviewResult<B>
    where
        B: AsRef<[u8]>,
    {
        match self.receive_record_before_open(wire) {
            RecordIntake::Taken => PreviewResult::Taken(scratch),
            RecordIntake::Blocked(wire) => PreviewResult::Blocked(wire, scratch),
            RecordIntake::Body { header, wire } => self.preview_checked_body(header, wire, scratch),
        }
    }

    fn preview_checked_body(
        &mut self,
        header: Header,
        wire: Piece<B>,
        mut scratch: RecordScratch,
    ) -> PreviewResult<B>
    where
        B: AsRef<[u8]>,
    {
        let original = wire.as_ref();
        let record = &mut scratch.bytes[0..original.len()];
        record.copy_from_slice(original);
        let verdict = match self.read_state() {
            ReadState::Open(session) => session.state.state.state.inspect_body(header, record),
            _ => unreachable!("only an open read direction can admit a checked body"),
        };
        match verdict {
            BodyCheck::Ready(content) => PreviewResult::Ready(RecordPreview {
                original: wire,
                scratch,
                content,
            }),
            BodyCheck::RejectedEarly => {
                self.skip_after_server_hello(header.length);
                PreviewResult::Taken(scratch)
            }
            BodyCheck::Fatal(alert) => {
                self.reject_checked_body(alert);
                PreviewResult::Taken(scratch)
            }
        }
    }

    fn receive_checked_body(&mut self, header: Header, mut wire: Piece<B>) -> RecordDelivery<B>
    where
        B: AsRef<[u8]> + AsMut<[u8]>,
    {
        let verdict = match self.read_state() {
            ReadState::Open(session) => session
                .state
                .state
                .state
                .inspect_body(header, wire.as_mut()),
            _ => unreachable!("only an open read direction can admit a checked body"),
        };
        match verdict {
            BodyCheck::Ready(content) => RecordDelivery::Ready(ReadyRecord { content, wire }),
            BodyCheck::RejectedEarly => {
                self.skip_after_server_hello(header.length);
                RecordDelivery::Taken
            }
            BodyCheck::Fatal(alert) => {
                self.reject_checked_body(alert);
                RecordDelivery::Taken
            }
        }
    }

    fn skip_after_server_hello(&mut self, ciphertext_bytes: usize) {
        let result = match self.live_mut() {
            Some(session) => session
                .state
                .state
                .state
                .spend_skip_budget(ciphertext_bytes),
            None => unreachable!("a checked body belongs to a live endpoint"),
        };
        match result {
            EarlyRecord::Skipped => (),
            EarlyRecord::LimitExceeded => self.reject_checked_body(10),
            EarlyRecord::ForDelivery => unreachable!("trial decryption rejected the record"),
        }
    }

    fn reject_checked_body(&mut self, alert: u8) {
        if self.abort(alert) {
            return;
        }
        unreachable!("a checked body belongs to a live endpoint")
    }
}

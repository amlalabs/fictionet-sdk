#![no_std]
#![forbid(unsafe_code)]
// Aeneas emits axioms for integer TryFrom. Nonce, record length, and
// checksum writers deliberately extract individual bytes.
#![allow(clippy::cast_possible_truncation)]
//! Storage and hot-path experiment for a TLS 1.3 connection. This is not a
//! TLS engine: handshake decisions stay in `TlsEngineSpec`. The types below
//! are the state that engine would keep, and the record and reassembly paths
//! it would run for every record, written so that Aeneas translates them.
//!
//! Cryptography enters through two contracts, `Aead` and `TranscriptHash`.
//! The `testing` module has stand-ins for both that are not cryptography.

extern crate alloc;

use alloc::vec::Vec;
use fictionet_core::byte_stream::{Buffers, octets::Octets};

/// RFC 8446 section 5.1: the record header.
pub const HEADER: usize = 5;
/// The tag of every AEAD this experiment's contract covers (AES-GCM and
/// ChaCha20-Poly1305). AES-CCM-8's shorter tag is not covered.
pub const TAG: usize = 16;
/// RFC 8446 section 5.3: the per-record nonce of those AEADs.
pub const NONCE: usize = 12;
/// RFC 8446 section 5.1: at most 2^14 octets of content.
pub const PLAINTEXT_LIMIT: usize = 16_384;
/// RFC 8446 section 5.4: content, type and padding, at most 2^14 + 1.
pub const INNER_LIMIT: usize = 16_385;
/// RFC 8446 section 5.2: at most 2^14 + 256 octets after the header.
pub const CIPHERTEXT_LIMIT: usize = 16_640;
/// The largest record on the wire.
pub const RECORD_LIMIT: usize = 16_645;
/// RFC 8446 section 4: a 24-bit handshake body length.
pub const MESSAGE_LIMIT: usize = 16_777_215;
/// The longest secret: SHA-384.
pub const SECRET_BYTES: usize = 48;
/// Owned outgoing records waiting for the byte stream below.
pub const SEND_SLOTS: usize = 32;

/// TLS role considered by the connection state.
pub enum Side {
    /// The endpoint that initiates the TLS handshake.
    Client,
    /// The endpoint that responds to the initial client hello.
    Server,
}

/// The phases of `TlsEngineSpec.Phase`, in the same order.
pub enum Phase {
    /// No handshake message has been processed.
    Start,
    /// Expecting the server's answer to the client hello.
    AnswerHello,
    /// Expecting a replacement client hello after a retry.
    RetryHello,
    /// Expecting the server's encrypted extensions.
    EncryptedExtensions,
    /// Selecting the server authentication path.
    ServerAuth,
    /// Expecting the server's certificate.
    ServerCertificate,
    /// Expecting the server's proof of certificate ownership.
    ServerVerify,
    /// Expecting the server's finished message.
    ServerFinished,
    /// Starting the client's remaining handshake messages.
    ClientStart,
    /// Expecting the client's certificate.
    ClientCertificate,
    /// Expecting the client's proof of certificate ownership.
    ClientVerify,
    /// Expecting the client's finished message.
    ClientFinished,
    /// The handshake is complete.
    Connected,
}

/// `TlsEngineSpec.Epoch`: the application tag flips on each key update.
pub enum Epoch {
    /// Records have no protection key.
    Plaintext,
    /// Records use an early-data key.
    Early,
    /// Records use a handshake traffic key.
    Handshake,
    /// Records use application keys with the current key-update generation bit.
    Application(bool),
}

/// A secret of at most `SECRET_BYTES` octets, inline.
pub struct Secret {
    /// Inline secret storage.
    pub bytes: [u8; SECRET_BYTES],
    /// Number of valid secret bytes.
    pub len: u8,
}

impl Secret {
    /// Creates a zeroed secret with no valid bytes.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            bytes: [0; SECRET_BYTES],
            len: 0,
        }
    }
}

/// RFC 8446 section 7.1: every secret the key schedule keeps. A spent
/// secret is overwritten by `Secret::empty`.
pub struct Schedule {
    /// Early secret derived from any pre-shared key.
    pub early: Secret,
    /// Exporter master secret for early data.
    pub early_exporter: Secret,
    /// Secret used to derive handshake traffic keys.
    pub handshake: Secret,
    /// Client handshake traffic secret.
    pub client_handshake: Secret,
    /// Server handshake traffic secret.
    pub server_handshake: Secret,
    /// Master secret used to derive application and exporter secrets.
    pub master: Secret,
    /// Current client application traffic secret.
    pub client_application: Secret,
    /// Current server application traffic secret.
    pub server_application: Secret,
    /// Exporter master secret.
    pub exporter: Secret,
    /// Resumption master secret.
    pub resumption: Secret,
}

impl Schedule {
    /// Creates a schedule with every secret empty.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            early: Secret::empty(),
            early_exporter: Secret::empty(),
            handshake: Secret::empty(),
            client_handshake: Secret::empty(),
            server_handshake: Secret::empty(),
            master: Secret::empty(),
            client_application: Secret::empty(),
            server_application: Secret::empty(),
            exporter: Secret::empty(),
            resumption: Secret::empty(),
        }
    }
}

impl Default for Schedule {
    fn default() -> Self {
        Self::new()
    }
}

/// Record protection keyed for one direction.
///
/// The contract, for the record layout
/// `header (HEADER) || inner || tag (TAG)` held in `record`:
/// `seal` encrypts `inner` in place, authenticating the header as additional
/// data, and writes the tag after it; `open` checks that tag and, only when
/// it holds, decrypts `inner` in place. Neither touches other octets.
pub trait Aead {
    /// Encrypts the inner plaintext and writes its authentication tag.
    fn seal(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize);
    /// Authenticates the record and decrypts it on success.
    fn open(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) -> bool;
}

/// Running transcript hash for TLS 1.3.
///
/// RFC 8446 section 4.4.1 absorbs encoded handshake messages in order. `digest` writes the hash of everything
/// absorbed so far and returns its length, without ending the hash.
pub trait TranscriptHash {
    /// Adds encoded handshake bytes to the transcript.
    fn absorb(&mut self, bytes: &[u8]);
    /// Writes the current digest and returns its length.
    fn digest(&self, out: &mut [u8; SECRET_BYTES]) -> usize;
}

/// Failure to encode, authenticate, or decode a TLS record.
pub enum RecordError {
    /// RFC 8446 section 5.5: the key's record limit is spent.
    SequenceLimit,
    /// Content, inner plaintext or ciphertext over its limit.
    Overflow,
    /// The caller's buffer cannot hold the record.
    Room,
    /// A malformed record header.
    Header,
    /// Authentication failed: `bad_record_mac`.
    BadMac,
    /// RFC 8446 section 5.4: no nonzero octet in the inner plaintext.
    AllZero,
    /// The key is plaintext; nothing to protect with.
    Plaintext,
}

/// One direction's traffic key: its epoch, the keyed AEAD, the static IV,
/// the secret for the next key update, and the record sequence number.
pub struct Traffic<A> {
    /// Traffic epoch of the current key.
    pub epoch: Epoch,
    /// Initialized protection operation for this direction, when keyed.
    pub aead: Option<A>,
    /// Static initialization vector for nonce construction.
    pub iv: [u8; NONCE],
    /// Current traffic secret for deriving the next key.
    pub secret: Secret,
    /// Sequence number of the next record.
    pub sequence: u64,
    /// Records this key may protect: the cipher's usage limit, at most 2^64.
    pub limit: u64,
}

/// What `open` found: the inner content type and the content length. The
/// content is `record[HEADER..HEADER + content]`.
pub struct Opened {
    /// Content type recovered from the authenticated inner plaintext.
    pub kind: u8,
    /// Content length in bytes, excluding its type and padding.
    pub content: usize,
}

/// RFC 8446 section 5.3: the static IV XOR the 64-bit sequence number,
/// left-padded to the IV length.
#[must_use]
pub const fn nonce(iv: &[u8; NONCE], sequence: u64) -> [u8; NONCE] {
    let mut out = *iv;
    out[4] ^= (sequence >> 56) as u8;
    out[5] ^= (sequence >> 48) as u8;
    out[6] ^= (sequence >> 40) as u8;
    out[7] ^= (sequence >> 32) as u8;
    out[8] ^= (sequence >> 24) as u8;
    out[9] ^= (sequence >> 16) as u8;
    out[10] ^= (sequence >> 8) as u8;
    out[11] ^= sequence as u8;
    out
}

/// Writes zero at every position from `from` up to `to`.
pub const fn zero(record: &mut [u8], from: usize, to: usize) {
    let mut at = from;
    while at < to {
        record[at] = 0;
        at += 1;
    }
}

/// RFC 8446 section 5.4: the end of the content, found by scanning back
/// over zero octets from `end`, never below `low`.
#[must_use]
pub const fn content_end(record: &[u8], low: usize, end: usize) -> usize {
    let mut at = end;
    while at > low {
        if record[at - 1] != 0 {
            return at;
        }
        at -= 1;
    }
    at
}

/// RFC 8446 sections 5.1 and 5.2: the protected record header for `length`
/// octets after it.
pub const fn write_header(record: &mut [u8], length: usize) {
    record[0] = 23;
    record[1] = 3;
    record[2] = 3;
    record[3] = (length >> 8) as u8;
    record[4] = length as u8;
}

/// Lays out and seals one record under `aead`. The content is already at
/// `record[HEADER..HEADER + content]`. Returns the record length.
///
/// # Errors
///
/// Returns a record error if content or padding exceeds its limit, or if the buffer is too small.
pub fn seal_record<A: Aead>(
    aead: &A,
    iv: &[u8; NONCE],
    sequence: u64,
    kind: u8,
    record: &mut [u8],
    content: usize,
    padding: usize,
) -> Result<usize, RecordError> {
    if content > PLAINTEXT_LIMIT {
        return Err(RecordError::Overflow);
    }
    if padding > INNER_LIMIT - 1 - content {
        return Err(RecordError::Overflow);
    }
    let inner = content + 1 + padding;
    let total = HEADER + inner + TAG;
    if record.len() < total {
        return Err(RecordError::Room);
    }
    record[HEADER + content] = kind;
    zero(record, HEADER + content + 1, HEADER + inner);
    write_header(record, inner + TAG);
    let n = nonce(iv, sequence);
    aead.seal(&n, record, inner);
    Ok(total)
}

/// Checks the header of the protected record `record[..len]` and returns
/// the inner plaintext length its ciphertext carries.
///
/// # Errors
///
/// Returns a record error for an invalid type or length, a short buffer, or a record above the size limits.
pub const fn check_header(record: &[u8], len: usize) -> Result<usize, RecordError> {
    if len < HEADER + TAG + 1 {
        return Err(RecordError::Header);
    }
    if len > RECORD_LIMIT {
        return Err(RecordError::Overflow);
    }
    if record.len() < len {
        return Err(RecordError::Header);
    }
    if record[0] != 23 {
        return Err(RecordError::Header);
    }
    let declared = (record[3] as usize) * 256 + record[4] as usize;
    if declared != len - HEADER {
        return Err(RecordError::Header);
    }
    let inner = len - HEADER - TAG;
    if inner > INNER_LIMIT {
        return Err(RecordError::Overflow);
    }
    Ok(inner)
}

/// Authenticates and decrypts `record[..len]` under `aead`, then finds the
/// content type at the end of the nonzero content.
///
/// # Errors
///
/// Returns a record error if the header is invalid, authentication fails, or the plaintext has no content type.
pub fn open_record<A: Aead>(
    aead: &A,
    iv: &[u8; NONCE],
    sequence: u64,
    record: &mut [u8],
    len: usize,
) -> Result<Opened, RecordError> {
    let inner = check_header(record, len)?;
    let n = nonce(iv, sequence);
    if !aead.open(&n, record, inner) {
        return Err(RecordError::BadMac);
    }
    let end = content_end(record, HEADER, HEADER + inner);
    if end == HEADER {
        return Err(RecordError::AllZero);
    }
    Ok(Opened {
        kind: record[end - 1],
        content: end - 1 - HEADER,
    })
}

impl<A: Aead> Traffic<A> {
    /// A plaintext direction: no key, sequence zero.
    #[must_use]
    pub const fn plaintext() -> Self {
        Self {
            epoch: Epoch::Plaintext,
            aead: None,
            iv: [0; NONCE],
            secret: Secret::empty(),
            sequence: 0,
            limit: 0,
        }
    }

    /// RFC 8446 section 5.3: a new key starts at sequence zero.
    pub const fn keyed(epoch: Epoch, aead: A, iv: [u8; NONCE], secret: Secret, limit: u64) -> Self {
        Self {
            epoch,
            aead: Some(aead),
            iv,
            secret,
            sequence: 0,
            limit,
        }
    }

    /// Seals one record of `kind` and counts it.
    ///
    /// # Errors
    ///
    /// Returns a record error if a key is absent, its sequence limit is reached, or the record cannot be written.
    pub fn seal(
        &mut self,
        kind: u8,
        record: &mut [u8],
        content: usize,
        padding: usize,
    ) -> Result<usize, RecordError> {
        if self.sequence >= self.limit {
            return Err(RecordError::SequenceLimit);
        }
        let sealed = match &self.aead {
            Some(aead) => seal_record(
                aead,
                &self.iv,
                self.sequence,
                kind,
                record,
                content,
                padding,
            ),
            None => Err(RecordError::Plaintext),
        };
        match sealed {
            Ok(total) => {
                self.sequence += 1;
                Ok(total)
            }
            Err(error) => Err(error),
        }
    }

    /// Opens one record and counts it.
    ///
    /// # Errors
    ///
    /// Returns a record error if a key is absent, its sequence limit is reached, or the record cannot be opened.
    pub fn open(&mut self, record: &mut [u8], len: usize) -> Result<Opened, RecordError> {
        if self.sequence >= self.limit {
            return Err(RecordError::SequenceLimit);
        }
        let opened = match &self.aead {
            Some(aead) => open_record(aead, &self.iv, self.sequence, record, len),
            None => Err(RecordError::Plaintext),
        };
        match opened {
            Ok(found) => {
                self.sequence += 1;
                Ok(found)
            }
            Err(error) => Err(error),
        }
    }
}

/// Receives each complete handshake message: its type and body.
pub trait Handshake {
    /// Accepts one complete message with its wire type and body.
    ///
    /// # Errors
    ///
    /// Returns the TLS alert description when the message is refused.
    fn message(&mut self, kind: u8, body: &[u8]) -> Result<(), u8>;
}

/// Failure to reassemble or deliver a handshake message.
pub enum HandshakeError {
    /// The declared body is longer than the configured limit.
    TooLong,
    /// RFC 8446 section 5.1: a key-changing message did not end its record.
    Boundary,
    /// The handler refused the message with this alert.
    Rejected(u8),
}

/// RFC 8446 section 5.1: the messages after which the key can change. They
/// must end their record.
#[must_use]
pub const fn ends_record(kind: u8) -> bool {
    matches!(kind, 1 | 2 | 5 | 20 | 24)
}

/// The 24-bit body length in a handshake header.
#[must_use]
pub const fn body_length(a: u8, b: u8, c: u8) -> usize {
    (a as usize) * 65536 + (b as usize) * 256 + c as usize
}

/// Storage for a fragmented TLS handshake message.
///
/// The four header octets come
/// first; the body is collected only once its length is known and within
/// `limit`. Each arriving octet is copied at most once and never rescanned.
/// A message wholly inside one record is not copied at all.
pub struct Reassembly {
    /// Handshake header bytes of the current message.
    pub header: [u8; 4],
    /// Number of header bytes received so far.
    pub header_len: usize,
    /// Retained bytes of the current message body.
    pub body: Vec<u8>,
    /// Declared body length after the complete header arrives.
    pub need: usize,
    /// Maximum accepted handshake body length.
    pub limit: usize,
}

impl Reassembly {
    /// `limit` is the longest body accepted, at most `MESSAGE_LIMIT`.
    #[must_use]
    pub const fn new(limit: usize) -> Self {
        let limit = if limit > MESSAGE_LIMIT {
            MESSAGE_LIMIT
        } else {
            limit
        };
        Self {
            header: [0; 4],
            header_len: 0,
            body: Vec::new(),
            need: 0,
            limit,
        }
    }

    /// Whether no part of a message is held.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.header_len == 0
    }

    /// Octets held for the message in progress.
    #[must_use]
    pub const fn held(&self) -> usize {
        self.header_len + self.body.len()
    }

    /// Hands every complete message in `bytes[at..end]` to `handler`, after
    /// absorbing its encoding into `transcript`, and keeps a final fragment.
    ///
    /// # Errors
    ///
    /// Returns a handshake error if a message exceeds the limit, violates its record boundary, or is refused.
    pub fn deliver<T: TranscriptHash, H: Handshake>(
        &mut self,
        transcript: &mut T,
        handler: &mut H,
        bytes: &[u8],
        start: usize,
        end: usize,
    ) -> Result<(), HandshakeError> {
        let mut at = start;
        while at < end {
            at = self.one(transcript, handler, bytes, at, end)?;
        }
        Ok(())
    }

    /// Takes one message, or the rest of the octets as a fragment, from
    /// `bytes[at..end]`, where `at < end`. Returns where it stopped.
    ///
    /// # Errors
    ///
    /// Returns a handshake error for an oversized message, an invalid record boundary, or a refusal by the handler.
    pub fn one<T: TranscriptHash, H: Handshake>(
        &mut self,
        transcript: &mut T,
        handler: &mut H,
        bytes: &[u8],
        at: usize,
        end: usize,
    ) -> Result<usize, HandshakeError> {
        if self.header_len == 0 && end - at >= 4 {
            let need = body_length(bytes[at + 1], bytes[at + 2], bytes[at + 3]);
            if need > self.limit {
                return Err(HandshakeError::TooLong);
            }
            if end - at - 4 >= need {
                return whole(transcript, handler, bytes, at, at + 4 + need, end);
            }
        }
        self.fragment(transcript, handler, bytes, at, end)
    }

    /// Collects header and body octets of a message spanning records.
    ///
    /// # Errors
    ///
    /// Returns a handshake error if the declared length is too large or the completed message is refused or misplaced.
    pub fn fragment<T: TranscriptHash, H: Handshake>(
        &mut self,
        transcript: &mut T,
        handler: &mut H,
        bytes: &[u8],
        at: usize,
        end: usize,
    ) -> Result<usize, HandshakeError> {
        let mut at = at;
        while self.header_len < 4 {
            if at >= end {
                return Ok(at);
            }
            self.header[self.header_len] = bytes[at];
            self.header_len += 1;
            at += 1;
        }
        let need = body_length(self.header[1], self.header[2], self.header[3]);
        if need > self.limit {
            return Err(HandshakeError::TooLong);
        }
        if self.body.is_empty() {
            self.body = Vec::with_capacity(need);
        }
        self.need = need;
        at = self.collect(bytes, at, end);
        if self.body.len() < self.need {
            return Ok(at);
        }
        self.complete(transcript, handler, at, end)
    }

    /// Copies the body octets present, up to the declared length, in one copy.
    pub fn collect(&mut self, bytes: &[u8], at: usize, end: usize) -> usize {
        let wanted = self.need - self.body.len();
        let available = end - at;
        let take = if wanted < available {
            wanted
        } else {
            available
        };
        self.body.extend_from_slice(&bytes[at..at + take]);
        at + take
    }

    /// Hands over the collected message and starts the next one empty.
    ///
    /// # Errors
    ///
    /// Returns a handshake error if delivery is refused or a key-changing message does not end the record.
    pub fn complete<T: TranscriptHash, H: Handshake>(
        &mut self,
        transcript: &mut T,
        handler: &mut H,
        at: usize,
        end: usize,
    ) -> Result<usize, HandshakeError> {
        transcript.absorb(&self.header);
        transcript.absorb(&self.body);
        let kind = self.header[0];
        let taken = handler.message(kind, &self.body);
        self.header_len = 0;
        self.need = 0;
        self.body = Vec::new();
        finish(taken, kind, at, end)
    }
}

/// A message wholly inside `bytes[at..stop]`: absorbed and handed over in
/// place, with no copy.
///
/// # Errors
///
/// Returns a handshake error if the handler refuses the message or its type requires the record to end here.
pub fn whole<T: TranscriptHash, H: Handshake>(
    transcript: &mut T,
    handler: &mut H,
    bytes: &[u8],
    at: usize,
    stop: usize,
    end: usize,
) -> Result<usize, HandshakeError> {
    transcript.absorb(&bytes[at..stop]);
    let kind = bytes[at];
    let taken = handler.message(kind, &bytes[at + 4..stop]);
    finish(taken, kind, stop, end)
}

/// The handler's verdict, then RFC 8446 section 5.1's record boundary.
///
/// # Errors
///
/// Returns a handshake error for the handler's alert or a key change before the end of the record.
pub const fn finish(
    taken: Result<(), u8>,
    kind: u8,
    at: usize,
    end: usize,
) -> Result<usize, HandshakeError> {
    match taken {
        Ok(()) => {}
        Err(alert) => return Err(HandshakeError::Rejected(alert)),
    }
    if ends_record(kind) && at != end {
        return Err(HandshakeError::Boundary);
    }
    Ok(at)
}

/// Failure while processing a received record or its contents.
pub enum Error {
    /// A record failed validation or authentication.
    Record(RecordError),
    /// The handshake content could not be reassembled or accepted.
    Handshake(HandshakeError),
    /// RFC 8446 section 5: a record type that is not allowed here.
    Unexpected,
}

/// What one received record gave the connection.
pub enum Received {
    /// Handshake octets were taken by the reassembly.
    Handshake,
    /// Application data at `record[start..start + len]`.
    Application {
        /// Start of the authenticated application content in the record.
        start: usize,
        /// Length of the content in bytes.
        len: usize,
    },
    /// An alert: level and description.
    Alert {
        /// TLS alert level byte.
        level: u8,
        /// TLS alert description byte.
        description: u8,
    },
    /// An unprotected `change_cipher_spec`, ignored.
    Ignored,
}

/// State of an outstanding peer-requested key update.
pub enum KeyUpdate {
    /// No update is awaiting a response.
    Idle,
    /// A key update is awaiting a response.
    Pending,
}

/// Fixed state for one TLS 1.3 connection.
///
/// This stores the parts of `TlsEngineSpec.State` that hold bytes or keys:
/// phase, transcript, both traffic directions and the early ones, the key
/// schedule, the handshake reassembly, and owned outgoing records.
pub struct Connection<A, T, B> {
    /// Client or server role.
    pub side: Side,
    /// Current handshake phase.
    pub phase: Phase,
    /// Hash state for encoded handshake messages.
    pub transcript: T,
    /// Current inbound traffic state.
    pub read: Traffic<A>,
    /// Current outbound traffic state.
    pub write: Traffic<A>,
    /// Inbound early-data traffic state.
    pub early_read: Traffic<A>,
    /// Outbound early-data traffic state.
    pub early_write: Traffic<A>,
    /// Secrets retained by the key schedule.
    pub schedule: Schedule,
    /// The current inbound handshake fragment.
    pub incoming: Reassembly,
    /// Owned records waiting to be written to the stream.
    pub send: Buffers<B, SEND_SLOTS>,
    /// Whether a peer-requested key update is outstanding.
    pub key_update: KeyUpdate,
    /// Whether the peer closed its sending direction.
    pub read_closed: bool,
    /// Whether the local sending direction is closed.
    pub write_closed: bool,
    /// Whether connection processing has failed.
    pub failed: bool,
}

impl<A: Aead, T: TranscriptHash, B: AsRef<[u8]>> Connection<A, T, B> {
    /// Creates a connection before its first message.
    ///
    /// `message_limit` bounds the handshake body held for reassembly.
    ///
    /// # Panics
    ///
    /// Panics if the shared buffer constructor rejects the fixed send layout.
    pub fn new(side: Side, transcript: T, message_limit: usize) -> Self {
        let Some(send) = Buffers::new(SEND_SLOTS * RECORD_LIMIT, RECORD_LIMIT, RECORD_LIMIT) else {
            panic!("fixed send layout");
        };
        Self {
            side,
            phase: Phase::Start,
            transcript,
            read: Traffic::plaintext(),
            write: Traffic::plaintext(),
            early_read: Traffic::plaintext(),
            early_write: Traffic::plaintext(),
            schedule: Schedule::new(),
            incoming: Reassembly::new(message_limit),
            send,
            key_update: KeyUpdate::Idle,
            read_closed: false,
            write_closed: false,
            failed: false,
        }
    }

    /// Queues one owned outgoing record, or hands it back when full.
    ///
    /// # Errors
    ///
    /// Returns the owned record if it cannot fit in the send queue.
    pub fn queue_record(&mut self, record: Octets<B>) -> Result<(), Octets<B>> {
        self.send.push(record)
    }

    /// The oldest outgoing record, for the byte stream below.
    pub fn take_record(&mut self) -> Option<Octets<B>> {
        self.send.pop()
    }

    /// Processes the record `record[..len]` under the current read key.
    ///
    /// # Errors
    ///
    /// Returns an error if the record cannot be opened or its content cannot be dispatched.
    pub fn receive<H: Handshake>(
        &mut self,
        handler: &mut H,
        record: &mut [u8],
        len: usize,
    ) -> Result<Received, Error> {
        match self.read.epoch {
            Epoch::Plaintext => self.receive_plain(handler, record, len),
            _ => self.receive_protected(handler, record, len),
        }
    }

    /// RFC 8446 section 5.1: an unprotected record.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid header, excess length, or unexpected content.
    pub fn receive_plain<H: Handshake>(
        &mut self,
        handler: &mut H,
        record: &[u8],
        len: usize,
    ) -> Result<Received, Error> {
        if len < HEADER {
            return Err(Error::Record(RecordError::Header));
        }
        if len > HEADER + PLAINTEXT_LIMIT {
            return Err(Error::Record(RecordError::Overflow));
        }
        if record.len() < len {
            return Err(Error::Record(RecordError::Header));
        }
        let declared = (record[3] as usize) * 256 + record[4] as usize;
        if declared != len - HEADER {
            return Err(Error::Record(RecordError::Header));
        }
        self.content(handler, record, record[0], HEADER, len)
    }

    /// RFC 8446 section 5.2: a protected record.
    ///
    /// # Errors
    ///
    /// Returns an error if record protection or content dispatch fails.
    pub fn receive_protected<H: Handshake>(
        &mut self,
        handler: &mut H,
        record: &mut [u8],
        len: usize,
    ) -> Result<Received, Error> {
        match self.read.open(record, len) {
            Ok(opened) => self.content(
                handler,
                record,
                opened.kind,
                HEADER,
                HEADER + opened.content,
            ),
            Err(error) => Err(Error::Record(error)),
        }
    }

    /// Dispatches content of `kind` at `record[start..end]`.
    ///
    /// # Errors
    ///
    /// Returns an error for unexpected content or a failed handshake delivery.
    pub fn content<H: Handshake>(
        &mut self,
        handler: &mut H,
        record: &[u8],
        kind: u8,
        start: usize,
        end: usize,
    ) -> Result<Received, Error> {
        match kind {
            22 => {
                if start >= end {
                    return Err(Error::Unexpected);
                }
                match self
                    .incoming
                    .deliver(&mut self.transcript, handler, record, start, end)
                {
                    Ok(()) => Ok(Received::Handshake),
                    Err(error) => Err(Error::Handshake(error)),
                }
            }
            23 => match self.read.epoch {
                Epoch::Plaintext => Err(Error::Unexpected),
                _ => Ok(Received::Application {
                    start,
                    len: end - start,
                }),
            },
            21 => {
                if end - start != 2 {
                    return Err(Error::Unexpected);
                }
                Ok(Received::Alert {
                    level: record[start],
                    description: record[start + 1],
                })
            }
            20 => Ok(Received::Ignored),
            _ => Err(Error::Unexpected),
        }
    }
}

/// Test and benchmark implementations of the record contracts.
///
/// These implementations exercise the call shapes and byte counts.
/// `Mask` is a keyed XOR with a one-pass checksum tag, and `Checksum` is a
/// running sum. They exercise the call shapes and the byte counts only.
pub mod testing {
    use super::{Aead, HEADER, NONCE, SECRET_BYTES, TAG, TranscriptHash};

    /// Not a cipher. XORs each inner octet with a key and nonce octet and
    /// tags header and ciphertext with a position-weighted checksum.
    pub struct Mask {
        /// Test key mixed into each byte and checksum tag.
        pub key: [u8; 16],
    }

    impl Mask {
        const fn pad(&self, nonce: &[u8; NONCE], i: usize) -> u8 {
            self.key[i % 16] ^ nonce[i % NONCE]
        }

        const fn tag(&self, nonce: &[u8; NONCE], record: &[u8], inner: usize) -> [u8; TAG] {
            let mut tag = self.key;
            let mut k = 0;
            while k < NONCE {
                tag[k] ^= nonce[k];
                k += 1;
            }
            let mut i = 0;
            while i < HEADER + inner {
                let slot = i % TAG;
                tag[slot] = tag[slot].wrapping_mul(31).wrapping_add(record[i]);
                i += 1;
            }
            tag
        }
    }

    impl Aead for Mask {
        fn seal(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) {
            let mut i = 0;
            while i < inner {
                record[HEADER + i] ^= self.pad(nonce, i);
                i += 1;
            }
            let tag = self.tag(nonce, record, inner);
            let mut j = 0;
            while j < TAG {
                record[HEADER + inner + j] = tag[j];
                j += 1;
            }
        }

        fn open(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) -> bool {
            let tag = self.tag(nonce, record, inner);
            let mut same = true;
            let mut j = 0;
            while j < TAG {
                same &= record[HEADER + inner + j] == tag[j];
                j += 1;
            }
            if !same {
                return false;
            }
            let mut i = 0;
            while i < inner {
                record[HEADER + i] ^= self.pad(nonce, i);
                i += 1;
            }
            true
        }
    }

    /// Not a hash. A running sum of the absorbed octets and their count.
    pub struct Checksum {
        /// Current wrapping checksum.
        pub sum: u64,
        /// Number of absorbed bytes, wrapping at the counter limit.
        pub count: u64,
    }

    impl TranscriptHash for Checksum {
        fn absorb(&mut self, bytes: &[u8]) {
            let mut i = 0;
            while i < bytes.len() {
                self.sum = self.sum.wrapping_mul(257).wrapping_add(u64::from(bytes[i]));
                i += 1;
            }
            self.count = self.count.wrapping_add(bytes.len() as u64);
        }

        fn digest(&self, out: &mut [u8; SECRET_BYTES]) -> usize {
            let mut i = 0;
            while i < 8 {
                out[i] = (self.sum >> (8 * i)) as u8;
                out[8 + i] = (self.count >> (8 * i)) as u8;
                i += 1;
            }
            16
        }
    }
}

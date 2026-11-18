#![no_std]
// Explicit matches instead of `?`, and nested ifs instead of `&&`, are the
// shapes Aeneas translates without axioms or copied continuations.
#![allow(clippy::question_mark, clippy::collapsible_if)]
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
pub const PLAINTEXT_LIMIT: usize = 16384;
/// RFC 8446 section 5.4: content, type and padding, at most 2^14 + 1.
pub const INNER_LIMIT: usize = 16385;
/// RFC 8446 section 5.2: at most 2^14 + 256 octets after the header.
pub const CIPHERTEXT_LIMIT: usize = 16640;
/// The largest record on the wire.
pub const RECORD_LIMIT: usize = 16645;
/// RFC 8446 section 4: a 24-bit handshake body length.
pub const MESSAGE_LIMIT: usize = 16777215;
/// The longest secret: SHA-384.
pub const SECRET_BYTES: usize = 48;
/// Owned outgoing records waiting for the byte stream below.
pub const SEND_SLOTS: usize = 32;

pub enum Side {
    Client,
    Server,
}

/// The phases of `TlsEngineSpec.Phase`, in the same order.
pub enum Phase {
    Start,
    AnswerHello,
    RetryHello,
    EncryptedExtensions,
    ServerAuth,
    ServerCertificate,
    ServerVerify,
    ServerFinished,
    ClientStart,
    ClientCertificate,
    ClientVerify,
    ClientFinished,
    Connected,
}

/// `TlsEngineSpec.Epoch`: the application tag flips on each key update.
pub enum Epoch {
    Plaintext,
    Early,
    Handshake,
    Application(bool),
}

/// A secret of at most `SECRET_BYTES` octets, inline.
pub struct Secret {
    pub bytes: [u8; SECRET_BYTES],
    pub len: u8,
}

impl Secret {
    pub fn empty() -> Self {
        Self {
            bytes: [0; SECRET_BYTES],
            len: 0,
        }
    }
}

/// RFC 8446 section 7.1: every secret the key schedule keeps. A spent
/// secret is overwritten by `Secret::empty`.
pub struct Schedule {
    pub early: Secret,
    pub early_exporter: Secret,
    pub handshake: Secret,
    pub client_handshake: Secret,
    pub server_handshake: Secret,
    pub master: Secret,
    pub client_application: Secret,
    pub server_application: Secret,
    pub exporter: Secret,
    pub resumption: Secret,
}

impl Schedule {
    pub fn new() -> Self {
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

/// An AEAD keyed for one direction. The contract, for the record layout
/// `header (HEADER) || inner || tag (TAG)` held in `record`:
/// `seal` encrypts `inner` in place, authenticating the header as additional
/// data, and writes the tag after it; `open` checks that tag and, only when
/// it holds, decrypts `inner` in place. Neither touches other octets.
pub trait Aead {
    fn seal(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize);
    fn open(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) -> bool;
}

/// The running transcript hash of RFC 8446 section 4.4.1: absorbs encoded
/// handshake messages in order; `digest` writes the hash of everything
/// absorbed so far and returns its length, without ending the hash.
pub trait TranscriptHash {
    fn absorb(&mut self, bytes: &[u8]);
    fn digest(&self, out: &mut [u8; SECRET_BYTES]) -> usize;
}

pub enum RecordError {
    /// RFC 8446 section 5.5: the key's record limit is spent.
    SequenceLimit,
    /// Content, inner plaintext or ciphertext over its limit.
    Overflow,
    /// The caller's buffer cannot hold the record.
    Room,
    /// A malformed record header.
    Header,
    /// Authentication failed: bad_record_mac.
    BadMac,
    /// RFC 8446 section 5.4: no nonzero octet in the inner plaintext.
    AllZero,
    /// The key is plaintext; nothing to protect with.
    Plaintext,
}

/// One direction's traffic key: its epoch, the keyed AEAD, the static IV,
/// the secret for the next key update, and the record sequence number.
pub struct Traffic<A> {
    pub epoch: Epoch,
    pub aead: Option<A>,
    pub iv: [u8; NONCE],
    pub secret: Secret,
    pub sequence: u64,
    /// Records this key may protect: the cipher's usage limit, at most 2^64.
    pub limit: u64,
}

/// What `open` found: the inner content type and the content length. The
/// content is `record[HEADER..HEADER + content]`.
pub struct Opened {
    pub kind: u8,
    pub content: usize,
}

/// RFC 8446 section 5.3: the static IV XOR the 64-bit sequence number,
/// left-padded to the IV length.
pub fn nonce(iv: &[u8; NONCE], sequence: u64) -> [u8; NONCE] {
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
pub fn zero(record: &mut [u8], from: usize, to: usize) {
    let mut at = from;
    while at < to {
        record[at] = 0;
        at += 1;
    }
}

/// RFC 8446 section 5.4: the end of the content, found by scanning back
/// over zero octets from `end`, never below `low`.
pub fn content_end(record: &[u8], low: usize, end: usize) -> usize {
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
pub fn write_header(record: &mut [u8], length: usize) {
    record[0] = 23;
    record[1] = 3;
    record[2] = 3;
    record[3] = (length >> 8) as u8;
    record[4] = length as u8;
}

/// Lays out and seals one record under `aead`. The content is already at
/// `record[HEADER..HEADER + content]`. Returns the record length.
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
pub fn check_header(record: &[u8], len: usize) -> Result<usize, RecordError> {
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
pub fn open_record<A: Aead>(
    aead: &A,
    iv: &[u8; NONCE],
    sequence: u64,
    record: &mut [u8],
    len: usize,
) -> Result<Opened, RecordError> {
    let inner = match check_header(record, len) {
        Ok(inner) => inner,
        Err(error) => return Err(error),
    };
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
    pub fn plaintext() -> Self {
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
    pub fn keyed(epoch: Epoch, aead: A, iv: [u8; NONCE], secret: Secret, limit: u64) -> Self {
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
    fn message(&mut self, kind: u8, body: &[u8]) -> Result<(), u8>;
}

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
pub fn ends_record(kind: u8) -> bool {
    matches!(kind, 1 | 2 | 5 | 20 | 24)
}

/// The 24-bit body length in a handshake header.
pub fn body_length(a: u8, b: u8, c: u8) -> usize {
    (a as usize) * 65536 + (b as usize) * 256 + c as usize
}

/// A handshake message arriving in fragments. The four header octets come
/// first; the body is collected only once its length is known and within
/// `limit`. Each arriving octet is copied at most once and never rescanned.
/// A message wholly inside one record is not copied at all.
pub struct Reassembly {
    pub header: [u8; 4],
    pub header_len: usize,
    pub body: Vec<u8>,
    pub need: usize,
    pub limit: usize,
}

impl Reassembly {
    /// `limit` is the longest body accepted, at most `MESSAGE_LIMIT`.
    pub fn new(limit: usize) -> Self {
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
    pub fn is_empty(&self) -> bool {
        self.header_len == 0
    }

    /// Octets held for the message in progress.
    pub fn held(&self) -> usize {
        self.header_len + self.body.len()
    }

    /// Hands every complete message in `bytes[at..end]` to `handler`, after
    /// absorbing its encoding into `transcript`, and keeps a final fragment.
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
            match self.one(transcript, handler, bytes, at, end) {
                Ok(next) => at = next,
                Err(error) => return Err(error),
            }
        }
        Ok(())
    }

    /// Takes one message, or the rest of the octets as a fragment, from
    /// `bytes[at..end]`, where `at < end`. Returns where it stopped.
    pub fn one<T: TranscriptHash, H: Handshake>(
        &mut self,
        transcript: &mut T,
        handler: &mut H,
        bytes: &[u8],
        at: usize,
        end: usize,
    ) -> Result<usize, HandshakeError> {
        if self.header_len == 0 {
            if end - at >= 4 {
                let need = body_length(bytes[at + 1], bytes[at + 2], bytes[at + 3]);
                if need > self.limit {
                    return Err(HandshakeError::TooLong);
                }
                if end - at - 4 >= need {
                    return whole(transcript, handler, bytes, at, at + 4 + need, end);
                }
            }
        }
        self.fragment(transcript, handler, bytes, at, end)
    }

    /// Collects header and body octets of a message spanning records.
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
pub fn finish(
    taken: Result<(), u8>,
    kind: u8,
    at: usize,
    end: usize,
) -> Result<usize, HandshakeError> {
    match taken {
        Ok(()) => {}
        Err(alert) => return Err(HandshakeError::Rejected(alert)),
    }
    if ends_record(kind) {
        if at != end {
            return Err(HandshakeError::Boundary);
        }
    }
    Ok(at)
}

pub enum Error {
    Record(RecordError),
    Handshake(HandshakeError),
    /// RFC 8446 section 5: a record type that is not allowed here.
    Unexpected,
}

/// What one received record gave the connection.
pub enum Received {
    /// Handshake octets were taken by the reassembly.
    Handshake,
    /// Application data at `record[start..start + len]`.
    Application { start: usize, len: usize },
    /// An alert: level and description.
    Alert { level: u8, description: u8 },
    /// An unprotected change_cipher_spec, ignored.
    Ignored,
}

/// The connection state of `TlsEngineSpec.State` that holds bytes or keys:
/// phase, transcript, both traffic directions and the early ones, the key
/// schedule, the handshake reassembly, and owned outgoing records.
pub struct Connection<A, T, B> {
    pub side: Side,
    pub phase: Phase,
    pub transcript: T,
    pub read: Traffic<A>,
    pub write: Traffic<A>,
    pub early_read: Traffic<A>,
    pub early_write: Traffic<A>,
    pub schedule: Schedule,
    pub incoming: Reassembly,
    pub send: Buffers<B, SEND_SLOTS>,
    pub update_pending: bool,
    pub read_closed: bool,
    pub write_closed: bool,
    pub failed: bool,
}

impl<A: Aead, T: TranscriptHash, B: AsRef<[u8]>> Connection<A, T, B> {
    /// A connection before its first message. `message_limit` bounds a held
    /// handshake message; `send_capacity` bounds queued outgoing octets.
    pub fn new(side: Side, transcript: T, message_limit: usize) -> Self {
        let send = match Buffers::new(SEND_SLOTS * RECORD_LIMIT, RECORD_LIMIT, RECORD_LIMIT) {
            Some(queue) => queue,
            None => panic!("fixed send layout"),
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
            update_pending: false,
            read_closed: false,
            write_closed: false,
            failed: false,
        }
    }

    /// Queues one owned outgoing record, or hands it back when full.
    pub fn queue_record(&mut self, record: Octets<B>) -> Result<(), Octets<B>> {
        self.send.push(record)
    }

    /// The oldest outgoing record, for the byte stream below.
    pub fn take_record(&mut self) -> Option<Octets<B>> {
        self.send.pop()
    }

    /// Processes the record `record[..len]` under the current read key.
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

/// Stand-in contracts for tests and the benchmark. Neither is cryptography:
/// `Mask` is a keyed XOR with a one-pass checksum tag, and `Checksum` is a
/// running sum. They exercise the call shapes and the byte counts only.
pub mod testing {
    use super::{Aead, HEADER, NONCE, SECRET_BYTES, TAG, TranscriptHash};

    /// Not a cipher. XORs each inner octet with a key and nonce octet and
    /// tags header and ciphertext with a position-weighted checksum.
    pub struct Mask {
        pub key: [u8; 16],
    }

    impl Mask {
        fn pad(&self, nonce: &[u8; NONCE], i: usize) -> u8 {
            self.key[i % 16] ^ nonce[i % NONCE]
        }

        fn tag(&self, nonce: &[u8; NONCE], record: &[u8], inner: usize) -> [u8; TAG] {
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
        pub sum: u64,
        pub count: u64,
    }

    impl TranscriptHash for Checksum {
        fn absorb(&mut self, bytes: &[u8]) {
            let mut i = 0;
            while i < bytes.len() {
                self.sum = self.sum.wrapping_mul(257).wrapping_add(bytes[i] as u64);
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

//! Record framing and protection (RFC 8446, sections 5.1–5.5).

use alloc::{vec, vec::Vec};
use fictionet_core::Piece;

/// Number of octets in the outer record header.
pub const HEADER: usize = 5;
/// Number of octets in a record protection nonce.
pub const NONCE: usize = 12;
/// Maximum plaintext content length in octets.
pub const PLAINTEXT_LIMIT: usize = 16_384;
/// Maximum protected plaintext length, including its content type, in octets.
pub const INNER_LIMIT: usize = 16_385;
/// Maximum ciphertext fragment length in octets.
pub const CIPHERTEXT_LIMIT: usize = 16_640;
/// Maximum cipher expansion in octets.
pub const EXPANSION_LIMIT: usize = 255;

/// The outer envelope of a complete TLS record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// The outer content type.
    pub kind: u8,
    /// The legacy record version.
    pub version: u16,
    /// Fragment length after the header, in octets.
    pub length: usize,
}

/// A record envelope that cannot be framed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// The declared fragment exceeds the ciphertext limit.
    Overflow,
    /// The input length differs from the complete declared record length.
    Length,
}

/// Decodes the outer envelope of one complete record. The receiver checks
/// content type, plaintext size and handshake state after framing.
///
/// # Errors
/// Returns a length error for an incomplete or overlong record, or an
/// overflow error when the declared fragment exceeds the ciphertext limit.
pub const fn decode(wire: &[u8]) -> Result<Header, FrameError> {
    if wire.len() < HEADER {
        return Err(FrameError::Length);
    }
    let length = (wire[3] as usize) * 256 + wire[4] as usize;
    if length > CIPHERTEXT_LIMIT {
        return Err(FrameError::Overflow);
    }
    if wire.len() - HEADER != length {
        return Err(FrameError::Length);
    }
    Ok(Header {
        kind: wire[0],
        version: (wire[1] as u16) * 256 + wire[2] as u16,
        length,
    })
}

/// A keyed in-place record cipher.
///
/// The first five octets are additional data. `seal` encrypts the next
/// `inner` octets and writes the configured
/// expansion immediately after them. `open` authenticates the same extent
/// and decrypts those octets on success. A failed `open` may leave any
/// bytes in the extent. Each key seals at most once per nonce: a record that
/// may have to wait for output room is copied before it is opened, not
/// sealed again.
pub trait Aead {
    /// Length added by this installed cipher and suite.
    fn expansion(&self) -> usize;

    /// Encrypt the inner plaintext and append its authentication tag.
    fn seal(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize);
    /// Authenticate and decrypt the inner plaintext.
    fn open(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) -> bool;
}

/// A key's write budget. A full sequence space allows the last u64 nonce
/// and records exhaustion separately, so the next call cannot wrap it.
pub enum UsageLimit {
    /// Limit the record count while retaining the content type's alert reserve.
    Records(u64),
    /// Use the full sequence space while retaining the content type's alert reserve.
    SequenceSpace,
}

/// Records retained after writing an alert, handshake, or application record.
#[must_use]
pub const fn write_reserve(kind: u8) -> u64 {
    match kind {
        21 => 0,
        22 => 1,
        _ => 2,
    }
}

/// A record that cannot be protected or opened.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProtectError {
    /// The outer record envelope is invalid.
    Frame(FrameError),
    /// The key's record or sequence budget is exhausted.
    SequenceLimit,
    /// The content type or its content length is invalid.
    RecordType,
    /// The supplied buffer cannot hold the protected record.
    Room,
    /// Plaintext, padding or ciphertext exceeds its protocol limit.
    Overflow,
    /// Authentication failed or the ciphertext cannot contain its tag.
    BadMac,
    /// The authenticated plaintext contains no nonzero content type.
    AllZero,
}

/// Authenticated content remaining after removal of padding and content type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opened {
    /// The authenticated inner content type.
    pub kind: u8,
    /// The plaintext content length in octets.
    pub content: usize,
}

/// An encoded alert for the current write protection.
pub enum AlertRecord {
    /// A complete plaintext alert record.
    Plaintext([u8; 7]),
    /// A complete encrypted alert record.
    Protected(Vec<u8>),
}

/// Reusable send storage with room for any `TLSCiphertext` record.
pub struct SendBuffer {
    bytes: Vec<u8>,
}

impl SendBuffer {
    /// Allocate one record buffer for repeated use by the transport.
    #[must_use]
    pub fn new() -> Self {
        Self {
            bytes: vec![0; HEADER + CIPHERTEXT_LIMIT],
        }
    }
}

impl Default for SendBuffer {
    fn default() -> Self {
        Self::new()
    }
}

/// A sealed record stored in its reusable send buffer.
pub struct WireRecord {
    buffer: SendBuffer,
    wire_bytes: usize,
}

impl WireRecord {
    /// The complete TLS record, including the authenticated header.
    #[must_use]
    pub fn wire(&self) -> &[u8] {
        &self.buffer.bytes[..self.wire_bytes]
    }

    /// Recover the send buffer once the wire record has left the transport.
    #[must_use]
    pub fn recycle(self) -> SendBuffer {
        self.buffer
    }
}

/// The regular write direction, used for alerts unless an accepted early
/// write key is active.
pub enum WriteKey<A> {
    /// Alerts are sent without encryption before keys are installed.
    Plaintext,
    /// Alerts are encrypted with the installed regular traffic key.
    Protected(Traffic<A>),
}

impl<A: Aead> WriteKey<A> {
    /// Encode an alert, returning none when the traffic key has no budget.
    pub fn alert(&mut self, level: u8, description: u8) -> Option<AlertRecord> {
        match self {
            Self::Plaintext => Some(AlertRecord::Plaintext([21, 3, 3, 0, 2, level, description])),
            Self::Protected(direction) => direction.protect_alert(level, description),
        }
    }
}

/// One direction's installed key. All checks preceding an encryption
/// refusal leave the caller's record buffer and the sequence unchanged.
pub struct Traffic<A> {
    aead: A,
    iv: [u8; NONCE],
    sequence: u64,
    write_limit: UsageLimit,
    expansion: usize,
    exhausted: bool,
}

impl<A: Aead> Traffic<A> {
    /// Install a key at sequence zero, rejecting excessive cipher expansion.
    pub fn new(aead: A, iv: [u8; NONCE], write_limit: UsageLimit) -> Option<Self> {
        let expansion = aead.expansion();
        if expansion > EXPANSION_LIMIT {
            return None;
        }
        Some(Self {
            aead,
            iv,
            sequence: 0,
            write_limit,
            expansion,
            exhausted: false,
        })
    }

    /// The next record sequence number, or none after sequence exhaustion.
    pub const fn next_sequence(&self) -> Option<u64> {
        if self.exhausted {
            None
        } else {
            Some(self.sequence)
        }
    }

    pub(crate) fn protect_alert(&mut self, level: u8, description: u8) -> Option<AlertRecord> {
        if !self.write_available(21) {
            return None;
        }
        let mut wire = vec![0; HEADER + 3 + self.expansion];
        wire[HEADER] = level;
        wire[HEADER + 1] = description;
        match self.seal(21, &mut wire, 2, 0) {
            Ok(_) => Some(AlertRecord::Protected(wire)),
            Err(_) => unreachable!("the alert fits an available traffic key"),
        }
    }

    pub(crate) fn protect_application(
        &mut self,
        mut buffer: SendBuffer,
        payload: &[u8],
    ) -> Result<WireRecord, SendBuffer> {
        if payload.len() > PLAINTEXT_LIMIT {
            return Err(buffer);
        }
        if !self.write_available(23) {
            return Err(buffer);
        }
        buffer.bytes[HEADER..HEADER + payload.len()].copy_from_slice(payload);
        match self.seal(23, &mut buffer.bytes, payload.len(), 0) {
            Ok(wire_bytes) => Ok(WireRecord { buffer, wire_bytes }),
            Err(_) => unreachable!("the application payload fits the available key and buffer"),
        }
    }

    pub(crate) const fn advance(&mut self) {
        if self.sequence == u64::MAX {
            self.exhausted = true;
        } else {
            self.sequence += 1;
        }
    }

    /// Whether the key can send this content type while preserving alert room.
    pub const fn write_available(&self, kind: u8) -> bool {
        if self.exhausted {
            return false;
        }
        match self.write_limit {
            UsageLimit::Records(limit) => {
                if self.sequence >= limit {
                    return false;
                }
                write_reserve(kind) < limit - self.sequence
            }
            UsageLimit::SequenceSpace => self.sequence <= u64::MAX - write_reserve(kind),
        }
    }

    /// Seals the content already at `record[HEADER..HEADER + content]`.
    ///
    /// # Errors
    /// Returns an error for an exhausted key, invalid content type or size,
    /// excessive padding, or insufficient buffer room. Refusal changes nothing.
    pub fn seal(
        &mut self,
        kind: u8,
        wire: &mut [u8],
        content: usize,
        padding: usize,
    ) -> Result<usize, ProtectError> {
        if !self.write_available(kind) {
            return Err(ProtectError::SequenceLimit);
        }
        if !content_ok(kind, content) {
            return Err(ProtectError::RecordType);
        }
        if content > PLAINTEXT_LIMIT {
            return Err(ProtectError::Overflow);
        }
        if padding > PLAINTEXT_LIMIT - content {
            return Err(ProtectError::Overflow);
        }
        let inner = content + 1 + padding;
        let total = HEADER + inner + self.expansion;
        if wire.len() < total {
            return Err(ProtectError::Room);
        }
        write_header(wire, 23, 0x0303, inner + self.expansion);
        wire[HEADER + content] = kind;
        zero(wire, HEADER + content + 1, HEADER + inner);
        self.aead
            .seal(&nonce(&self.iv, self.sequence), &mut wire[..total], inner);
        self.advance();
        Ok(total)
    }

    /// Opens one protected outer record, authenticating its received header.
    /// The content at `record[HEADER..HEADER + opened.content]` can be kept
    /// as a range of the same buffer.
    ///
    /// # Errors
    /// Returns an error for invalid framing or content type, sequence exhaustion,
    /// authentication failure, excessive plaintext, or a missing inner type.
    pub fn open(&mut self, wire: &mut [u8]) -> Result<Opened, ProtectError> {
        let header = match decode(wire) {
            Ok(header) => header,
            Err(error) => return Err(ProtectError::Frame(error)),
        };
        if header.kind != 23 {
            return Err(ProtectError::RecordType);
        }
        let opened = self.inspect_ciphertext(wire, header.length)?;
        self.advance();
        Ok(opened)
    }

    /// Open an already framed ciphertext without committing a sequence number.
    /// The entire original range stays available until delivery can commit.
    pub(crate) fn inspect_ciphertext(
        &self,
        wire: &mut [u8],
        fragment_bytes: usize,
    ) -> Result<Opened, ProtectError> {
        if self.exhausted {
            return Err(ProtectError::SequenceLimit);
        }
        if fragment_bytes < self.expansion {
            return Err(ProtectError::BadMac);
        }
        let inner = fragment_bytes - self.expansion;
        if !self.aead.open(&nonce(&self.iv, self.sequence), wire, inner) {
            return Err(ProtectError::BadMac);
        }
        if inner > INNER_LIMIT {
            return Err(ProtectError::Overflow);
        }
        let end = content_end(wire, HEADER, HEADER + inner);
        if end == HEADER {
            return Err(ProtectError::AllZero);
        }
        Ok(Opened {
            kind: wire[end - 1],
            content: end - 1 - HEADER,
        })
    }

    /// Same operation on an owned range. Successful opening narrows the
    /// range to the plaintext content with no copy or clone of its owner.
    ///
    /// # Errors
    /// Returns the opening error and the entire original buffer range. After a
    /// failure its bytes are unspecified: the record is discarded.
    pub fn open_owned<B: AsRef<[u8]> + AsMut<[u8]>>(
        &mut self,
        mut wire: Piece<B>,
    ) -> Result<(u8, Piece<B>), (ProtectError, Piece<B>)> {
        let opened = match self.open(wire.as_mut()) {
            Ok(opened) => opened,
            Err(error) => return Err((error, wire)),
        };
        fictionet_core::Source::<u8>::skip(&mut wire, HEADER);
        wire.truncate(opened.content);
        Ok((opened.kind, wire))
    }
}

const fn write_header(wire: &mut [u8], kind: u8, version: u16, length: usize) {
    wire[0] = kind;
    wire[1] = (version >> 8) as u8;
    wire[2] = version as u8;
    wire[3] = (length >> 8) as u8;
    wire[4] = length as u8;
}

const fn content_ok(kind: u8, content: usize) -> bool {
    match kind {
        21 => content == 2,
        22 => content != 0,
        23 => true,
        _ => false,
    }
}

const fn plaintext_content_ok(kind: u8, content: usize) -> bool {
    match kind {
        20 => content == 1,
        21 => content == 2,
        22 => content != 0,
        _ => false,
    }
}

/// Places a plaintext header in front of content already in `record`.
/// The caller selects the version from the connection's sending rules.
///
/// # Errors
/// Returns an error for invalid content type or length, excessive plaintext,
/// or insufficient buffer room.
pub const fn seal_plaintext(
    kind: u8,
    version: u16,
    wire: &mut [u8],
    content: usize,
) -> Result<usize, ProtectError> {
    if !plaintext_content_ok(kind, content) {
        return Err(ProtectError::RecordType);
    }
    if content > PLAINTEXT_LIMIT {
        return Err(ProtectError::Overflow);
    }
    let total = HEADER + content;
    if wire.len() < total {
        return Err(ProtectError::Room);
    }
    write_header(wire, kind, version, content);
    Ok(total)
}

/// Left-pad the sequence with zeros and XOR it into the static IV. Each
/// octet is built from the IV itself, not from a copy just written, so the
/// XOR does not wait on a store.
#[must_use]
pub const fn nonce(iv: &[u8; NONCE], sequence: u64) -> [u8; NONCE] {
    [
        iv[0],
        iv[1],
        iv[2],
        iv[3],
        iv[4] ^ (sequence >> 56) as u8,
        iv[5] ^ (sequence >> 48) as u8,
        iv[6] ^ (sequence >> 40) as u8,
        iv[7] ^ (sequence >> 32) as u8,
        iv[8] ^ (sequence >> 24) as u8,
        iv[9] ^ (sequence >> 16) as u8,
        iv[10] ^ (sequence >> 8) as u8,
        iv[11] ^ sequence as u8,
    ]
}

const fn zero(wire: &mut [u8], from: usize, to: usize) {
    let mut at = from;
    while at < to {
        wire[at] = 0;
        at += 1;
    }
}

/// Whether the eight octets from `from` are all zero, read as one range.
fn zero_word(wire: &[u8], from: usize) -> bool {
    let word = &wire[from..from + 8];
    (word[0] | word[1] | word[2] | word[3] | word[4] | word[5] | word[6] | word[7]) == 0
}

/// One past the last nonzero octet of `low..end`, or `low` when every octet
/// there is zero: the end of the content before its padding (RFC 8446
/// section 5.4). Zero padding is skipped a word at a time, then octet by
/// octet. `low` is at most `end`.
fn content_end(wire: &[u8], low: usize, end: usize) -> usize {
    let mut at = end;
    while at - low >= 8 && zero_word(wire, at - 8) {
        at -= 8;
    }
    while at > low {
        if wire[at - 1] != 0 {
            return at;
        }
        at -= 1;
    }
    at
}

#[cfg(test)]
mod tests {
    use super::{Aead, HEADER, NONCE, ProtectError, Traffic, UsageLimit};

    struct NoCipher;

    impl Aead for NoCipher {
        fn expansion(&self) -> usize {
            0
        }

        fn seal(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) {}

        fn open(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) -> bool {
            true
        }
    }

    /// The word-at-a-time scan ends where an octet scan does, for every
    /// content and padding length around the word edges, and reads nothing
    /// outside `low..end`.
    #[test]
    fn content_end_agrees_with_an_octet_scan() {
        for low in [0_usize, HEADER] {
            for end in low..low + 41 {
                for nonzero in low..=end {
                    let mut wire = alloc::vec![0xff_u8; end + 9];
                    wire[low..end].fill(0);
                    if nonzero < end {
                        wire[nonzero] = 1;
                    }
                    let expected = (low..end)
                        .rev()
                        .find(|&at| wire[at] != 0)
                        .map_or(low, |at| at + 1);
                    assert_eq!(super::content_end(&wire, low, end), expected);
                }
            }
        }
    }

    #[test]
    fn final_nonces_preserve_handshake_and_alert_room() {
        for (limit, start, end) in [
            (UsageLimit::Records(u64::MAX), u64::MAX - 3, Some(u64::MAX)),
            (UsageLimit::SequenceSpace, u64::MAX - 2, None),
        ] {
            let mut traffic = Traffic::new(NoCipher, [0; NONCE], limit).unwrap();
            traffic.sequence = start;
            let mut wire = [0xA5; HEADER + 4];
            assert!(traffic.seal(23, &mut wire, 1, 0).is_ok());
            let before = wire;
            for kind in [23, 255] {
                assert_eq!(
                    traffic.seal(kind, &mut wire, 1, 0),
                    Err(ProtectError::SequenceLimit)
                );
                assert_eq!(wire, before);
                assert_eq!(traffic.next_sequence(), Some(start + 1));
            }
            assert!(traffic.seal(22, &mut wire, 1, 0).is_ok());
            let before = wire;
            assert_eq!(
                traffic.seal(22, &mut wire, 1, 0),
                Err(ProtectError::SequenceLimit)
            );
            assert_eq!(wire, before);
            assert_eq!(traffic.next_sequence(), Some(start + 2));
            assert!(traffic.seal(21, &mut wire, 2, 0).is_ok());
            assert_eq!(traffic.next_sequence(), end);
            let before = wire;
            for kind in [21, 22, 23, 255] {
                assert!(!traffic.write_available(kind));
                assert_eq!(
                    traffic.seal(kind, &mut wire, 2, 0),
                    Err(ProtectError::SequenceLimit)
                );
                assert_eq!(wire, before);
                assert_eq!(traffic.next_sequence(), end);
            }
        }
    }

    #[test]
    fn empty_record_budget_never_writes() {
        let mut traffic = Traffic::new(NoCipher, [0; NONCE], UsageLimit::Records(0)).unwrap();
        let mut wire = [0xA5; HEADER + 4];
        let before = wire;
        for kind in [21, 22, 23, 255] {
            assert!(!traffic.write_available(kind));
            assert_eq!(
                traffic.seal(kind, &mut wire, 2, 0),
                Err(ProtectError::SequenceLimit)
            );
            assert_eq!(wire, before);
            assert_eq!(traffic.next_sequence(), Some(0));
        }
    }
}

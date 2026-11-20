//! TLS record, handshake, and extension wire structures.
//!
//! TLS record headers, alerts, `ChangeCipherSpec`, `ClientHello`, `ServerHello`
//! (including `HelloRetryRequest`), `HelloRequest`, `EncryptedExtensions`,
//! Certificate, `ServerKeyExchange`, `CertificateRequest`, `ServerHelloDone`,
//! `ClientKeyExchange`, `CertificateVerify`, Finished, `NewSessionTicket`,
//! `EndOfEarlyData`, `KeyUpdate`, `CertificateStatus`, `CertificateURL`,
//! `CompressedCertificate`, `SupplementalData` and the synthetic `MessageHash`.
//! The wire specifications are RFC 8446 and RFC 5246. Extension structures
//! also follow RFC 6066, 5077, 5746, 7301, 4492, 7919, 7627, 7366,
//! 7685, 6962, 7250, 6520, 5764, 8449 and 8879.
//! PSK key exchanges follow RFC 4279 and 5489; status request lists,
//! delegated credentials and ECH follow RFC 6961, 9345 and 9849.
//! `SupplementalData` follows RFC 4680.
//!
//! Each structure is read whole from the front of its bytes with [`read`]
//! and written with [`write`]. Read a record header before its fragment,
//! and a handshake envelope before its body. Body structures are selected
//! using the negotiated version and key exchange, which are not repeated in
//! those bodies; read a body from only its envelope's bytes. Spans count
//! from the start of the outermost structure. Certificate encodings,
//! signatures, key material and unrecognized extensions remain spans;
//! extensions and certificate entries stay in their original order. The
//! fixed-size structures are `fictionet-pz` structs.
//!
//! These are wire codecs. Negotiation, certificate validation, transcript
//! hashes, signature verification, encryption and reassembly belong to the
//! engine.

use fictionet_codec::emit::{PutBytes, PutUint};
use fictionet_codec::layout::{Layout, List, ListOf, span_at};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Be, Fed, Parse, Seq, Span, Uint};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Flaw, layout};
use fictionet_core::{SM, Source, Time};
use fictionet_pz::network_endian::{U16, U24};
use fictionet_pz::{Choice, FromBytes, IntoBytes};

/// A violation of a TLS wire structure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ends inside a field.
    Cut,
    /// A field or vector has a forbidden length.
    Length,
    /// A discriminant or a fixed field has a forbidden value.
    Value,
    /// A legacy protocol version is not valid for this structure.
    Version,
    /// A fixed compression field is not the null compression method.
    Compression,
    /// An ordered collection has a forbidden number of entries.
    Count,
    /// An extension type occurs more than once in the same vector.
    DuplicateExtension,
    /// A span is invalid, a tag names no choice, an item takes no bytes, or
    /// a value does not fit its field or the room it is written into.
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(value: Flaw) -> Self {
        Self::Shape(value)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Cut => out.write_str("truncated TLS structure"),
            Self::Length => out.write_str("invalid TLS length"),
            Self::Value => out.write_str("invalid TLS field"),
            Self::Version => out.write_str("invalid TLS version"),
            Self::Compression => out.write_str("invalid TLS compression"),
            Self::Count => out.write_str("invalid TLS entry count"),
            Self::DuplicateExtension => out.write_str("duplicate TLS extension"),
            Self::Shape(error) => error.fmt(out),
        }
    }
}

impl core::error::Error for Error {}

/// [`Error::Length`] when `span` is empty.
const fn nonempty(span: Span) -> Result<(), Error> {
    if span.is_empty() {
        Err(Error::Length)
    } else {
        Ok(())
    }
}

/// [`Error::Length`] when `length` is outside `min..=max`.
const fn within(length: usize, min: usize, max: usize) -> Result<(), Error> {
    if length < min || length > max {
        Err(Error::Length)
    } else {
        Ok(())
    }
}

/// [`Error::Length`] when `length` is outside `min..=max` or odd.
const fn pairs(length: usize, min: usize, max: usize) -> Result<(), Error> {
    if length < min || length > max || !length.is_multiple_of(2) {
        Err(Error::Length)
    } else {
        Ok(())
    }
}

/// A nonempty vector behind a `width`-octet length.
fn read_nonempty(reader: &mut Reader<'_>, width: usize) -> Result<Span, Error> {
    let span = reader.vector(width)?;
    nonempty(span)?;
    Ok(span)
}

/// Writes a nonempty vector behind a `width`-octet length.
fn write_nonempty(
    writer: &mut Writer<'_>,
    bytes: &[u8],
    span: Span,
    width: usize,
) -> Result<(), Error> {
    nonempty(span)?;
    writer.vector(bytes, span, width)
}

/// The items behind a `width`-octet length within `min..=max`, checked
/// before the items are read.
fn read_list<T: Wire>(
    reader: &mut Reader<'_>,
    width: usize,
    min: usize,
    max: usize,
) -> Result<List<T>, Error> {
    let length = reader.number(width)? as usize;
    within(length, min, max)?;
    reader.list_of(length)
}

/// Writes the items behind a `width`-octet length within `min..=max`.
fn write_list<T: Wire>(
    writer: &mut Writer<'_>,
    bytes: &[u8],
    list: &List<T>,
    width: usize,
    min: usize,
    max: usize,
) -> Result<(), Error> {
    within(list.span.len(), min, max)?;
    writer.list(bytes, list, width)
}

/// Two-octet items behind a `width`-octet length within `min..=max` and
/// even, checked before the items are read.
fn read_pairs(
    reader: &mut Reader<'_>,
    width: usize,
    min: usize,
    max: usize,
) -> Result<List<u16>, Error> {
    let length = reader.number(width)? as usize;
    pairs(length, min, max)?;
    reader.list_of(length)
}

/// Writes two-octet items behind a `width`-octet length within `min..=max`.
fn write_pairs(
    writer: &mut Writer<'_>,
    bytes: &[u8],
    list: &List<u16>,
    width: usize,
    min: usize,
    max: usize,
) -> Result<(), Error> {
    pairs(list.span.len(), min, max)?;
    writer.list(bytes, list, width)
}

/// A vector of `length` octets behind a `width`-octet length within
/// `0..=max`, checked before the octets are taken.
fn read_bounded(reader: &mut Reader<'_>, width: usize, max: usize) -> Result<Span, Error> {
    let length = reader.number(width)? as usize;
    within(length, 0, max)?;
    reader.span(length)
}

/// The octets a vector of `span` behind a `width`-octet length takes.
const fn vector_size(span: Span, width: usize) -> usize {
    span.len().saturating_add(width)
}

/// A record header, including the TLS 1.2 ciphertext size ceiling.
/// Plaintext is limited to 16384 bytes; TLS 1.3 ciphertext to 16640.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Cut)]
pub struct RecordHeader {
    /// Record content type as carried on the wire.
    #[pz(check(>= 20, else Error::Value))]
    #[pz(check(<= 24, else Error::Value))]
    pub content_type: u8,
    /// Legacy version field from the wire, ignored on receipt (RFC 8446 section 5.1).
    pub legacy_version: U16,
    /// Declared byte length of the following data.
    #[pz(check(<= 18432, else Error::Length))]
    pub length: U16,
}

impl RecordHeader {
    /// The header of the three fields.
    #[must_use]
    pub const fn new(content_type: u8, legacy_version: u16, length: u16) -> Self {
        Self {
            content_type,
            legacy_version: U16::new(legacy_version),
            length: U16::new(length),
        }
    }

    /// The field checks, then: only application data may be empty.
    const fn rules(self) -> Result<(), Error> {
        if let Err(error) = self.validate() {
            return Err(error);
        }
        if self.length.get() == 0 && self.content_type != 23 {
            return Err(Error::Length);
        }
        Ok(())
    }
}

impl Wire for RecordHeader {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let header = reader.read::<Self>()?;
        header.rules()?;
        Ok(header)
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.rules()?;
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

/// A plaintext record. Its version field is read but not checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaintextRecord {
    /// Record content type as carried on the wire.
    pub content_type: u8,
    /// Legacy version field from the wire, ignored on receipt (RFC 8446 section 5.1).
    pub legacy_version: u16,
    /// Span of the plaintext record fragment.
    pub fragment: Span,
}

impl PlaintextRecord {
    const fn check(content_type: u8, length: usize) -> Result<(), Error> {
        if content_type < 20 || content_type > 24 {
            return Err(Error::Value);
        }
        if length > 16384 || length == 0 && content_type != 23 {
            return Err(Error::Length);
        }
        Ok(())
    }
}

impl Wire for PlaintextRecord {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let header = reader.read::<RecordHeader>()?;
        let length = usize::from(header.length.get());
        Self::check(header.content_type, length)?;
        let fragment = reader.span(length)?;
        Ok(Self {
            content_type: header.content_type,
            legacy_version: header.legacy_version.get(),
            fragment,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        Self::check(self.content_type, self.fragment.len())?;
        writer.byte(self.content_type)?;
        writer.number(u64::from(self.legacy_version), 2)?;
        writer.vector(bytes, self.fragment, 2)
    }
    fn size(&self) -> usize {
        3 + vector_size(self.fragment, 2)
    }
}

/// A TLS 1.3 protected record, including its authentication tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ciphertext13 {
    /// Outer content type of a protected TLS 1.3 record.
    pub opaque_type: u8,
    /// Legacy version field from the wire.
    pub legacy_version: u16,
    /// Span of the protected record, including its authentication tag.
    pub encrypted_record: Span,
}

impl Ciphertext13 {
    const fn check(opaque_type: u8, legacy_version: u16, length: usize) -> Result<(), Error> {
        if opaque_type != 23 {
            return Err(Error::Value);
        }
        if legacy_version != 0x0303 {
            return Err(Error::Version);
        }
        within(length, 1, 16640)
    }
}

impl Wire for Ciphertext13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let header = reader.read::<RecordHeader>()?;
        let length = usize::from(header.length.get());
        Self::check(header.content_type, header.legacy_version.get(), length)?;
        let encrypted_record = reader.span(length)?;
        Ok(Self {
            opaque_type: header.content_type,
            legacy_version: header.legacy_version.get(),
            encrypted_record,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        Self::check(
            self.opaque_type,
            self.legacy_version,
            self.encrypted_record.len(),
        )?;
        writer.byte(self.opaque_type)?;
        writer.number(u64::from(self.legacy_version), 2)?;
        writer.vector(bytes, self.encrypted_record, 2)
    }
    fn size(&self) -> usize {
        3 + vector_size(self.encrypted_record, 2)
    }
}

/// A handshake envelope. Its body is read with the corresponding
/// message structure and negotiated TLS version, independently of records.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handshake {
    /// Handshake message type.
    pub kind: u8,
    /// Span of the complete handshake message body.
    pub body: Span,
}

impl Wire for Handshake {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let kind = reader.byte()?;
        let body = reader.vector(3)?;
        Ok(Self { kind, body })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.byte(self.kind)?;
        writer.vector(bytes, self.body, 3)
    }
    fn size(&self) -> usize {
        1 + vector_size(self.body, 3)
    }
}

/// A handshake header for a caller that streams its body separately.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct HandshakeHeader {
    /// Handshake message type.
    pub kind: u8,
    /// Length of the handshake message body in bytes, big-endian.
    pub length: [u8; 3],
}

impl HandshakeHeader {
    /// The header of a body of `length` octets, which must fit in 24 bits.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `length` exceeds `0xff_ffff`.
    pub const fn new(kind: u8, length: u32) -> Result<Self, Error> {
        if length > 0xff_ffff {
            return Err(Error::Length);
        }
        let [_, high, middle, low] = length.to_be_bytes();
        Ok(Self {
            kind,
            length: [high, middle, low],
        })
    }

    /// The length of the body in bytes.
    #[must_use]
    pub const fn length(&self) -> u32 {
        let [high, middle, low] = self.length;
        u32::from_be_bytes([0, high, middle, low])
    }
}

impl Wire for HandshakeHeader {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

/// An alert. Unknown description codes remain visible to packet views.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Cut)]
pub struct Alert {
    /// Alert severity: 1 warning, 2 fatal.
    #[pz(check(>= 1, else Error::Value))]
    #[pz(check(<= 2, else Error::Value))]
    pub level: u8,
    /// Alert description code.
    pub description: u8,
}

/// The input ends inside a record or a handshake message.
const CUT: Error = Error::Shape(Flaw::Cut);

/// The five octets before a plaintext record's fragment (RFC 8446 section 5.1).
#[derive(FromBytes, IntoBytes, Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct PlaintextHeader {
    /// Record content type as carried on the wire.
    pub content_type: u8,
    /// Legacy version field from the wire.
    pub legacy_version: U16,
    /// Byte length of the fragment.
    pub length: U16,
}

/// A plaintext record (RFC 8446 section 5.1). The fragment stays in the
/// caller's octets; the version field is read but not checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaintextRecord<'a> {
    /// Record content type, 20 to 24.
    pub content_type: u8,
    /// Legacy version field from the wire, ignored on receipt.
    pub legacy_version: u16,
    /// The fragment: at most 16384 octets, and empty only for application data.
    pub fragment: &'a [u8],
}

impl<'a> fictionet_pz::Read<'a> for PlaintextRecord<'a> {
    type Error = Error;
    #[inline]
    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), Error> {
        let Some((head, rest)) = fictionet_pz::split::<5>(source) else {
            return Err(CUT);
        };
        let header = PlaintextHeader::pz_read(head);
        let content_type = header.content_type;
        let length = header.length.get();
        if content_type < 20 || content_type > 24 {
            return Err(Error::Value);
        }
        if length > 16384 || (length == 0 && content_type != 23) {
            return Err(Error::Length);
        }
        match fictionet_pz::cover::<fictionet_pz::All<'a, Error>>(
            rest,
            usize::from(length),
            CUT,
            Error::Length,
        ) {
            Ok((fragment, after)) => Ok((
                Self {
                    content_type,
                    legacy_version: header.legacy_version.get(),
                    fragment: fragment.octets,
                },
                after,
            )),
            Err(e) => Err(e),
        }
    }
}

impl PlaintextRecord<'_> {
    /// The five octets before the fragment: send them, then the fragment.
    ///
    /// # Errors
    ///
    /// [`Error::Value`] for a content type outside 20 to 24;
    /// [`Error::Length`] for a fragment over 16384 octets, or an empty one
    /// that is not application data.
    #[inline]
    pub fn header(&self) -> Result<[u8; 5], Error> {
        let content_type = self.content_type;
        let length = self.fragment.len();
        if content_type < 20 || content_type > 24 {
            return Err(Error::Value);
        }
        if length > 16384 || (length == 0 && content_type != 23) {
            return Err(Error::Length);
        }
        Ok(PlaintextHeader {
            content_type,
            legacy_version: U16::new(self.legacy_version),
            length: U16::new(length as u16),
        }
        .pz_write())
    }
    Ok(code)
}

layout! {
    /// A TLS 1.3 protected record, including its authentication tag.
    pub struct Ciphertext13 else Error {
        /// Outer content type of a protected TLS 1.3 record.
        opaque_type: u8 where (23, else Error::Value),
        /// Legacy version field from the wire.
        legacy_version: u16 be where (0x0303, else Error::Version),
        /// Declared byte length of the following data.
        length: u16 be where (1..=16640, else Error::Length) covers {
            /// Span of the protected record, including its authentication tag.
            encrypted_record: bytes,
        },
    }
}

/// A handshake message (RFC 8446 section 4): its type and its body, which
/// stays in the caller's octets. The body is read with the layout for its
/// type and the negotiated version, independently of records.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handshake<'a> {
    /// Handshake message type.
    pub kind: u8,
    /// The body, the octets the 24-bit length counts.
    pub body: &'a [u8],
}

impl<'a> fictionet_pz::Read<'a> for Handshake<'a> {
    type Error = Error;
    #[inline]
    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), Error> {
        let Some((head, rest)) = fictionet_pz::split::<1>(source) else {
            return Err(CUT);
        };
        let kind = head[0];
        match fictionet_pz::take_prefixed::<3, U24>(rest) {
            Some((body, after)) => Ok((Self { kind, body }, after)),
            None => Err(CUT),
        }
    }
}

impl Handshake<'_> {
    /// The four octets before the body: send them, then the body.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] for a body of 2^24 octets or more.
    #[inline]
    pub const fn header(&self) -> Result<[u8; 4], Error> {
        let length = self.body.len();
        if length > 0xff_ffff {
            return Err(Error::Length);
        }
        let n = U24::new(length as u32);
        Ok([self.kind, n.0[0], n.0[1], n.0[2]])
    }
}

/// The OCSP response a TLS 1.3 certificate entry staples (RFC 6066
/// section 8): `opaque OCSPResponse<1..2^24-1>`, left in the caller's octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StapledOcsp<'a> {
    /// The DER OCSP response, at least one octet.
    pub response: &'a [u8],
}

impl<'a> fictionet_pz::Read<'a> for StapledOcsp<'a> {
    type Error = Error;
    #[inline]
    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), Error> {
        match fictionet_pz::take_prefixed::<3, U24>(source) {
            Some((response, after)) => {
                if response.is_empty() {
                    Err(Error::Length)
                } else {
                    Ok((Self { response }, after))
                }
            }
            None => Err(CUT),
        }
    }
}

/// The status of a TLS 1.3 certificate entry (RFC 8446 section 4.4.2.1):
/// a `CertificateStatus` whose one status type is OCSP. Another type is
/// [`Error::Value`].
#[derive(Choice, Clone, Copy, Debug, PartialEq, Eq)]
#[pz(tag = u8, error = Error, short = CUT, unknown = Error::Value)]
pub enum EntryStatus<'a> {
    /// `ocsp(1)`: one OCSP response.
    #[pz(tag = 1)]
    Ocsp(StapledOcsp<'a>),
}

layout! {
    /// A handshake header for a caller that streams its body separately.
    pub struct HandshakeHeader {
        /// Handshake message type.
        kind: u8,
        /// Length of the handshake message body in bytes.
        length: Uint24,
    }
}

layout! {
    /// An alert. Unknown description codes remain visible to packet views.
    pub struct Alert else Error {
        /// Alert severity.
        level: u8 where (1 | 2, else Error::Value),
        /// Alert description code.
        description: u8,
    }
    writer.byte(code)
}

/// The TLS 1.2 change and TLS 1.3 compatibility message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChangeCipherSpec {
    /// Compatibility marker, whose value must be one.
    pub value: u8,
}

impl Wire for ChangeCipherSpec {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let value = read_code(reader, 1, 1)?;
        Ok(Self { value })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_code(writer, self.value, 1, 1)
    }
    fn size(&self) -> usize {
        1
    }
}

/// TLS 1.3 `KeyUpdate`, including the peer update request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyUpdate {
    /// Whether the sender asks the peer to update its keys too.
    pub request_update: u8,
}

impl Wire for KeyUpdate {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let request_update = read_code(reader, 0, 1)?;
        Ok(Self { request_update })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_code(writer, self.request_update, 0, 1)
    }
    fn size(&self) -> usize {
        1
    }
}

/// `max_fragment_length` data from RFC 6066 section 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaxFragmentLength {
    /// Code selecting the negotiated fragment length limit.
    pub code: u8,
}

impl Wire for MaxFragmentLength {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let code = read_code(reader, 1, 4)?;
        Ok(Self { code })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_code(writer, self.code, 1, 4)
    }
    fn size(&self) -> usize {
        1
    }
}

/// heartbeat mode, RFC 6520 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeartbeatMode {
    /// Code indicating whether the peer may send heartbeat requests.
    pub mode: u8,
}

impl Wire for HeartbeatMode {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let mode = read_code(reader, 1, 2)?;
        Ok(Self { mode })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_code(writer, self.mode, 1, 2)
    }
    fn size(&self) -> usize {
        1
    }
}

/// The server's selected certificate type, RFC 7250 section 4.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelectedCertificateType {
    /// Selected certificate encoding type.
    pub certificate_type: u8,
}

impl Wire for SelectedCertificateType {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let certificate_type = reader.byte()?;
        Ok(Self { certificate_type })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.byte(self.certificate_type)
    }
    fn size(&self) -> usize {
        1
    }
}

/// A zero byte in padding, RFC 7685 section 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaddingByte {
    /// Padding byte, which must be zero.
    pub zero: u8,
}

impl Wire for PaddingByte {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let zero = read_code(reader, 0, 0)?;
        Ok(Self { zero })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_code(writer, self.zero, 0, 0)
    }
    fn size(&self) -> usize {
        1
    }
}

/// Server and retry `supported_versions` data in TLS 1.3: version 0x0304
/// exactly, written as the two checks the derive proves.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Cut)]
pub struct SelectedVersion {
    /// Protocol version selected or advertised by this message.
    #[pz(check(>= 0x0304, else Error::Version))]
    #[pz(check(<= 0x0304, else Error::Version))]
    pub version: U16,
}

/// `HelloRetryRequest` `key_share` data has no `key_exchange` vector.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct RetryKeyShare {
    /// Group requested by the server for the next client hello.
    pub selected_group: U16,
}

/// Server `pre_shared_key` data identifies one of the offered identities.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct SelectedPsk {
    /// Index of the selected identity in the client's offer.
    pub identity: U16,
}

/// `NewSessionTicket` `early_data` data, RFC 8446 section 4.2.10.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct EarlyDataLimit {
    /// Maximum early application data in bytes.
    pub max_early_data_size: U32,
}

/// `record_size_limit` data, RFC 8449 section 4. Values above 16385
/// are reserved for future versions and are retained by the codec.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Cut)]
pub struct RecordSizeLimit {
    /// Maximum protected record plaintext size in bytes.
    #[pz(check(>= 64, else Error::Value))]
    pub limit: U16,
}

/// `HelloRetryRequest` ECH acceptance confirmation, RFC 9849 section 5.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct EchConfirmation {
    /// Confirmation bytes returned by the server.
    pub confirmation: [u8; 8],
}

impl Wire for Alert {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let value = reader.read::<Self>()?;
        value.validate()?;
        Ok(value)
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.validate()?;
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

impl Wire for SelectedVersion {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let value = reader.read::<Self>()?;
        value.validate()?;
        Ok(value)
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.validate()?;
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

impl Wire for RetryKeyShare {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

impl Wire for SelectedPsk {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

impl Wire for EarlyDataLimit {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

impl Wire for RecordSizeLimit {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let value = reader.read::<Self>()?;
        value.validate()?;
        Ok(value)
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.validate()?;
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

impl Wire for EchConfirmation {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

/// An empty body or extension data.
///
/// `HelloRequest`, `ServerHelloDone`,
/// `EndOfEarlyData`, a `ClientKeyExchange` whose key the client certificate
/// supplies, server acknowledgements, truncated HMAC, encrypt then MAC,
/// extended master secret, early data in hellos, client certificate URLs,
/// and post handshake authentication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmptyExtension;

/// The empty TLS 1.2 `HelloRequest` body.
pub type HelloRequest = EmptyExtension;
/// The empty TLS 1.2 `ServerHelloDone` body.
pub type ServerHelloDone = EmptyExtension;
/// The empty TLS 1.3 `EndOfEarlyData` body.
pub type EndOfEarlyData = EmptyExtension;
/// A fixed DH or ECDH client certificate supplies the public key, leaving
/// an empty `ClientKeyExchange` body.
pub type ClientImplicitKeyExchange = EmptyExtension;

impl Wire for EmptyExtension {
    fn read_from(_: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(Self)
    }
    fn write_to(&self, _: &[u8], _: &mut Writer<'_>) -> Result<(), Error> {
        Ok(())
    }
    fn size(&self) -> usize {
        0
    }
}

/// One extension, including unknown and GREASE types. Read its data
/// with the body structure selected by its kind and enclosing message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extension {
    /// Extension type number.
    pub kind: u16,
    /// Span of the extension body.
    pub data: Span,
}

impl Wire for Extension {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let kind = reader.u16()?;
        let data = reader.vector(2)?;
        Ok(Self { kind, data })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.kind), 2)?;
        writer.vector(bytes, self.data, 2)
    }
    fn size(&self) -> usize {
        2 + vector_size(self.data, 2)
    }
}

/// An ordered extension vector. Both TLS versions prohibit duplicate
/// types. All 65536 possible types, including GREASE, are tracked with
/// one bit each; the reader keeps no extension data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extensions {
    /// The extensions in wire order.
    pub entries: List<Extension>,
}

/// Marks `kind` as seen.
fn mark_extension(seen: &mut [u64; 1024], kind: u16) -> Result<(), Error> {
    let index = usize::from(kind / 64);
    let bit = 1u64 << (kind % 64);
    let word = seen[index];
    if word & bit != 0 {
        return Err(Error::DuplicateExtension);
    }
    seen[index] = word | bit;
    Ok(())
}

impl Extensions {
    /// No extensions, at position zero.
    pub const EMPTY: Self = Self {
        entries: List::EMPTY,
    };

    /// Reads one extension and marks its type as seen.
    fn entry(part: &mut Reader<'_>, seen: &mut [u64; 1024]) -> Result<(), Error> {
        let entry = Extension::read_from(part)?;
        mark_extension(seen, entry.kind)
    }

    /// Reads the extensions in `part` to its end, and gives their count.
    fn entries(part: &mut Reader<'_>) -> Result<usize, Error> {
        let mut seen = [0u64; 1024];
        let mut count = 0usize;
        let mut failed = None;
        while part.left() != 0 {
            match Self::entry(part, &mut seen) {
                Ok(()) => count += 1,
                Err(error) => {
                    failed = Some(error);
                    part.rest();
                }
            }
        }
        match failed {
            Some(error) => Err(error),
            None => Ok(count),
        }
    }
}

impl Wire for Extensions {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let length = reader.number(2)? as usize;
        let mut part = reader.part(length)?;
        let start = part.at();
        let count = Self::entries(&mut part)?;
        Ok(Self {
            entries: List::new(
                Span {
                    start,
                    end: part.at(),
                },
                count,
            ),
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.entries.span.len() > 0xffff {
            return Err(Error::Length);
        }
        let count = Self::entries(&mut Reader::over(bytes, self.entries.span)?)?;
        if count != self.entries.count {
            return Err(Error::Shape(Flaw::Size));
        }
        writer.vector(bytes, self.entries.span, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.entries.span, 2)
    }
}

/// A TLS 1.2 `ClientHello`, including the legal absence of extensions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientHello12 {
    /// Protocol version selected or advertised by this message.
    pub version: u16,
    /// Random bytes sent by the peer.
    pub random: [u8; 32],
    /// Span of the session identifier.
    pub session_id: Span,
    /// Cipher suites listed in preference order.
    pub cipher_suites: List<u16>,
    /// Compression methods offered by the client.
    pub compression_methods: List<u8>,
    /// Optional extension vector, represented as zero or one entry.
    pub extensions: List<Extensions>,
}

impl Wire for ClientHello12 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let version = reader.u16()?;
        if version != 0x0303 {
            return Err(Error::Version);
        }
        let random = reader.array::<32>()?;
        let session_id = read_bounded(reader, 1, 32)?;
        let cipher_suites = read_pairs(reader, 2, 2, 65534)?;
        let compression_methods = read_list(reader, 1, 1, 255)?;
        let extensions = reader.list_rest::<Extensions>()?;
        if extensions.count > 1 {
            return Err(Error::Count);
        }
        Ok(Self {
            version,
            random,
            session_id,
            cipher_suites,
            compression_methods,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.version != 0x0303 {
            return Err(Error::Version);
        }
        within(self.session_id.len(), 0, 32)?;
        if self.extensions.count > 1 {
            return Err(Error::Count);
        }
        writer.number(u64::from(self.version), 2)?;
        writer.bytes(&self.random)?;
        writer.vector(bytes, self.session_id, 1)?;
        write_pairs(writer, bytes, &self.cipher_suites, 2, 2, 65534)?;
        write_list(writer, bytes, &self.compression_methods, 1, 1, 255)?;
        writer.list_rest(bytes, &self.extensions)
    }
    fn size(&self) -> usize {
        (34 + vector_size(self.session_id, 1))
            .saturating_add(vector_size(self.cipher_suites.span, 2))
            .saturating_add(vector_size(self.compression_methods.span, 1))
            .saturating_add(self.extensions.span.len())
    }
}

/// A TLS 1.3 `ClientHello`. The legacy compression vector is exactly
/// one null method, and the extensions vector is mandatory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientHello13 {
    /// Legacy version field from the wire.
    pub legacy_version: u16,
    /// Random bytes sent by the peer.
    pub random: [u8; 32],
    /// Session identifier carried for compatibility with earlier peers.
    pub legacy_session_id: Span,
    /// Cipher suites listed in preference order.
    pub cipher_suites: List<u16>,
    /// Length of the legacy compression methods vector.
    pub compression_length: u8,
    /// Compression method from the wire.
    pub compression_method: u8,
    /// Extensions in the order sent by the peer.
    pub extensions: Extensions,
}

impl Wire for ClientHello13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let legacy_version = reader.u16()?;
        if legacy_version != 0x0303 {
            return Err(Error::Version);
        }
        let random = reader.array::<32>()?;
        let legacy_session_id = read_bounded(reader, 1, 32)?;
        let cipher_suites = read_pairs(reader, 2, 2, 65534)?;
        let compression_length = reader.byte()?;
        if compression_length != 1 {
            return Err(Error::Compression);
        }
        let compression_method = reader.byte()?;
        if compression_method != 0 {
            return Err(Error::Compression);
        }
        let extensions = Extensions::read_from(reader)?;
        if extensions.entries.span.len() < 8 {
            return Err(Error::Length);
        }
        Ok(Self {
            legacy_version,
            random,
            legacy_session_id,
            cipher_suites,
            compression_length,
            compression_method,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.legacy_version != 0x0303 {
            return Err(Error::Version);
        }
        within(self.legacy_session_id.len(), 0, 32)?;
        if self.compression_length != 1 || self.compression_method != 0 {
            return Err(Error::Compression);
        }
        if self.extensions.entries.span.len() < 8 {
            return Err(Error::Length);
        }
        writer.number(u64::from(self.legacy_version), 2)?;
        writer.bytes(&self.random)?;
        writer.vector(bytes, self.legacy_session_id, 1)?;
        write_pairs(writer, bytes, &self.cipher_suites, 2, 2, 65534)?;
        writer.byte(self.compression_length)?;
        writer.byte(self.compression_method)?;
        self.extensions.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        (36 + vector_size(self.legacy_session_id, 1))
            .saturating_add(vector_size(self.cipher_suites.span, 2))
            .saturating_add(self.extensions.size())
    }
}

/// A TLS 1.2 `ServerHello` with an optional extension vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerHello12 {
    /// Protocol version selected or advertised by this message.
    pub version: u16,
    /// Random bytes sent by the peer.
    pub random: [u8; 32],
    /// Span of the session identifier.
    pub session_id: Span,
    /// Cipher suite selected by the server.
    pub cipher_suite: u16,
    /// Compression method from the wire.
    pub compression_method: u8,
    /// Optional extension vector, represented as zero or one entry.
    pub extensions: List<Extensions>,
}

impl Wire for ServerHello12 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let version = reader.u16()?;
        if version != 0x0303 {
            return Err(Error::Version);
        }
        let random = reader.array::<32>()?;
        let session_id = read_bounded(reader, 1, 32)?;
        let cipher_suite = reader.u16()?;
        let compression_method = reader.byte()?;
        let extensions = reader.list_rest::<Extensions>()?;
        if extensions.count > 1 {
            return Err(Error::Count);
        }
        Ok(Self {
            version,
            random,
            session_id,
            cipher_suite,
            compression_method,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.version != 0x0303 {
            return Err(Error::Version);
        }
        within(self.session_id.len(), 0, 32)?;
        if self.extensions.count > 1 {
            return Err(Error::Count);
        }
        writer.number(u64::from(self.version), 2)?;
        writer.bytes(&self.random)?;
        writer.vector(bytes, self.session_id, 1)?;
        writer.number(u64::from(self.cipher_suite), 2)?;
        writer.byte(self.compression_method)?;
        writer.list_rest(bytes, &self.extensions)
    }
    fn size(&self) -> usize {
        (37 + vector_size(self.session_id, 1)).saturating_add(self.extensions.span.len())
    }
}

/// A TLS 1.3 `ServerHello` or `HelloRetryRequest`. The latter uses the
/// distinguished random specified in RFC 8446 section 4.1.3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerHello13 {
    /// Legacy version field from the wire.
    pub legacy_version: u16,
    /// Random bytes sent by the peer.
    pub random: [u8; 32],
    /// Echo of the client's legacy session identifier.
    pub legacy_session_id_echo: Span,
    /// Cipher suite selected by the server.
    pub cipher_suite: u16,
    /// Legacy compression method, which must be null.
    pub legacy_compression_method: u8,
    /// Extensions in the order sent by the peer.
    pub extensions: Extensions,
}

impl ServerHello13 {
    /// Whether this is the `HelloRetryRequest` encoding of `ServerHello`.
    #[must_use]
    pub fn is_retry(&self) -> bool {
        self.random
            == [
                0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65,
                0xb8, 0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2,
                0xc8, 0xa8, 0x33, 0x9c,
            ]
    }
}

impl Wire for ServerHello13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let legacy_version = reader.u16()?;
        if legacy_version != 0x0303 {
            return Err(Error::Version);
        }
        let random = reader.array::<32>()?;
        let legacy_session_id_echo = read_bounded(reader, 1, 32)?;
        let cipher_suite = reader.u16()?;
        let legacy_compression_method = reader.byte()?;
        if legacy_compression_method != 0 {
            return Err(Error::Compression);
        }
        let extensions = Extensions::read_from(reader)?;
        if extensions.entries.span.len() < 6 {
            return Err(Error::Length);
        }
        Ok(Self {
            legacy_version,
            random,
            legacy_session_id_echo,
            cipher_suite,
            legacy_compression_method,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.legacy_version != 0x0303 {
            return Err(Error::Version);
        }
        within(self.legacy_session_id_echo.len(), 0, 32)?;
        if self.legacy_compression_method != 0 {
            return Err(Error::Compression);
        }
        if self.extensions.entries.span.len() < 6 {
            return Err(Error::Length);
        }
        writer.number(u64::from(self.legacy_version), 2)?;
        writer.bytes(&self.random)?;
        writer.vector(bytes, self.legacy_session_id_echo, 1)?;
        writer.number(u64::from(self.cipher_suite), 2)?;
        writer.byte(self.legacy_compression_method)?;
        self.extensions.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        (37 + vector_size(self.legacy_session_id_echo, 1)).saturating_add(self.extensions.size())
    }
}

/// TLS 1.3 `EncryptedExtensions`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncryptedExtensions {
    /// Extensions in the order sent by the peer.
    pub extensions: Extensions,
}

impl Wire for EncryptedExtensions {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let extensions = Extensions::read_from(reader)?;
        Ok(Self { extensions })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.extensions.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        self.extensions.size()
    }
}

/// One TLS 1.2 certificate.
///
/// This is also the raw public key
/// Certificate body from RFC 7250 section 3, which has one prefix
/// rather than a chain prefix followed by entry prefixes. DER
/// validation is performed separately.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateEntry12 {
    /// Span of the encoded certificate.
    pub certificate: Span,
}

impl Wire for CertificateEntry12 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let certificate = read_nonempty(reader, 3)?;
        Ok(Self { certificate })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.certificate, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.certificate, 3)
    }
}

/// One TLS 1.3 certificate or raw public key, followed by its extensions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateEntry13 {
    /// Span of the encoded certificate.
    pub certificate: Span,
    /// Extensions associated with this certificate.
    pub extensions: Extensions,
}

impl Wire for CertificateEntry13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let certificate = read_nonempty(reader, 3)?;
        let extensions = Extensions::read_from(reader)?;
        Ok(Self {
            certificate,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.certificate, 3)?;
        self.extensions.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        vector_size(self.certificate, 3).saturating_add(self.extensions.size())
    }
}

/// A TLS 1.2 certificate chain. An empty client chain is legal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Certificate12 {
    /// Certificate list in wire order.
    pub certificates: List<CertificateEntry12>,
}

impl Wire for Certificate12 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let certificates = reader.list(3)?;
        Ok(Self { certificates })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.list(bytes, &self.certificates, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.certificates.span, 3)
    }
}

/// A TLS 1.3 certificate chain and its request context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Certificate13 {
    /// Opaque context that identifies a certificate request.
    pub request_context: Span,
    /// Certificate list in wire order.
    pub certificates: List<CertificateEntry13>,
}

impl Wire for Certificate13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let request_context = reader.vector(1)?;
        let certificates = reader.list(3)?;
        Ok(Self {
            request_context,
            certificates,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.request_context, 1)?;
        writer.list(bytes, &self.certificates, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.request_context, 1).saturating_add(vector_size(self.certificates.span, 3))
    }
}

/// A nonempty encoded distinguished name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DistinguishedName {
    /// Span of the DER-encoded distinguished name.
    pub name: Span,
}

impl Wire for DistinguishedName {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let name = read_nonempty(reader, 2)?;
        Ok(Self { name })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.name, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.name, 2)
    }
}

/// A TLS 1.2 `CertificateRequest`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateRequest12 {
    /// Certificate types accepted by the server.
    pub certificate_types: List<u8>,
    /// Signature algorithms accepted by the server.
    pub signature_algorithms: List<u16>,
    /// Accepted certificate authorities in wire order.
    pub authorities: List<DistinguishedName>,
}

impl Wire for CertificateRequest12 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let certificate_types = read_list(reader, 1, 1, 255)?;
        let signature_algorithms = read_pairs(reader, 2, 2, 65534)?;
        let authorities = reader.list(2)?;
        Ok(Self {
            certificate_types,
            signature_algorithms,
            authorities,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.certificate_types, 1, 1, 255)?;
        write_pairs(writer, bytes, &self.signature_algorithms, 2, 2, 65534)?;
        writer.list(bytes, &self.authorities, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.certificate_types.span, 1)
            .saturating_add(vector_size(self.signature_algorithms.span, 2))
            .saturating_add(vector_size(self.authorities.span, 2))
    }
}

/// A TLS 1.3 `CertificateRequest`. Its signature algorithms extension
/// is required by negotiation and is not interpreted as TLS 1.2 data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateRequest13 {
    /// Opaque context that identifies a certificate request.
    pub request_context: Span,
    /// Extensions in the order sent by the peer.
    pub extensions: Extensions,
}

impl Wire for CertificateRequest13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let request_context = reader.vector(1)?;
        let extensions = Extensions::read_from(reader)?;
        if extensions.entries.span.len() < 2 {
            return Err(Error::Length);
        }
        Ok(Self {
            request_context,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.extensions.entries.span.len() < 2 {
            return Err(Error::Length);
        }
        writer.vector(bytes, self.request_context, 1)?;
        self.extensions.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        vector_size(self.request_context, 1).saturating_add(self.extensions.size())
    }
}

/// The TLS 1.2 `DigitallySigned` and TLS 1.3 `CertificateVerify` encoding.
/// TLS 1.2 interprets the two algorithm bytes as hash and signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateVerify {
    /// Numeric identifier of the algorithm in use.
    pub algorithm: u16,
    /// Span of the signature bytes.
    pub signature: Span,
}

impl Wire for CertificateVerify {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let algorithm = reader.u16()?;
        let signature = reader.vector(2)?;
        Ok(Self {
            algorithm,
            signature,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.algorithm), 2)?;
        writer.vector(bytes, self.signature, 2)
    }
    fn size(&self) -> usize {
        2 + vector_size(self.signature, 2)
    }
}

/// Finite field DH parameters in a TLS 1.2 `ServerKeyExchange`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerDhParameters {
    /// Span of the Diffie–Hellman modulus.
    pub prime: Span,
    /// Span of the Diffie–Hellman generator.
    pub generator: Span,
    /// Span of the peer's encoded public key.
    pub public_key: Span,
}

impl Wire for ServerDhParameters {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let prime = read_nonempty(reader, 2)?;
        let generator = read_nonempty(reader, 2)?;
        let public_key = read_nonempty(reader, 2)?;
        Ok(Self {
            prime,
            generator,
            public_key,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.prime, 2)?;
        write_nonempty(writer, bytes, self.generator, 2)?;
        write_nonempty(writer, bytes, self.public_key, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.prime, 2)
            .saturating_add(vector_size(self.generator, 2))
            .saturating_add(vector_size(self.public_key, 2))
    }
}

/// Authenticated finite field DH `ServerKeyExchange` in TLS 1.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerDhKeyExchange {
    /// Public key exchange parameters.
    pub parameters: ServerDhParameters,
    /// Signature algorithm and signature for the parameters.
    pub signed: CertificateVerify,
}

impl Wire for ServerDhKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let parameters = ServerDhParameters::read_from(reader)?;
        let signed = CertificateVerify::read_from(reader)?;
        Ok(Self { parameters, signed })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.parameters.write_to(bytes, writer)?;
        self.signed.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        self.parameters.size().saturating_add(self.signed.size())
    }
}

/// Anonymous finite field DH `ServerKeyExchange` in TLS 1.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerAnonymousDhKeyExchange {
    /// Public key exchange parameters.
    pub parameters: ServerDhParameters,
}

impl Wire for ServerAnonymousDhKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let parameters = ServerDhParameters::read_from(reader)?;
        Ok(Self { parameters })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.parameters.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        self.parameters.size()
    }
}

/// Named curve ECDH `ServerKeyExchange` parameters from RFC 4492.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerEcdhParameters {
    /// Elliptic curve parameter representation.
    pub curve_type: u8,
    /// Selected named group.
    pub named_group: u16,
    /// Span of the peer's encoded public key.
    pub public_key: Span,
}

impl Wire for ServerEcdhParameters {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let curve_type = reader.byte()?;
        if curve_type != 3 {
            return Err(Error::Value);
        }
        let named_group = reader.u16()?;
        let public_key = read_nonempty(reader, 1)?;
        Ok(Self {
            curve_type,
            named_group,
            public_key,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.curve_type != 3 {
            return Err(Error::Value);
        }
        writer.byte(self.curve_type)?;
        writer.number(u64::from(self.named_group), 2)?;
        write_nonempty(writer, bytes, self.public_key, 1)
    }
    fn size(&self) -> usize {
        3 + vector_size(self.public_key, 1)
    }
}

/// Authenticated named curve ECDH `ServerKeyExchange` in TLS 1.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerEcdhKeyExchange {
    /// Public key exchange parameters.
    pub parameters: ServerEcdhParameters,
    /// Signature algorithm and signature for the parameters.
    pub signed: CertificateVerify,
}

impl Wire for ServerEcdhKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let parameters = ServerEcdhParameters::read_from(reader)?;
        let signed = CertificateVerify::read_from(reader)?;
        Ok(Self { parameters, signed })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.parameters.write_to(bytes, writer)?;
        self.signed.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        self.parameters.size().saturating_add(self.signed.size())
    }
}

/// Anonymous named curve ECDH `ServerKeyExchange` in TLS 1.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerAnonymousEcdhKeyExchange {
    /// Public key exchange parameters.
    pub parameters: ServerEcdhParameters,
}

impl Wire for ServerAnonymousEcdhKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let parameters = ServerEcdhParameters::read_from(reader)?;
        Ok(Self { parameters })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.parameters.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        self.parameters.size()
    }
}

/// RSA `ClientKeyExchange`, whose encrypted premaster secret is opaque.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientRsaKeyExchange {
    /// Span of the encrypted premaster secret.
    pub encrypted_premaster_secret: Span,
}

impl Wire for ClientRsaKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let encrypted_premaster_secret = reader.vector(2)?;
        Ok(Self {
            encrypted_premaster_secret,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.encrypted_premaster_secret, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.encrypted_premaster_secret, 2)
    }
}

/// Explicit finite field DH `ClientKeyExchange`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientDhKeyExchange {
    /// Span of the peer's encoded public key.
    pub public_key: Span,
}

impl Wire for ClientDhKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let public_key = read_nonempty(reader, 2)?;
        Ok(Self { public_key })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.public_key, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.public_key, 2)
    }
}

/// Explicit ECDH `ClientKeyExchange` from RFC 4492.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientEcdhKeyExchange {
    /// Span of the peer's encoded public key.
    pub public_key: Span,
}

impl Wire for ClientEcdhKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let public_key = read_nonempty(reader, 1)?;
        Ok(Self { public_key })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.public_key, 1)
    }
    fn size(&self) -> usize {
        vector_size(self.public_key, 1)
    }
}

/// Finished. The engine checks `verify_data` against the negotiated
/// PRF length in TLS 1.2 or transcript hash length in TLS 1.3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Finished {
    /// Span of the verification data computed over the handshake transcript.
    pub verify_data: Span,
}

impl Wire for Finished {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(Self {
            verify_data: reader.rest(),
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.span(bytes, self.verify_data)
    }
    fn size(&self) -> usize {
        self.verify_data.len()
    }
}

/// The synthetic transcript `MessageHash` from RFC 8446 section 4.4.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MessageHash {
    /// Span of the stored transcript hash.
    pub hash: Span,
}

impl Wire for MessageHash {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(Self {
            hash: reader.rest(),
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.span(bytes, self.hash)
    }
    fn size(&self) -> usize {
        self.hash.len()
    }
}

/// TLS 1.2 `NewSessionTicket` from RFC 5077 section 3.3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewSessionTicket12 {
    /// Suggested ticket lifetime in seconds.
    pub lifetime_hint: u32,
    /// Span of the opaque session ticket.
    pub ticket: Span,
}

impl Wire for NewSessionTicket12 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let lifetime_hint = reader.u32()?;
        let ticket = reader.vector(2)?;
        Ok(Self {
            lifetime_hint,
            ticket,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.lifetime_hint), 4)?;
        writer.vector(bytes, self.ticket, 2)
    }
    fn size(&self) -> usize {
        4 + vector_size(self.ticket, 2)
    }
}

/// TLS 1.3 `NewSessionTicket`. Its lifetime cannot exceed seven days.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewSessionTicket13 {
    /// Ticket lifetime in seconds.
    pub lifetime: u32,
    /// Random value added to the reported ticket age.
    pub age_add: u32,
    /// Ticket-specific nonce used to derive its resumption secret.
    pub nonce: Span,
    /// Span of the opaque session ticket.
    pub ticket: Span,
    /// Extensions in the order sent by the peer.
    pub extensions: Extensions,
}

impl Wire for NewSessionTicket13 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let lifetime = reader.u32()?;
        if lifetime > 604_800 {
            return Err(Error::Value);
        }
        let age_add = reader.u32()?;
        let nonce = reader.vector(1)?;
        let ticket = read_nonempty(reader, 2)?;
        let extensions = Extensions::read_from(reader)?;
        if extensions.entries.span.len() > 65534 {
            return Err(Error::Length);
        }
        Ok(Self {
            lifetime,
            age_add,
            nonce,
            ticket,
            extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.lifetime > 604_800 {
            return Err(Error::Value);
        }
        if self.extensions.entries.span.len() > 65534 {
            return Err(Error::Length);
        }
        writer.number(u64::from(self.lifetime), 4)?;
        writer.number(u64::from(self.age_add), 4)?;
        writer.vector(bytes, self.nonce, 1)?;
        write_nonempty(writer, bytes, self.ticket, 2)?;
        self.extensions.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        (8 + vector_size(self.nonce, 1))
            .saturating_add(vector_size(self.ticket, 2))
            .saturating_add(self.extensions.size())
    }
}

/// The `host_name` entry of `server_name`, from RFC 6066 section 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServerName {
    /// A server name expressed as a host name, tag 0.
    HostName(HostName),
}

impl Wire for ServerName {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        match reader.byte()? {
            0 => Ok(Self::HostName(HostName::read_from(reader)?)),
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        let Self::HostName(name) = self;
        writer.byte(0)?;
        name.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        let Self::HostName(name) = self;
        1 + name.size()
    }
}

/// A nonempty server name. DNS name policy is applied by the engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostName {
    /// Span of the server's host name.
    pub name: Span,
}

impl Wire for HostName {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let name = read_nonempty(reader, 2)?;
        Ok(Self { name })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.name, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.name, 2)
    }
}

/// Client `server_name` extension data. RFC 6066 defines one name type
/// and prohibits repeating a name type, so this list has one entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerNames {
    /// Server names listed by the peer.
    pub names: List<ServerName>,
}

impl Wire for ServerNames {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let names = read_list::<ServerName>(reader, 2, 1, 65535)?;
        if names.count != 1 {
            return Err(Error::Count);
        }
        Ok(Self { names })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.names.count != 1 {
            return Err(Error::Count);
        }
        write_list(writer, bytes, &self.names, 2, 1, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.names.span, 2)
    }
}

/// A `trusted_ca_keys` authority identifier, RFC 6066 section 6.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrustedAuthority {
    /// Use a trust anchor already agreed with the peer, tag 0.
    PreAgreed(EmptyExtension),
    /// Identify the authority by a SHA-1 hash of its public key, tag 1.
    KeyHash([u8; 20]),
    /// Identify the authority by its distinguished name, tag 2.
    Name(DistinguishedName),
    /// Identify the authority by a SHA-1 hash of its certificate, tag 3.
    CertificateHash([u8; 20]),
}

impl Wire for TrustedAuthority {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        match reader.byte()? {
            0 => Ok(Self::PreAgreed(EmptyExtension)),
            1 => Ok(Self::KeyHash(reader.array::<20>()?)),
            2 => Ok(Self::Name(DistinguishedName::read_from(reader)?)),
            3 => Ok(Self::CertificateHash(reader.array::<20>()?)),
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        match self {
            Self::PreAgreed(_) => writer.byte(0),
            Self::KeyHash(hash) => {
                writer.byte(1)?;
                writer.bytes(hash)
            }
            Self::Name(name) => {
                writer.byte(2)?;
                name.write_to(bytes, writer)
            }
            Self::CertificateHash(hash) => {
                writer.byte(3)?;
                writer.bytes(hash)
            }
        }
    }
    fn size(&self) -> usize {
        match self {
            Self::PreAgreed(_) => 1,
            Self::KeyHash(_) | Self::CertificateHash(_) => 21,
            Self::Name(name) => 1 + name.size(),
        }
    }
}

/// `trusted_ca_keys` data, in preference order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrustedAuthorities {
    /// Accepted certificate authorities in wire order.
    pub authorities: List<TrustedAuthority>,
}

impl Wire for TrustedAuthorities {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let authorities = reader.list(2)?;
        Ok(Self { authorities })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.list(bytes, &self.authorities, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.authorities.span, 2)
    }
}

/// A DER OCSP responder identifier, RFC 6066 section 8.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResponderId {
    /// Span of the encoded responder identifier.
    pub id: Span,
}

impl Wire for ResponderId {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let id = read_nonempty(reader, 2)?;
        Ok(Self { id })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.id, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.id, 2)
    }
}

/// The OCSP request inside `status_request`. Its `request_extensions`
/// bytes are a DER encoding, rather than a TLS extension vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OcspRequest {
    /// Responder identifiers acceptable to the client.
    pub responders: List<ResponderId>,
    /// Span of the encoded OCSP request extensions.
    pub request_extensions: Span,
}

impl Wire for OcspRequest {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let responders = reader.list(2)?;
        let request_extensions = reader.vector(2)?;
        Ok(Self {
            responders,
            request_extensions,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.list(bytes, &self.responders, 2)?;
        writer.vector(bytes, self.request_extensions, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.responders.span, 2).saturating_add(vector_size(self.request_extensions, 2))
    }
}

/// Client `status_request` data. Unknown status types stay opaque.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatusRequest {
    /// Requests OCSP status information, tag 1.
    Ocsp(OcspRequest),
    /// Any other tag, then the rest of the data.
    Other(u8, Span),
}

impl Wire for StatusRequest {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        match reader.byte()? {
            1 => Ok(Self::Ocsp(OcspRequest::read_from(reader)?)),
            tag => Ok(Self::Other(tag, reader.rest())),
        }
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        match self {
            Self::Ocsp(request) => {
                writer.byte(1)?;
                request.write_to(bytes, writer)
            }
            Self::Other(tag, data) => {
                if *tag == 1 {
                    return Err(Error::Shape(Flaw::Tag));
                }
                writer.byte(*tag)?;
                writer.span(bytes, *data)
            }
        }
    }
    fn size(&self) -> usize {
        match self {
            Self::Ocsp(request) => 1 + request.size(),
            Self::Other(_, data) => 1 + data.len(),
        }
    }
}

/// A stapled OCSP response from RFC 6066 section 8.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OcspResponse {
    /// Span of the encoded OCSP response.
    pub response: Span,
}

impl Wire for OcspResponse {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let response = read_nonempty(reader, 3)?;
        Ok(Self { response })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.response, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.response, 3)
    }
}

/// The TLS 1.2 `CertificateStatus` body and TLS 1.3 certificate entry
/// `status_request` data. Only OCSP is defined by RFC 6066.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertificateStatus {
    /// One encoded OCSP response, tag 1.
    Ocsp(OcspResponse),
    /// OCSP responses for multiple certificates, tag 2.
    OcspMulti(MultipleOcspResponses),
    /// Any other tag, then the rest of the data.
    Other(u8, Span),
}

impl Wire for CertificateStatus {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        match reader.byte()? {
            1 => Ok(Self::Ocsp(OcspResponse::read_from(reader)?)),
            2 => Ok(Self::OcspMulti(MultipleOcspResponses::read_from(reader)?)),
            tag => Ok(Self::Other(tag, reader.rest())),
        }
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        match self {
            Self::Ocsp(response) => {
                writer.byte(1)?;
                response.write_to(bytes, writer)
            }
            Self::OcspMulti(responses) => {
                writer.byte(2)?;
                responses.write_to(bytes, writer)
            }
            Self::Other(tag, data) => {
                if *tag == 1 || *tag == 2 {
                    return Err(Error::Shape(Flaw::Tag));
                }
                writer.byte(*tag)?;
                writer.span(bytes, *data)
            }
        }
    }
    fn size(&self) -> usize {
        match self {
            Self::Ocsp(response) => 1 + response.size(),
            Self::OcspMulti(responses) => 1 + responses.size(),
            Self::Other(_, data) => 1 + data.len(),
        }
    }
}

/// `supported_groups`, `signature_algorithms`, `signature_algorithms_cert`,
/// and `delegated_credentials` each carry an ordered vector of two
/// byte identifiers. Unknown and GREASE identifiers are retained.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Algorithms {
    /// Algorithm identifiers in wire order.
    pub algorithms: List<u16>,
}

impl Wire for Algorithms {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let algorithms = read_pairs(reader, 2, 2, 65534)?;
        Ok(Self { algorithms })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_pairs(writer, bytes, &self.algorithms, 2, 2, 65534)
    }
    fn size(&self) -> usize {
        vector_size(self.algorithms.span, 2)
    }
}

/// `ec_point_formats`, RFC 4492 section 5.1.2. Unknown formats are
/// retained so the engine can ignore them as the specification says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PointFormats {
    /// Point formats accepted by the peer.
    pub formats: List<u8>,
}

impl Wire for PointFormats {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let formats = read_list(reader, 1, 1, 255)?;
        Ok(Self { formats })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.formats, 1, 1, 255)
    }
    fn size(&self) -> usize {
        vector_size(self.formats.span, 1)
    }
}

/// An opaque nonempty ALPN protocol name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProtocolName {
    /// Span of the advertised application protocol name.
    pub name: Span,
}

impl Wire for ProtocolName {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let name = read_nonempty(reader, 1)?;
        Ok(Self { name })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.name, 1)
    }
    fn size(&self) -> usize {
        vector_size(self.name, 1)
    }
}

/// Client ALPN data, RFC 7301 section 3. The protocol names stay in
/// descending order of preference. ALPS client offers use this shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProtocolNames {
    /// Application protocol names in wire order.
    pub protocols: List<ProtocolName>,
}

impl Wire for ProtocolNames {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let protocols = read_list(reader, 2, 2, 65535)?;
        Ok(Self { protocols })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.protocols, 2, 2, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.protocols.span, 2)
    }
}

/// Server ALPN data contains exactly one selected protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelectedProtocol {
    /// Application protocol names in wire order.
    pub protocols: List<ProtocolName>,
}

impl Wire for SelectedProtocol {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let protocols = read_list::<ProtocolName>(reader, 2, 2, 65535)?;
        if protocols.count != 1 {
            return Err(Error::Count);
        }
        Ok(Self { protocols })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.protocols.count != 1 {
            return Err(Error::Count);
        }
        write_list(writer, bytes, &self.protocols, 2, 2, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.protocols.span, 2)
    }
}

/// `use_srtp` data from RFC 5764 section 4.1.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UseSrtp {
    /// SRTP protection profiles in wire order.
    pub profiles: List<u16>,
    /// Span of the SRTP master key identifier.
    pub mki: Span,
}

impl Wire for UseSrtp {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let profiles = read_pairs(reader, 2, 2, 65534)?;
        let mki = reader.vector(1)?;
        Ok(Self { profiles, mki })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_pairs(writer, bytes, &self.profiles, 2, 2, 65534)?;
        writer.vector(bytes, self.mki, 1)
    }
    fn size(&self) -> usize {
        vector_size(self.profiles.span, 2).saturating_add(vector_size(self.mki, 1))
    }
}

/// Client offers for `client_certificate_type` and
/// `server_certificate_type`, RFC 7250 section 4.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateTypes {
    /// Type identifiers listed by the sender.
    pub types: List<u8>,
}

impl Wire for CertificateTypes {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let types = read_list(reader, 1, 1, 255)?;
        Ok(Self { types })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.types, 1, 1, 255)
    }
    fn size(&self) -> usize {
        vector_size(self.types.span, 1)
    }
}

/// padding data. Every padding byte must be zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Padding {
    /// Count and span of the zero-valued padding bytes.
    pub zeros: List<PaddingByte>,
}

impl Wire for Padding {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let zeros = reader.list_rest()?;
        Ok(Self { zeros })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.list_rest(bytes, &self.zeros)
    }
    fn size(&self) -> usize {
        self.zeros.span.len()
    }
}

/// `session_ticket` data, RFC 5077 section 3.2. Empty data requests a
/// new ticket; nonempty data is an opaque previously issued ticket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SessionTicket {
    /// Span of the opaque session ticket.
    pub ticket: Span,
}

impl Wire for SessionTicket {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(Self {
            ticket: reader.rest(),
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.span(bytes, self.ticket)
    }
    fn size(&self) -> usize {
        self.ticket.len()
    }
}

/// Client `supported_versions` data, RFC 8446 section 4.2.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupportedVersions {
    /// Supported protocol versions in order of preference.
    pub versions: List<u16>,
}

impl Wire for SupportedVersions {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let versions = read_pairs(reader, 1, 2, 254)?;
        Ok(Self { versions })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_pairs(writer, bytes, &self.versions, 1, 2, 254)
    }
    fn size(&self) -> usize {
        vector_size(self.versions.span, 1)
    }
}

/// cookie data, RFC 8446 section 4.2.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cookie {
    /// Span of the server's retry cookie.
    pub cookie: Span,
}

impl Wire for Cookie {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let cookie = read_nonempty(reader, 2)?;
        Ok(Self { cookie })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.cookie, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.cookie, 2)
    }
}

/// `psk_key_exchange_modes`. Unknown modes are ignored by negotiation,
/// rather than making the whole `ClientHello` unparsable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PskModes {
    /// Pre-shared key exchange modes offered by the client.
    pub modes: List<u8>,
}

impl Wire for PskModes {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let modes = read_list(reader, 1, 1, 255)?;
        Ok(Self { modes })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.modes, 1, 1, 255)
    }
    fn size(&self) -> usize {
        vector_size(self.modes.span, 1)
    }
}

/// One `key_share` entry, RFC 8446 section 4.2.8. A `ServerHello`'s
/// `key_share` extension contains this entry without a vector prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyShare {
    /// Named group identifying the key exchange format.
    pub group: u16,
    /// Span of the encoded key share.
    pub key_exchange: Span,
}

impl Wire for KeyShare {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let group = reader.u16()?;
        let key_exchange = read_nonempty(reader, 2)?;
        Ok(Self {
            group,
            key_exchange,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.group), 2)?;
        write_nonempty(writer, bytes, self.key_exchange, 2)
    }
    fn size(&self) -> usize {
        2 + vector_size(self.key_exchange, 2)
    }
}

/// Client `key_share` data; an empty offer explicitly requests a retry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyShares {
    /// Key shares offered by the client.
    pub shares: List<KeyShare>,
}

impl Wire for KeyShares {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let shares = reader.list(2)?;
        Ok(Self { shares })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.list(bytes, &self.shares, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.shares.span, 2)
    }
}

/// A `pre_shared_key` identity and its obfuscated ticket age.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PskIdentity {
    /// Span of the opaque pre-shared key identity.
    pub identity: Span,
    /// Ticket age in milliseconds plus the ticket's age addition value.
    pub obfuscated_ticket_age: u32,
}

impl Wire for PskIdentity {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity = read_nonempty(reader, 2)?;
        let obfuscated_ticket_age = reader.u32()?;
        Ok(Self {
            identity,
            obfuscated_ticket_age,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.identity, 2)?;
        writer.number(u64::from(self.obfuscated_ticket_age), 4)
    }
    fn size(&self) -> usize {
        vector_size(self.identity, 2).saturating_add(4)
    }
}

/// A `pre_shared_key` binder is at least 32 bytes long.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PskBinder {
    /// Span of the handshake binder bytes.
    pub binder: Span,
}

impl Wire for PskBinder {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let binder = reader.vector(1)?;
        if binder.len() < 32 {
            return Err(Error::Length);
        }
        Ok(Self { binder })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.binder.len() < 32 {
            return Err(Error::Length);
        }
        writer.vector(bytes, self.binder, 1)
    }
    fn size(&self) -> usize {
        vector_size(self.binder, 1)
    }
}

/// Client `pre_shared_key` data, RFC 8446 section 4.2.11. Identities
/// and binders are paired by their places, never sorted by identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OfferedPsks {
    /// Offered pre-shared key identities in wire order.
    pub identities: List<PskIdentity>,
    /// Binder for each offered identity, in the same order.
    pub binders: List<PskBinder>,
}

impl Wire for OfferedPsks {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identities = read_list::<PskIdentity>(reader, 2, 7, 65535)?;
        let binders = read_list::<PskBinder>(reader, 2, 33, 65535)?;
        if binders.count != identities.count {
            return Err(Error::Count);
        }
        Ok(Self {
            identities,
            binders,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.binders.count != self.identities.count {
            return Err(Error::Count);
        }
        write_list(writer, bytes, &self.identities, 2, 7, 65535)?;
        write_list(writer, bytes, &self.binders, 2, 33, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.identities.span, 2).saturating_add(vector_size(self.binders.span, 2))
    }
}

/// `certificate_authorities` data, RFC 8446 section 4.2.4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateAuthorities {
    /// Accepted certificate authorities in wire order.
    pub authorities: List<DistinguishedName>,
}

impl Wire for CertificateAuthorities {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let authorities = read_list(reader, 2, 3, 65535)?;
        Ok(Self { authorities })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.authorities, 2, 3, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.authorities.span, 2)
    }
}

/// One `oid_filters` entry, RFC 8446 section 4.2.5.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OidFilter {
    /// Span of the DER-encoded object identifier.
    pub oid: Span,
    /// Span of the encoded extension values matched by the filter.
    pub values: Span,
}

impl Wire for OidFilter {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let oid = read_nonempty(reader, 1)?;
        let values = reader.vector(2)?;
        Ok(Self { oid, values })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.oid, 1)?;
        writer.vector(bytes, self.values, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.oid, 1).saturating_add(vector_size(self.values, 2))
    }
}

/// Ordered `oid_filters` data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OidFilters {
    /// Certificate extension filters in wire order.
    pub filters: List<OidFilter>,
}

impl Wire for OidFilters {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let filters = reader.list(2)?;
        Ok(Self { filters })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.list(bytes, &self.filters, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.filters.span, 2)
    }
}

/// `renegotiation_info`, RFC 5746 section 3.2. The engine verifies the
/// concatenated Finished values against its prior handshake.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RenegotiationInfo {
    /// Span of the verification data binding the renegotiation.
    pub renegotiated_connection: Span,
}

impl Wire for RenegotiationInfo {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let renegotiated_connection = reader.vector(1)?;
        Ok(Self {
            renegotiated_connection,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.renegotiated_connection, 1)
    }
    fn size(&self) -> usize {
        vector_size(self.renegotiated_connection, 1)
    }
}

/// One encoded signed certificate timestamp, RFC 6962 section 3.3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncodedTimestamp {
    /// Span of the encoded signed certificate timestamp.
    pub timestamp: Span,
}

impl Wire for EncodedTimestamp {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let timestamp = read_nonempty(reader, 2)?;
        Ok(Self { timestamp })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_nonempty(writer, bytes, self.timestamp, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.timestamp, 2)
    }
}

/// `signed_certificate_timestamp` data. The client request is empty;
/// the server response and certificate entry carry this list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedCertificateTimestamps {
    /// Signed certificate timestamp entries in wire order.
    pub timestamps: List<EncodedTimestamp>,
}

impl Wire for SignedCertificateTimestamps {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let timestamps = read_list(reader, 2, 1, 65535)?;
        Ok(Self { timestamps })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.timestamps, 2, 1, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.timestamps.span, 2)
    }
}

/// The decoded version one signed certificate timestamp.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedCertificateTimestamp {
    /// Version of the signed certificate timestamp format.
    pub version: u8,
    /// Identifier of the certificate transparency log.
    pub log_id: [u8; 32],
    /// Timestamp in milliseconds since the Unix epoch.
    pub timestamp: u64,
    /// Extensions in the order sent by the peer.
    pub extensions: Span,
    /// Signature algorithm and signature for the parameters.
    pub signed: CertificateVerify,
}

impl Wire for SignedCertificateTimestamp {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let version = reader.byte()?;
        if version != 0 {
            return Err(Error::Version);
        }
        let log_id = reader.array::<32>()?;
        let timestamp = reader.number(8)?;
        let extensions = reader.vector(2)?;
        let signed = CertificateVerify::read_from(reader)?;
        Ok(Self {
            version,
            log_id,
            timestamp,
            extensions,
            signed,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.version != 0 {
            return Err(Error::Version);
        }
        writer.byte(self.version)?;
        writer.bytes(&self.log_id)?;
        writer.number(self.timestamp, 8)?;
        writer.vector(bytes, self.extensions, 2)?;
        self.signed.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        (41 + vector_size(self.extensions, 2)).saturating_add(self.signed.size())
    }
}

/// `compress_certificate` data, RFC 8879 section 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateCompressionAlgorithms {
    /// Algorithm identifiers in wire order.
    pub algorithms: List<u16>,
}

impl Wire for CertificateCompressionAlgorithms {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let algorithms = read_pairs(reader, 1, 2, 254)?;
        Ok(Self { algorithms })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_pairs(writer, bytes, &self.algorithms, 1, 2, 254)
    }
    fn size(&self) -> usize {
        vector_size(self.algorithms.span, 1)
    }
}

/// `CompressedCertificate` from RFC 8879 section 4. Decompression and
/// verification of the declared decompressed size are engine work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompressedCertificate {
    /// Numeric identifier of the algorithm in use.
    pub algorithm: u16,
    /// Length of the certificate message after decompression, in bytes;
    /// at most `0xff_ffff`.
    pub uncompressed_length: u32,
    /// Span of the compressed certificate message.
    pub compressed: Span,
}

impl Wire for CompressedCertificate {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let algorithm = reader.u16()?;
        let uncompressed_length = reader.number(3)? as u32;
        let compressed = read_nonempty(reader, 3)?;
        Ok(Self {
            algorithm,
            uncompressed_length,
            compressed,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.algorithm), 2)?;
        writer.number(u64::from(self.uncompressed_length), 3)?;
        write_nonempty(writer, bytes, self.compressed, 3)
    }
    fn size(&self) -> usize {
        5 + vector_size(self.compressed, 3)
    }
}

/// PSK and RSA PSK `ServerKeyExchange`, RFC 4279 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerPskKeyExchange {
    /// Span of the pre-shared key identity hint.
    pub identity_hint: Span,
}

impl Wire for ServerPskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity_hint = reader.vector(2)?;
        Ok(Self { identity_hint })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity_hint, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.identity_hint, 2)
    }
}

/// DHE PSK `ServerKeyExchange`, RFC 4279 section 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerDhePskKeyExchange {
    /// Span of the pre-shared key identity hint.
    pub identity_hint: Span,
    /// Public key exchange parameters.
    pub parameters: ServerDhParameters,
}

impl Wire for ServerDhePskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity_hint = reader.vector(2)?;
        let parameters = ServerDhParameters::read_from(reader)?;
        Ok(Self {
            identity_hint,
            parameters,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity_hint, 2)?;
        self.parameters.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        vector_size(self.identity_hint, 2).saturating_add(self.parameters.size())
    }
}

/// ECDHE PSK `ServerKeyExchange`, RFC 5489 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerEcdhePskKeyExchange {
    /// Span of the pre-shared key identity hint.
    pub identity_hint: Span,
    /// Public key exchange parameters.
    pub parameters: ServerEcdhParameters,
}

impl Wire for ServerEcdhePskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity_hint = reader.vector(2)?;
        let parameters = ServerEcdhParameters::read_from(reader)?;
        Ok(Self {
            identity_hint,
            parameters,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity_hint, 2)?;
        self.parameters.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        vector_size(self.identity_hint, 2).saturating_add(self.parameters.size())
    }
}

/// PSK `ClientKeyExchange`, RFC 4279 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientPskKeyExchange {
    /// Pre-shared key identity from the wire.
    pub identity: Span,
}

impl Wire for ClientPskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity = reader.vector(2)?;
        Ok(Self { identity })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.identity, 2)
    }
}

/// DHE PSK `ClientKeyExchange`, RFC 4279 section 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientDhePskKeyExchange {
    /// Pre-shared key identity from the wire.
    pub identity: Span,
    /// Span of the peer's encoded public key.
    pub public_key: Span,
}

impl Wire for ClientDhePskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity = reader.vector(2)?;
        let public_key = read_nonempty(reader, 2)?;
        Ok(Self {
            identity,
            public_key,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity, 2)?;
        write_nonempty(writer, bytes, self.public_key, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.identity, 2).saturating_add(vector_size(self.public_key, 2))
    }
}

/// RSA PSK `ClientKeyExchange`, RFC 4279 section 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientRsaPskKeyExchange {
    /// Pre-shared key identity from the wire.
    pub identity: Span,
    /// Span of the encrypted premaster secret.
    pub encrypted_premaster_secret: Span,
}

impl Wire for ClientRsaPskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity = reader.vector(2)?;
        let encrypted_premaster_secret = reader.vector(2)?;
        Ok(Self {
            identity,
            encrypted_premaster_secret,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity, 2)?;
        writer.vector(bytes, self.encrypted_premaster_secret, 2)
    }
    fn size(&self) -> usize {
        vector_size(self.identity, 2)
            .saturating_add(vector_size(self.encrypted_premaster_secret, 2))
    }
}

/// ECDHE PSK `ClientKeyExchange`, RFC 5489 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientEcdhePskKeyExchange {
    /// Pre-shared key identity from the wire.
    pub identity: Span,
    /// Span of the peer's encoded public key.
    pub public_key: Span,
}

impl Wire for ClientEcdhePskKeyExchange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let identity = reader.vector(2)?;
        let public_key = read_nonempty(reader, 1)?;
        Ok(Self {
            identity,
            public_key,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.identity, 2)?;
        write_nonempty(writer, bytes, self.public_key, 1)
    }
    fn size(&self) -> usize {
        vector_size(self.identity, 2).saturating_add(vector_size(self.public_key, 1))
    }
}

/// One `status_request_v2` method, RFC 6961 section 2.2. The request
/// for the defined OCSP methods is decoded with `OcspRequest`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatusRequestItem {
    /// Requested certificate status format.
    pub status_type: u8,
    /// Opaque request body for the indicated status type.
    pub request: Span,
}

impl Wire for StatusRequestItem {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let status_type = reader.byte()?;
        let request = reader.vector(2)?;
        Ok(Self {
            status_type,
            request,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.byte(self.status_type)?;
        writer.vector(bytes, self.request, 2)
    }
    fn size(&self) -> usize {
        1 + vector_size(self.request, 2)
    }
}

/// Client `status_request_v2` data, in descending preference order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatusRequests {
    /// Certificate status requests in wire order.
    pub requests: List<StatusRequestItem>,
}

impl Wire for StatusRequests {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let requests = read_list(reader, 2, 1, 65535)?;
        Ok(Self { requests })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.requests, 2, 1, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.requests.span, 2)
    }
}

/// One certificate URL and hash, RFC 6066 section 5.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UrlAndHash {
    /// Span of the URL for the certificate or certificate chain.
    pub url: Span,
    /// Fixed padding byte from the wire.
    pub padding: u8,
    /// SHA-1 hash of the referenced certificate or chain.
    pub sha1_hash: [u8; 20],
}

impl Wire for UrlAndHash {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let url = read_nonempty(reader, 2)?;
        let padding = reader.byte()?;
        if padding != 1 {
            return Err(Error::Value);
        }
        let sha1_hash = reader.array::<20>()?;
        Ok(Self {
            url,
            padding,
            sha1_hash,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.padding != 1 {
            return Err(Error::Value);
        }
        write_nonempty(writer, bytes, self.url, 2)?;
        writer.byte(self.padding)?;
        writer.bytes(&self.sha1_hash)
    }
    fn size(&self) -> usize {
        vector_size(self.url, 2).saturating_add(21)
    }
}

/// `CertificateURL`, RFC 6066 section 5. A `PkiPath` uses a single URL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateUrl {
    /// Whether the URLs identify individual certificates or a packed chain.
    pub chain_type: u8,
    /// Certificate or chain locations in wire order.
    pub urls: List<UrlAndHash>,
}

impl Wire for CertificateUrl {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let chain_type = reader.byte()?;
        if chain_type > 1 {
            return Err(Error::Value);
        }
        let urls = read_list::<UrlAndHash>(reader, 2, 1, 65535)?;
        if chain_type != 0 && urls.count != 1 {
            return Err(Error::Count);
        }
        Ok(Self { chain_type, urls })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.chain_type > 1 {
            return Err(Error::Value);
        }
        if self.chain_type != 0 && self.urls.count != 1 {
            return Err(Error::Count);
        }
        writer.byte(self.chain_type)?;
        write_list(writer, bytes, &self.urls, 2, 1, 65535)
    }
    fn size(&self) -> usize {
        1 + vector_size(self.urls.span, 2)
    }
}

/// Certificate entry `delegated_credential` data, RFC 9345 section 4.
/// Signature and certificate validity checks belong to the engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DelegatedCredential {
    /// Credential validity time in seconds relative to the certificate's start.
    pub valid_time: u32,
    /// Expected signature scheme for the delegated credential's use.
    pub certificate_verify_algorithm: u16,
    /// Span of the encoded delegated public key.
    pub subject_public_key_info: Span,
    /// Numeric identifier of the algorithm in use.
    pub algorithm: u16,
    /// Span of the signature bytes.
    pub signature: Span,
}

impl Wire for DelegatedCredential {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let valid_time = reader.u32()?;
        let certificate_verify_algorithm = reader.u16()?;
        let subject_public_key_info = read_nonempty(reader, 3)?;
        let algorithm = reader.u16()?;
        let signature = read_nonempty(reader, 2)?;
        Ok(Self {
            valid_time,
            certificate_verify_algorithm,
            subject_public_key_info,
            algorithm,
            signature,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.valid_time), 4)?;
        writer.number(u64::from(self.certificate_verify_algorithm), 2)?;
        write_nonempty(writer, bytes, self.subject_public_key_info, 3)?;
        writer.number(u64::from(self.algorithm), 2)?;
        write_nonempty(writer, bytes, self.signature, 2)
    }
    fn size(&self) -> usize {
        (8 + vector_size(self.subject_public_key_info, 3))
            .saturating_add(vector_size(self.signature, 2))
    }
}

/// The outer `encrypted_client_hello` data, RFC 9849 section 5.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EchOuter {
    /// Key derivation function identifier for the selected cipher suite.
    pub kdf_id: u16,
    /// Authenticated encryption algorithm identifier.
    pub aead_id: u16,
    /// Identifier of the server encryption configuration.
    pub config_id: u8,
    /// Span of the encapsulated key from the client.
    pub encapsulated_key: Span,
    /// Span of the encrypted client hello payload.
    pub payload: Span,
}

impl Wire for EchOuter {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let kdf_id = reader.u16()?;
        let aead_id = reader.u16()?;
        let config_id = reader.byte()?;
        let encapsulated_key = reader.vector(2)?;
        let payload = read_nonempty(reader, 2)?;
        Ok(Self {
            kdf_id,
            aead_id,
            config_id,
            encapsulated_key,
            payload,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.kdf_id), 2)?;
        writer.number(u64::from(self.aead_id), 2)?;
        writer.byte(self.config_id)?;
        writer.vector(bytes, self.encapsulated_key, 2)?;
        write_nonempty(writer, bytes, self.payload, 2)
    }
    fn size(&self) -> usize {
        (5 + vector_size(self.encapsulated_key, 2)).saturating_add(vector_size(self.payload, 2))
    }
}

/// Client `encrypted_client_hello` data. The inner form is empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncryptedClientHello {
    /// Outer client hello carrying an encrypted inner message, tag 0.
    Outer(EchOuter),
    /// Marker sent within the encrypted inner client hello, tag 1.
    Inner(EmptyExtension),
}

impl Wire for EncryptedClientHello {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        match reader.byte()? {
            0 => Ok(Self::Outer(EchOuter::read_from(reader)?)),
            1 => Ok(Self::Inner(EmptyExtension)),
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        match self {
            Self::Outer(outer) => {
                writer.byte(0)?;
                outer.write_to(bytes, writer)
            }
            Self::Inner(_) => writer.byte(1),
        }
    }
    fn size(&self) -> usize {
        match self {
            Self::Outer(outer) => 1 + outer.size(),
            Self::Inner(_) => 1,
        }
    }
}

/// One ECH configuration, RFC 9849 section 4. Configuration versions
/// determine the interpretation of their contents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EchConfig {
    /// Version of the encrypted client hello configuration format.
    pub version: u16,
    /// Span of the version-specific encryption configuration.
    pub contents: Span,
}

impl Wire for EchConfig {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let version = reader.u16()?;
        let contents = reader.vector(2)?;
        Ok(Self { version, contents })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.version), 2)?;
        writer.vector(bytes, self.contents, 2)
    }
    fn size(&self) -> usize {
        2 + vector_size(self.contents, 2)
    }
}

/// ECH retry configurations carried in `EncryptedExtensions`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EchRetryConfigs {
    /// Server encryption configurations in wire order.
    pub configs: List<EchConfig>,
}

impl Wire for EchRetryConfigs {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let configs = read_list(reader, 2, 1, 65535)?;
        Ok(Self { configs })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_list(writer, bytes, &self.configs, 2, 1, 65535)
    }
    fn size(&self) -> usize {
        vector_size(self.configs.span, 2)
    }
}

/// `ech_outer_extensions` data in an encoded `ClientHelloInner`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EchOuterExtensions {
    /// Extension types copied from the outer client hello.
    pub types: List<u16>,
}

impl Wire for EchOuterExtensions {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let types = read_pairs(reader, 1, 2, 254)?;
        Ok(Self { types })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        write_pairs(writer, bytes, &self.types, 1, 2, 254)
    }
    fn size(&self) -> usize {
        vector_size(self.types.span, 1)
    }
}

/// A response in an OCSP multi list may be empty for a certificate
/// without a response, RFC 6961 section 2.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionalOcspResponse {
    /// Span of the encoded OCSP response.
    pub response: Span,
}

impl Wire for OptionalOcspResponse {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let response = reader.vector(3)?;
        Ok(Self { response })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.vector(bytes, self.response, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.response, 3)
    }
}

/// The OCSP multi `CertificateStatus` body after its status type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultipleOcspResponses {
    /// Per-certificate OCSP responses in wire order.
    pub responses: List<OptionalOcspResponse>,
}

impl Wire for MultipleOcspResponses {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let responses = reader.list::<OptionalOcspResponse>(3)?;
        nonempty(responses.span)?;
        Ok(Self { responses })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        nonempty(self.responses.span)?;
        writer.list(bytes, &self.responses, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.responses.span, 3)
    }
}

/// One `supplemental_data` item, RFC 4680 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupplementalDataEntry {
    /// Numeric identifier of the supplemental data format.
    pub data_type: u16,
    /// Span of the opaque wire data.
    pub data: Span,
}

impl Wire for SupplementalDataEntry {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let data_type = reader.u16()?;
        let data = reader.vector(2)?;
        Ok(Self { data_type, data })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(self.data_type), 2)?;
        writer.vector(bytes, self.data, 2)
    }
    fn size(&self) -> usize {
        2 + vector_size(self.data, 2)
    }
}

/// `SupplementalData`, RFC 4680 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupplementalData {
    /// Supplemental data records in wire order.
    pub entries: List<SupplementalDataEntry>,
}

impl Wire for SupplementalData {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let entries = reader.list::<SupplementalDataEntry>(3)?;
        nonempty(entries.span)?;
        Ok(Self { entries })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        nonempty(self.entries.span)?;
        writer.list(bytes, &self.entries, 3)
    }
    fn size(&self) -> usize {
        vector_size(self.entries.span, 3)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::fmt::Debug;
    use std::vec::Vec;

    fn span(bytes: &[u8]) -> Span {
        Span {
            start: 0,
            end: bytes.len(),
        }
    }

    fn put(pool: &mut Vec<u8>, bytes: &[u8]) -> Span {
        let start = pool.len();
        pool.extend_from_slice(bytes);
        Span {
            start,
            end: pool.len(),
        }
    }

    /// The octets of `value`, written into a room of its size.
    fn emit<T: Wire>(value: &T, source: &[u8]) -> Result<Vec<u8>, Error> {
        let mut out = vec![0; value.size()];
        assert_eq!(write(value, source, &mut out)?, out.len());
        Ok(out)
    }

    /// The one structure that takes all of `bytes`.
    fn one<T: Wire>(bytes: &[u8]) -> Result<T, Error> {
        let (value, used) = read::<T>(bytes)?;
        if used != bytes.len() {
            return Err(Error::Shape(Flaw::Spare));
        }
        Ok(value)
    }

    /// Writes `value`, checks its size and that one octet less room is
    /// refused, reads it back, and writes what it read: the same octets.
    fn check<T>(value: T, source: &[u8]) -> Result<(Vec<u8>, T), Error>
    where
        T: Wire + Copy + Debug + PartialEq,
    {
        let bytes = emit(&value, source)?;
        assert_eq!(value.size(), bytes.len());
        if let Some(short) = bytes.len().checked_sub(1) {
            assert!(write(&value, source, &mut vec![0; short]).is_err());
        }
        let decoded = one::<T>(&bytes)?;
        // Spans refer to different sources; the octets they denote agree.
        assert_eq!(emit(&decoded, &bytes)?, bytes);
        // Spans now refer to wire positions, so equality is literal.
        assert_eq!(one::<T>(&emit(&decoded, &bytes)?)?, decoded);
        Ok((bytes, decoded))
    }

    fn list<T: Wire>(values: &[T], source: &[u8]) -> Result<Vec<u8>, Error> {
        let mut bytes = Vec::new();
        for value in values {
            bytes.extend(emit(value, source)?);
        }
        Ok(bytes)
    }

    fn number(bytes: &[u8]) -> Result<usize, Error> {
        bytes.iter().try_fold(0usize, |number, byte| {
            number
                .checked_mul(256)
                .and_then(|number| number.checked_add(usize::from(*byte)))
                .ok_or(Error::Length)
        })
    }

    fn prefixed(bytes: &[u8], width: usize) -> Result<(), Error> {
        let length = bytes.get(..width).ok_or(Error::Length)?;
        let body = bytes.get(width..).ok_or(Error::Length)?;
        assert_eq!(number(length)?, body.len());
        Ok(())
    }

    /// A handshake message's octets, written with `Handshake::header` and
    /// read back with `Handshake::read`.
    fn handshake(kind: u8, body: &[u8]) -> Result<Vec<u8>, Error> {
        let message = Handshake { kind, body };
        let mut wire = message.header()?.to_vec();
        wire.extend_from_slice(body);
        let (read, rest) = <Handshake<'_> as fictionet_pz::Read>::read(&wire)?;
        assert_eq!(read, message);
        assert_eq!(rest, [0u8; 0]);
        Ok(wire)
    }

    fn extension(kind: u16, body: &[u8]) -> Result<Vec<u8>, Error> {
        Ok(check(
            Extension {
                kind,
                data: span(body),
            },
            body,
        )?
        .0)
    }

    fn extensions() -> Result<Vec<u8>, Error> {
        let versions = [2, 3, 4];
        let mut bytes = extension(43, &versions)?;
        bytes.extend(extension(0xaaaa, &[7, 8, 9])?);
        Ok(bytes)
    }

    /// Reads `bytes` twice over: the first read takes exactly one copy.
    fn leaves_next_message<T: Wire + Debug + PartialEq>(bytes: &[u8]) -> Result<(), Error> {
        let expected = one::<T>(bytes)?;
        let joined = [bytes, bytes].concat();
        let (found, used) = read::<T>(&joined)?;
        assert_eq!(used, bytes.len());
        assert_eq!(emit(&found, &joined)?, emit(&expected, bytes)?);
        Ok(())
    }

    #[test]
    fn completed_reads_leave_the_next_message_in_the_source() -> Result<(), Error> {
        let raw = extensions()?;
        let wire = emit(
            &Extensions {
                entries: List::new(span(&raw), 2),
            },
            &raw,
        )?;
        leaves_next_message::<Extensions>(&wire)?;
        leaves_next_message::<Extensions>(&emit(&Extensions::EMPTY, &[])?)?;
        let raw = [0, 0, 1, 0x30];
        let wire = emit(
            &Certificate12 {
                certificates: List::new(span(&raw), 1),
            },
            &raw,
        )?;
        leaves_next_message::<Certificate12>(&wire)?;
        let header = HandshakeHeader::new(11, 257)?;
        leaves_next_message::<HandshakeHeader>(&emit(&header, &[])?)
    }

    #[test]
    fn a_refused_message_leaves_the_next_one_readable() -> Result<(), Error> {
        let entry = extension(65535, &[])?;
        let mut duplicate = u16::try_from(entry.len() * 2)
            .map_err(|_| Error::Length)?
            .to_be_bytes()
            .to_vec();
        duplicate.extend_from_slice(&entry);
        duplicate.extend_from_slice(&entry);
        let valid = emit(
            &Extensions {
                entries: List::new(span(&entry), 1),
            },
            &entry,
        )?;
        assert_eq!(
            read::<Extensions>(&duplicate).err(),
            Some(Error::DuplicateExtension)
        );
        assert!(one::<Extensions>(&valid).is_ok());
        assert!(one::<Certificate12>(&[0, 0, 1, 0]).is_err());
        assert!(one::<Certificate12>(&[0, 0, 0]).is_ok());
        Ok(())
    }

    #[test]
    fn record_lengths_describe_the_fragment() -> Result<(), Error> {
        for length in [0, 1, 31, 16384] {
            let source = vec![0x73; length];
            let record = PlaintextRecord {
                content_type: if length == 0 { 23 } else { 22 },
                legacy_version: 0x0301,
                fragment: &source,
            };
            let mut bytes = record.header()?.to_vec();
            bytes.extend_from_slice(&source);
            let (read, rest) = <PlaintextRecord<'_> as fictionet_pz::Read>::read(&bytes)?;
            assert_eq!(read, record);
            assert_eq!(rest, [0u8; 0]);
            for cut in 0..bytes.len() {
                assert!(<PlaintextRecord<'_> as fictionet_pz::Read>::read(&bytes[..cut]).is_err());
            }
            assert_eq!(number(&bytes[3..5])?, source.len());
            let header = one::<RecordHeader>(&bytes[..5])?;
            let (_, independent) =
                tls_parser::parse_tls_record_header(&bytes).map_err(|_| Error::Value)?;
            assert_eq!(header.length.get(), independent.len);
            assert_eq!(header.legacy_version.get(), independent.version.0);
            assert_eq!(header.content_type, independent.record_type.0);
            let (_, independent) =
                tls_parser::parse_tls_raw_record(&bytes).map_err(|_| Error::Value)?;
            assert_eq!(read.fragment, independent.data);
        }
        for length in [1, 17, 16640] {
            let source = vec![0xa5; length];
            let (bytes, _) = check(
                Ciphertext13 {
                    opaque_type: 23,
                    legacy_version: 0x0303,
                    encrypted_record: span(&source),
                },
                &source,
            )?;
            assert_eq!(number(&bytes[3..5])?, source.len());
        }
        Ok(())
    }

    #[test]
    fn entry_status_reads_ocsp_and_refuses_other_types() {
        use fictionet_pz::Read;
        let wire = [1, 0, 0, 2, 0x30, 0, 9];
        let (status, rest) = EntryStatus::read(&wire).unwrap();
        assert_eq!(status, EntryStatus::Ocsp(StapledOcsp { response: &wire[4..6] }));
        assert_eq!(status.tag(), 1);
        assert_eq!(rest, &[9]);
        let (_, independent) =
            tls_parser::parse_tls_handshake_certificatestatus(&wire[..6]).unwrap();
        assert_eq!(independent.blob, &wire[4..6]);
        assert_eq!(EntryStatus::read(&[1, 0, 0, 0]), Err(Error::Length));
        assert_eq!(EntryStatus::read(&[2, 0, 0, 1, 0]), Err(Error::Value));
        for cut in 0..6 {
            assert_eq!(EntryStatus::read(&wire[..cut]), Err(CUT));
        }
    }

    #[test]
    fn record_limits_and_fixed_fields_are_enforced() {
        let long = vec![0; 16_385];
        let record = PlaintextRecord {
            content_type: 22,
            legacy_version: 0x0303,
            fragment: &long,
        };
        assert_eq!(record.header(), Err(Error::Length));
        let empty = PlaintextRecord {
            fragment: &[],
            ..record
        };
        assert_eq!(empty.header(), Err(Error::Length));
        for (wire, error) in [
            ([22, 3, 3, 0x40, 1], Error::Length),
            ([22, 3, 3, 0, 0], Error::Length),
            ([19, 3, 3, 0, 1], Error::Value),
            ([25, 3, 3, 0, 1], Error::Value),
        ] {
            let mut bytes = wire.to_vec();
            bytes.resize(5 + 16_385, 0);
            assert_eq!(
                <PlaintextRecord<'_> as fictionet_pz::Read>::read(&bytes),
                Err(error)
            );
        }
        for kind in [0, 19, 25, 255] {
            assert_eq!(
                emit(&RecordHeader::new(kind, 0x0303, 0), &[]).err(),
                Some(Error::Value)
            );
        }
        assert_eq!(
            one::<RecordHeader>(&[22, 3, 3, 0x48, 1]).err(),
            Some(Error::Length)
        );
        assert_eq!(
            one::<Ciphertext13>(&[22, 3, 3, 0, 1, 0]).err(),
            Some(Error::Value)
        );
        assert_eq!(
            one::<Ciphertext13>(&[23, 3, 1, 0, 1, 0]).err(),
            Some(Error::Version)
        );
        assert_eq!(
            one::<Ciphertext13>(&[23, 3, 3, 0, 0]).err(),
            Some(Error::Length)
        );
        assert_eq!(
            one::<Ciphertext13>(&[23, 3, 3, 0x41, 1]).err(),
            Some(Error::Length)
        );
    }

    #[test]
    fn header_and_handshake_lengths_roundtrip() -> Result<(), Error> {
        for length in [0, 1, 255, 256, 65535, 65536, 0xff_ffff] {
            let (bytes, header) = check(HandshakeHeader::new(11, length)?, &[])?;
            assert_eq!(header.length(), length);
            assert_eq!(number(&bytes[1..])?, length as usize);
        }
        assert_eq!(HandshakeHeader::new(11, 0x100_0000), Err(Error::Length));
        for length in [0, 1, 15, 256] {
            let source = vec![0x16; length];
            let wire = handshake(20, &source)?;
            prefixed(&wire[1..], 3)?;
        }
        for kind in [20, 21, 22, 23, 24] {
            check(RecordHeader::new(kind, 0x0303, 18432), &[])?;
        }
        Ok(())
    }

    #[test]
    fn alerts_and_cipher_changes_preserve_their_fields() -> Result<(), Error> {
        for level in [1, 2] {
            for description in [0, 10, 20, 22, 40, 42, 47, 70, 80, 109, 110, 120, 121] {
                let (bytes, own) = check(Alert { level, description }, &[])?;
                let (_, independent) =
                    tls_parser::parse_tls_message_alert(&bytes).map_err(|_| Error::Value)?;
                let tls_parser::TlsMessage::Alert(independent) = independent else {
                    return Err(Error::Value);
                };
                assert_eq!(own.level, independent.severity.0);
                assert_eq!(own.description, independent.code.0);
            }
        }
        check(ChangeCipherSpec { value: 1 }, &[])?;
        for value in [0, 2, 255] {
            assert_eq!(one::<ChangeCipherSpec>(&[value]).err(), Some(Error::Value));
            assert!(one::<Alert>(&[value, 0]).is_err() || value == 2);
        }
        Ok(())
    }

    #[test]
    fn empty_handshake_bodies_finish_without_input() -> Result<(), Error> {
        check(EmptyExtension, &[])?;
        assert_eq!(read::<EmptyExtension>(&[1, 2])?, (EmptyExtension, 0));
        for kind in [0, 14, 5] {
            let wire = handshake(kind, &[])?;
            let (tail, _) =
                tls_parser::parse_tls_message_handshake(&wire).map_err(|_| Error::Value)?;
            assert_eq!(tail, []);
        }
        Ok(())
    }

    #[test]
    fn extensions_keep_wire_order_including_unknown_types() -> Result<(), Error> {
        let raw = extensions()?;
        let value = Extensions {
            entries: List::new(span(&raw), 2),
        };
        let (bytes, value) = check(value, &raw)?;
        prefixed(&bytes, 2)?;
        let kinds: Vec<_> = value
            .entries
            .items(&bytes)
            .map(|entry| entry.kind)
            .collect();
        let (_, independent) =
            tls_parser::parse_tls_extensions(&bytes[2..]).map_err(|_| Error::Value)?;
        let other: Vec<_> = independent
            .iter()
            .map(|entry| match entry {
                tls_parser::TlsExtension::Grease(kind, _) => *kind,
                entry => tls_parser::TlsExtensionType::from(entry).0,
            })
            .collect();
        assert_eq!(kinds, other);
        Ok(())
    }

    #[test]
    fn extension_types_cannot_repeat() -> Result<(), Error> {
        for kind in [0, 63, 64, 0xaaaa, 65535] {
            let entry = extension(kind, &[])?;
            let duplicate = [entry.as_slice(), entry.as_slice()].concat();
            let value = Extensions {
                entries: List::new(span(&duplicate), 2),
            };
            assert_eq!(
                emit(&value, &duplicate).err(),
                Some(Error::DuplicateExtension)
            );
            let mut bytes = u16::try_from(duplicate.len())
                .map_err(|_| Error::Length)?
                .to_be_bytes()
                .to_vec();
            bytes.extend(duplicate);
            assert_eq!(
                one::<Extensions>(&bytes).err(),
                Some(Error::DuplicateExtension)
            );
            let valid = Extensions {
                entries: List::new(span(&entry), 1),
            };
            let bytes = emit(&valid, &entry)?;
            for _ in 0..3 {
                assert_eq!(one::<Extensions>(&bytes)?.entries.count, 1);
            }
        }
        Ok(())
    }

    #[test]
    fn hellos_roundtrip_with_optional_and_required_extensions() -> Result<(), Error> {
        for session_length in [0_u8, 1, 32] {
            let mut source = Vec::new();
            let session_id = put(&mut source, &vec![0x59; usize::from(session_length)]);
            let ciphers = put(&mut source, &[0x13, 1, 0x13, 2, 0xaa, 0xaa]);
            let compression = put(&mut source, &[0]);
            let extension_data = extensions()?;
            let extension_span = put(&mut source, &extension_data);
            let extension_value = Extensions {
                entries: List::new(extension_span, 2),
            };
            let block = emit(&extension_value, &source)?;
            let block_span = put(&mut source, &block);
            let common = ClientHello12 {
                version: 0x0303,
                random: [session_length; 32],
                session_id,
                cipher_suites: List::new(ciphers, 3),
                compression_methods: List::new(compression, 1),
                extensions: List::new(block_span, 1),
            };
            agree_client_hello12(common, &source, usize::from(session_length))?;
            let hello = ClientHello13 {
                legacy_version: 0x0303,
                random: common.random,
                legacy_session_id: session_id,
                cipher_suites: common.cipher_suites,
                compression_length: 1,
                compression_method: 0,
                extensions: extension_value,
            };
            check(hello, &source)?;
            agree_server_hello12(common.random, session_id, block_span, &source)?;
            check(
                ServerHello13 {
                    legacy_version: 0x0303,
                    random: common.random,
                    legacy_session_id_echo: session_id,
                    cipher_suite: 0x1301,
                    legacy_compression_method: 0,
                    extensions: extension_value,
                },
                &source,
            )?;
        }
        Ok(())
    }

    fn agree_client_hello12(
        common: ClientHello12,
        source: &[u8],
        session_length: usize,
    ) -> Result<(), Error> {
        for value in [
            common,
            ClientHello12 {
                extensions: List::EMPTY,
                ..common
            },
        ] {
            let (bytes, parsed) = check(value, source)?;
            let wire = handshake(1, &bytes)?;
            let (_, other) =
                tls_parser::parse_tls_message_handshake(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsMessage::Handshake(tls_parser::TlsMessageHandshake::ClientHello(
                other,
            )) = other
            else {
                return Err(Error::Value);
            };
            assert_eq!(parsed.version, other.version.0);
            assert_eq!(parsed.random.as_slice(), other.random);
            assert_eq!(
                parsed.session_id.len(),
                other.session_id.map_or(0, <[u8]>::len)
            );
            let own: Vec<_> = parsed.cipher_suites.items(&bytes).collect();
            let theirs: Vec<_> = other.ciphers.iter().map(|suite| suite.0).collect();
            assert_eq!(own, theirs);
            assert_eq!(
                number(&bytes[35 + session_length..37 + session_length])?,
                own.len() * 2
            );
            assert_eq!(usize::from(bytes[34]), parsed.session_id.len());
        }
        Ok(())
    }

    fn agree_server_hello12(
        random: [u8; 32],
        session_id: Span,
        block_span: Span,
        source: &[u8],
    ) -> Result<(), Error> {
        let server12 = ServerHello12 {
            version: 0x0303,
            random,
            session_id,
            cipher_suite: 0xc02f,
            compression_method: 0,
            extensions: List::new(block_span, 1),
        };
        for server in [
            server12,
            ServerHello12 {
                extensions: List::EMPTY,
                ..server12
            },
        ] {
            let (bytes, own) = check(server, source)?;
            let wire = handshake(2, &bytes)?;
            let (_, other) =
                tls_parser::parse_tls_message_handshake(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsMessage::Handshake(tls_parser::TlsMessageHandshake::ServerHello(
                other,
            )) = other
            else {
                return Err(Error::Value);
            };
            assert_eq!(own.cipher_suite, other.cipher.0);
            assert_eq!(own.random.as_slice(), other.random);
            assert_eq!(own.compression_method, other.compression.0);
        }
        Ok(())
    }

    #[test]
    fn hello_session_limits_and_legacy_compression_are_enforced() -> Result<(), Error> {
        let mut bytes = vec![3, 3];
        bytes.extend([0; 32]);
        bytes.push(33);
        assert_eq!(read::<ClientHello12>(&bytes).err(), Some(Error::Length));
        assert_eq!(read::<ClientHello13>(&bytes).err(), Some(Error::Length));
        assert_eq!(read::<ServerHello12>(&bytes).err(), Some(Error::Length));
        assert_eq!(read::<ServerHello13>(&bytes).err(), Some(Error::Length));
        let source = [0x13, 1];
        let hello = ClientHello13 {
            legacy_version: 0x0303,
            random: [0; 32],
            legacy_session_id: Span::EMPTY,
            cipher_suites: List::new(span(&source), 1),
            compression_length: 1,
            compression_method: 0,
            extensions: Extensions::EMPTY,
        };
        assert_eq!(emit(&hello, &source).err(), Some(Error::Length));
        let raw = extensions()?;
        let mut pool = source.to_vec();
        let entries = put(&mut pool, &raw);
        let hello = ClientHello13 {
            extensions: Extensions {
                entries: List::new(entries, 2),
            },
            ..hello
        };
        for value in [
            ClientHello13 {
                compression_length: 2,
                ..hello
            },
            ClientHello13 {
                compression_method: 1,
                ..hello
            },
            ClientHello13 {
                legacy_version: 0x0304,
                ..hello
            },
        ] {
            assert!(emit(&value, &pool).is_err());
        }
        Ok(())
    }

    #[test]
    fn certificate_vectors_preserve_entries_and_request_contexts() -> Result<(), Error> {
        for count in [0, 1, 3] {
            let source = [0x30, 1, 0];
            let entry = CertificateEntry12 {
                certificate: span(&source),
            };
            check(entry, &source)?;
            let raw = list(&vec![entry; count], &source)?;
            let value = Certificate12 {
                certificates: List::new(span(&raw), count),
            };
            let (bytes, own) = check(value, &raw)?;
            prefixed(&bytes, 3)?;
            assert_eq!(own.certificates.count, count);
            let wire = handshake(11, &bytes)?;
            let (_, independent) =
                tls_parser::parse_tls_message_handshake(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsMessage::Handshake(tls_parser::TlsMessageHandshake::Certificate(
                other,
            )) = independent
            else {
                return Err(Error::Value);
            };
            let ours: Vec<_> = own
                .certificates
                .items(&bytes)
                .filter_map(|entry| entry.certificate.of(&bytes))
                .collect();
            let theirs: Vec<_> = other.cert_chain.iter().map(|entry| entry.data).collect();
            assert_eq!(ours, theirs);
            let entry = CertificateEntry13 {
                certificate: span(&source),
                extensions: Extensions::EMPTY,
            };
            check(entry, &source)?;
            let raw = list(&vec![entry; count], &source)?;
            let mut pool = raw.clone();
            let context = put(&mut pool, &[0x51; 4]);
            let cert = Certificate13 {
                request_context: context,
                certificates: List::new(span(&raw), count),
            };
            let (bytes, own) = check(cert, &pool)?;
            let chain_at = 1 + own.request_context.len();
            prefixed(&bytes[chain_at..], 3)?;
            assert_eq!(own.certificates.count, count);
            let shown = own
                .certificates
                .items(&bytes)
                .filter(|entry| entry.certificate.of(&bytes) == Some(&source[..]))
                .count();
            assert_eq!(shown, count);
        }
        assert_eq!(
            one::<Certificate12>(&[0, 0, 3, 0, 0, 0]).err(),
            Some(Error::Length)
        );
        assert!(one::<Certificate13>(&[0, 0, 0, 3, 0, 0, 1]).is_err());
        Ok(())
    }

    #[test]
    fn signatures_finished_hashes_and_tickets_roundtrip() -> Result<(), Error> {
        for length in [1, 12, 32, 48, 64] {
            let source = vec![0x6b; length];
            let bytes_span = span(&source);
            check(
                CertificateVerify {
                    algorithm: 0x0804,
                    signature: bytes_span,
                },
                &source,
            )?;
            let (body, own) = check(
                Finished {
                    verify_data: bytes_span,
                },
                &source,
            )?;
            let wire = handshake(20, &body)?;
            let (_, independent) =
                tls_parser::parse_tls_message_handshake(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsMessage::Handshake(tls_parser::TlsMessageHandshake::Finished(other)) =
                independent
            else {
                return Err(Error::Value);
            };
            assert_eq!(own.verify_data.of(&body), Some(other));
            check(MessageHash { hash: bytes_span }, &source)?;
            check(
                NewSessionTicket12 {
                    lifetime_hint: 86400,
                    ticket: bytes_span,
                },
                &source,
            )?;
            let ticket = NewSessionTicket13 {
                lifetime: 604_800,
                age_add: u32::MAX,
                nonce: bytes_span,
                ticket: bytes_span,
                extensions: Extensions::EMPTY,
            };
            check(ticket, &source)?;
            assert_eq!(
                emit(
                    &NewSessionTicket13 {
                        lifetime: 604_801,
                        ..ticket
                    },
                    &source
                )
                .err(),
                Some(Error::Value)
            );
            assert_eq!(
                emit(
                    &NewSessionTicket13 {
                        ticket: Span::EMPTY,
                        ..ticket
                    },
                    &source
                )
                .err(),
                Some(Error::Length)
            );
        }
        Ok(())
    }

    #[test]
    fn key_updates_roundtrip() -> Result<(), Error> {
        for request_update in [0, 1] {
            let (body, own) = check(KeyUpdate { request_update }, &[])?;
            let wire = handshake(24, &body)?;
            let (_, independent) =
                tls_parser::parse_tls_message_handshake(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsMessage::Handshake(tls_parser::TlsMessageHandshake::KeyUpdate(
                other,
            )) = independent
            else {
                return Err(Error::Value);
            };
            assert_eq!(own.request_update, other);
        }
        for request in 2..=255 {
            assert_eq!(one::<KeyUpdate>(&[request]).err(), Some(Error::Value));
        }
        assert_eq!(one::<KeyUpdate>(&[]).err(), Some(Error::Cut));
        Ok(())
    }

    #[test]
    fn key_exchange_bodies_preserve_parameters_and_signatures() -> Result<(), Error> {
        for length in [1, 7, 32] {
            let source = vec![0x41; length];
            let data = span(&source);
            let dh = ServerDhParameters {
                prime: data,
                generator: data,
                public_key: data,
            };
            let (bytes, own) = check(dh, &source)?;
            let (tail, other) = tls_parser::parse_dh_params(&bytes).map_err(|_| Error::Value)?;
            assert_eq!(tail, []);
            assert_eq!(own.prime.of(&bytes), Some(other.dh_p));
            assert_eq!(own.generator.of(&bytes), Some(other.dh_g));
            assert_eq!(own.public_key.of(&bytes), Some(other.dh_ys));
            let signed = CertificateVerify {
                algorithm: 0x0401,
                signature: data,
            };
            check(
                ServerDhKeyExchange {
                    parameters: dh,
                    signed,
                },
                &source,
            )?;
            check(ServerAnonymousDhKeyExchange { parameters: dh }, &source)?;
            let ecdh = ServerEcdhParameters {
                curve_type: 3,
                named_group: 0x001d,
                public_key: data,
            };
            check(ecdh, &source)?;
            check(
                ServerEcdhKeyExchange {
                    parameters: ecdh,
                    signed,
                },
                &source,
            )?;
            check(ServerAnonymousEcdhKeyExchange { parameters: ecdh }, &source)?;
            check(
                ClientRsaKeyExchange {
                    encrypted_premaster_secret: data,
                },
                &source,
            )?;
            check(ClientDhKeyExchange { public_key: data }, &source)?;
            check(ClientEcdhKeyExchange { public_key: data }, &source)?;
            check_psk_key_exchange(dh, ecdh, data, &source)?;
        }
        assert!(one::<ServerDhParameters>(&[0, 0]).is_err());
        assert_eq!(
            one::<ClientDhKeyExchange>(&[0, 0]).err(),
            Some(Error::Length)
        );
        assert_eq!(
            one::<ClientEcdhKeyExchange>(&[0]).err(),
            Some(Error::Length)
        );
        for curve_type in [0, 1, 2, 4, 255] {
            assert_eq!(
                one::<ServerEcdhParameters>(&[curve_type, 0, 29, 1, 4]).err(),
                Some(Error::Value)
            );
        }
        Ok(())
    }

    fn check_psk_key_exchange(
        dh: ServerDhParameters,
        ecdh: ServerEcdhParameters,
        data: Span,
        source: &[u8],
    ) -> Result<(), Error> {
        check(
            ServerPskKeyExchange {
                identity_hint: data,
            },
            source,
        )?;
        check(
            ServerDhePskKeyExchange {
                identity_hint: data,
                parameters: dh,
            },
            source,
        )?;
        check(
            ServerEcdhePskKeyExchange {
                identity_hint: data,
                parameters: ecdh,
            },
            source,
        )?;
        check(ClientPskKeyExchange { identity: data }, source)?;
        check(
            ClientDhePskKeyExchange {
                identity: data,
                public_key: data,
            },
            source,
        )?;
        check(
            ClientRsaPskKeyExchange {
                identity: data,
                encrypted_premaster_secret: data,
            },
            source,
        )?;
        check(
            ClientEcdhePskKeyExchange {
                identity: data,
                public_key: data,
            },
            source,
        )?;
        Ok(())
    }

    #[test]
    fn certificate_requests_keep_types_algorithms_and_authorities() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![1, 2, 64];
            let types = Span {
                start: 0,
                end: count,
            };
            let algorithms = put(&mut source, &[4, 1, 8, 4]);
            let name = put(&mut source, &[0x30, 0]);
            check(DistinguishedName { name }, &source)?;
            let authority_data = list(&vec![DistinguishedName { name }; count], &source)?;
            let authorities = put(&mut source, &authority_data);
            let request = CertificateRequest12 {
                certificate_types: List::new(types, count),
                signature_algorithms: List::new(algorithms, 2),
                authorities: List::new(authorities, count),
            };
            let (bytes, own) = check(request, &source)?;
            let (tail, independent) = tls_parser::parse_tls_handshake_certificaterequest(&bytes)
                .map_err(|_| Error::Value)?;
            assert_eq!(tail, []);
            assert_eq!(
                own.certificate_types.span.of(&bytes),
                Some(independent.cert_types.as_slice())
            );
            let names: Vec<_> = own
                .authorities
                .items(&bytes)
                .filter_map(|name| name.name.of(&bytes))
                .collect();
            assert_eq!(names, independent.unparsed_ca);
            assert_eq!(usize::from(bytes[0]), own.certificate_types.count);
            let signature_at = 1 + own.certificate_types.count;
            assert_eq!(
                number(&bytes[signature_at..signature_at + 2])?,
                own.signature_algorithms.count * 2
            );
            let authority_at = signature_at + 2 + own.signature_algorithms.span.len();
            prefixed(&bytes[authority_at..], 2)?;
            let raw = extensions()?;
            let context = put(&mut source, &[1, 7, 9]);
            let entries = put(&mut source, &raw);
            let request = CertificateRequest13 {
                request_context: context,
                extensions: Extensions {
                    entries: List::new(entries, 2),
                },
            };
            check(request, &source)?;
            check(
                EncryptedExtensions {
                    extensions: request.extensions,
                },
                &source,
            )?;
        }
        assert_eq!(one::<CertificateRequest12>(&[0]).err(), Some(Error::Length));
        assert_eq!(
            one::<CertificateRequest12>(&[1, 1, 0, 1, 4]).err(),
            Some(Error::Length)
        );
        assert_eq!(
            one::<CertificateRequest13>(&[0, 0, 0]).err(),
            Some(Error::Length)
        );
        Ok(())
    }

    fn agree_extension(kind: u16, body: &[u8]) -> Result<(), Error> {
        use tls_parser::TlsExtension as Other;
        let wire = extension(kind, body)?;
        let (tail, other) = tls_parser::parse_tls_extension(&wire).map_err(|_| Error::Value)?;
        assert_eq!(tail, []);
        match &other {
            Other::Grease(tag, data) | Other::Unknown(tls_parser::TlsExtensionType(tag), data) => {
                assert_eq!(*tag, kind);
                assert_eq!(*data, body);
            }
            _ => assert_eq!(tls_parser::TlsExtensionType::from(&other).0, kind),
        }
        match other {
            Other::SNI(names) => {
                let own = one::<ServerNames>(body)?;
                let names_here = own
                    .names
                    .items(body)
                    .map(|name| {
                        let ServerName::HostName(name) = name;
                        Ok((
                            tls_parser::SNIType(0),
                            name.name.of(body).ok_or(Error::Length)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                assert_eq!(names_here, names);
            }
            Other::MaxFragmentLength(code) => {
                assert_eq!(one::<MaxFragmentLength>(body)?.code, code);
            }
            Other::StatusRequest(Some((status, request))) => {
                let own = one::<StatusRequest>(body)?;
                assert_eq!(body.first().copied(), Some(status.0));
                assert_eq!(body.get(1..).ok_or(Error::Length)?, request);
                assert!(matches!(own, StatusRequest::Ocsp(_)));
            }
            Other::EllipticCurves(groups) => {
                let own = one::<Algorithms>(body)?;
                let ours: Vec<_> = own.algorithms.items(body).collect();
                let theirs: Vec<_> = groups.iter().map(|group| group.0).collect();
                assert_eq!(ours, theirs);
            }
            Other::SignatureAlgorithms(algorithms) => {
                let own = one::<Algorithms>(body)?;
                assert_eq!(own.algorithms.items(body).collect::<Vec<_>>(), algorithms);
            }
            Other::EcPointFormats(formats) => {
                assert_eq!(
                    one::<PointFormats>(body)?.formats.span.of(body),
                    Some(formats)
                );
            }
            Other::ALPN(protocols) => {
                let own = one::<ProtocolNames>(body)?;
                let ours: Vec<_> = own
                    .protocols
                    .items(body)
                    .filter_map(|name| name.name.of(body))
                    .collect();
                assert_eq!(ours, protocols);
            }
            Other::RecordSizeLimit(limit) => {
                assert_eq!(one::<RecordSizeLimit>(body)?.limit.get(), limit);
            }
            Other::Heartbeat(mode) => assert_eq!(one::<HeartbeatMode>(body)?.mode, mode),
            remaining => agree_other_extension(remaining, body)?,
        }
        Ok(())
    }

    fn agree_other_extension(
        other: tls_parser::TlsExtension<'_>,
        body: &[u8],
    ) -> Result<(), Error> {
        use tls_parser::TlsExtension as Other;

        match other {
            Other::SessionTicket(ticket) => {
                assert_eq!(one::<SessionTicket>(body)?.ticket.of(body), Some(ticket));
            }
            Other::KeyShare(data) | Other::PreSharedKey(data) => assert_eq!(data, body),
            Other::EarlyData(Some(limit)) => {
                assert_eq!(
                    one::<EarlyDataLimit>(body)?.max_early_data_size.get(),
                    limit
                );
            }
            Other::SupportedVersions(versions) if body.len() == 2 => {
                let own = one::<SelectedVersion>(body)?;
                assert_eq!(
                    versions.iter().map(|v| v.0).collect::<Vec<_>>(),
                    [own.version.get()]
                );
            }
            Other::SupportedVersions(versions) => {
                let own = one::<SupportedVersions>(body)?;
                assert_eq!(
                    own.versions.items(body).collect::<Vec<_>>(),
                    versions.iter().map(|v| v.0).collect::<Vec<_>>()
                );
            }
            Other::PskExchangeModes(modes) => {
                let own = one::<PskModes>(body)?;
                assert_eq!(own.modes.items(body).collect::<Vec<_>>(), modes);
            }
            Other::RenegotiationInfo(data) => {
                assert_eq!(
                    one::<RenegotiationInfo>(body)?
                        .renegotiated_connection
                        .of(body),
                    Some(data)
                );
            }
            Other::Padding(data) => {
                assert_eq!(one::<Padding>(body)?.zeros.span.of(body), Some(data));
            }
            Other::EncryptThenMac
            | Other::ExtendedMasterSecret
            | Other::PostHandshakeAuth
            | Other::EarlyData(None)
            | Other::StatusRequest(None)
            | Other::SignedCertificateTimestamp(None) => {
                assert_eq!(body, []);
            }
            _ => {}
        }
        Ok(())
    }

    #[test]
    fn name_ticket_and_cookie_extensions_roundtrip() -> Result<(), Error> {
        for length in [1_u8, 7, 17] {
            let mut source = vec![b'a'; usize::from(length)];
            let name = span(&source);
            let host = ServerName::HostName(HostName { name });
            check(HostName { name }, &source)?;
            check(host, &source)?;
            let raw = list(&[host], &source)?;
            let names = put(&mut source, &raw);
            let (body, _) = check(
                ServerNames {
                    names: List::new(names, 1),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(0, &body)?;
            let protocol = ProtocolName { name };
            check(protocol, &source)?;
            let raw = list(&[protocol, protocol], &source)?;
            let protocols = put(&mut source, &raw);
            let (body, _) = check(
                ProtocolNames {
                    protocols: List::new(protocols, 2),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(16, &body)?;
            let raw = list(&[protocol], &source)?;
            let protocols = put(&mut source, &raw);
            let (body, _) = check(
                SelectedProtocol {
                    protocols: List::new(protocols, 1),
                },
                &source,
            )?;
            agree_extension(16, &body)?;
            let (body, _) = check(SessionTicket { ticket: name }, &source)?;
            agree_extension(35, &body)?;
            let (body, _) = check(
                RenegotiationInfo {
                    renegotiated_connection: name,
                },
                &source,
            )?;
            agree_extension(0xff01, &body)?;
            check(Cookie { cookie: name }, &source)?;
            check(
                SelectedCertificateType {
                    certificate_type: length,
                },
                &[],
            )?;
        }
        Ok(())
    }

    #[test]
    fn algorithm_format_and_limit_extensions_roundtrip() -> Result<(), Error> {
        let raw = [0, 23, 0, 29, 0xaa, 0xaa];
        let (body, _) = check(
            Algorithms {
                algorithms: List::new(span(&raw), 3),
            },
            &raw,
        )?;
        prefixed(&body, 2)?;
        for kind in [10, 13, 34, 50] {
            agree_extension(kind, &body)?;
        }
        let raw = [0, 1, 2];
        let (body, _) = check(
            PointFormats {
                formats: List::new(span(&raw), 3),
            },
            &raw,
        )?;
        prefixed(&body, 1)?;
        agree_extension(11, &body)?;
        let (body, _) = check(
            CertificateTypes {
                types: List::new(span(&raw), 3),
            },
            &raw,
        )?;
        for kind in [19, 20] {
            agree_extension(kind, &body)?;
        }
        for code in 1..=4 {
            let (body, _) = check(MaxFragmentLength { code }, &[])?;
            agree_extension(1, &body)?;
        }
        for mode in [1, 2] {
            let (body, _) = check(HeartbeatMode { mode }, &[])?;
            agree_extension(15, &body)?;
        }
        for limit in [64, 1024, 16384, 16385, 65535] {
            let (body, _) = check(
                RecordSizeLimit {
                    limit: U16::new(limit),
                },
                &[],
            )?;
            agree_extension(28, &body)?;
        }
        for kind in [2, 4, 18, 22, 23, 42, 49, 13172] {
            agree_extension(kind, &[])?;
        }
        Ok(())
    }

    #[test]
    fn version_mode_and_key_share_vectors_roundtrip() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![3, 4, 3, 3, 0x7a, 0x7a];
            let versions = Span {
                start: 0,
                end: count * 2,
            };
            let (body, _) = check(
                SupportedVersions {
                    versions: List::new(versions, count),
                },
                &source,
            )?;
            prefixed(&body, 1)?;
            agree_extension(43, &body)?;
            let (body, _) = check(
                SelectedVersion {
                    version: U16::new(0x0304),
                },
                &[],
            )?;
            agree_extension(43, &body)?;
            let modes = put(&mut source, &[0, 1, 0x7a]);
            let (body, _) = check(
                PskModes {
                    modes: List::new(modes, 3),
                },
                &source,
            )?;
            prefixed(&body, 1)?;
            agree_extension(45, &body)?;
            let data = put(&mut source, &[4; 32]);
            let share = KeyShare {
                group: 29,
                key_exchange: data,
            };
            let (body, _) = check(share, &source)?;
            agree_extension(51, &body)?;
            let raw = list(&[share], &source)?;
            let shares = put(&mut source, &raw);
            let (body, _) = check(
                KeyShares {
                    shares: List::new(shares, 1),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(51, &body)?;
            check(
                KeyShares {
                    shares: List::EMPTY,
                },
                &[],
            )?;
            check(
                RetryKeyShare {
                    selected_group: U16::new(29),
                },
                &[],
            )?;
        }
        Ok(())
    }

    #[test]
    fn psk_vectors_keep_their_pairing() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![4; 32];
            let data = span(&source);
            let identity = PskIdentity {
                identity: data,
                obfuscated_ticket_age: u32::MAX,
            };
            check(identity, &source)?;
            let raw = list(&vec![identity; count], &source)?;
            let identities = put(&mut source, &raw);
            let binder = PskBinder { binder: data };
            check(binder, &source)?;
            let raw = list(&vec![binder; count], &source)?;
            let binders = put(&mut source, &raw);
            let psks = OfferedPsks {
                identities: List::new(identities, count),
                binders: List::new(binders, count),
            };
            let (body, own) = check(psks, &source)?;
            assert_eq!(own.identities.count, own.binders.count);
            let after_identities = 2 + number(&body[..2])?;
            prefixed(&body[after_identities..], 2)?;
            agree_extension(41, &body)?;
            assert_eq!(
                emit(
                    &OfferedPsks {
                        binders: List::EMPTY,
                        ..psks
                    },
                    &source
                )
                .err(),
                Some(Error::Count)
            );
            check(
                SelectedPsk {
                    identity: U16::new(u16::try_from(count - 1).map_err(|_| Error::Length)?),
                },
                &[],
            )?;
            let (body, _) = check(
                EarlyDataLimit {
                    max_early_data_size: U32::new(
                        u32::try_from(count).map_err(|_| Error::Length)? * 1024,
                    ),
                },
                &[],
            )?;
            agree_extension(42, &body)?;
        }
        Ok(())
    }

    #[test]
    fn certificate_extension_lists_preserve_names_and_filters() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![0x30, 0];
            let data = span(&source);
            let name = DistinguishedName { name: data };
            let raw = list(&vec![name; count], &source)?;
            let authorities = put(&mut source, &raw);
            let (body, _) = check(
                CertificateAuthorities {
                    authorities: List::new(authorities, count),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(47, &body)?;
            let hash_byte = u8::try_from(count).map_err(|_| Error::Length)?;
            for authority in [
                TrustedAuthority::PreAgreed(EmptyExtension),
                TrustedAuthority::KeyHash([hash_byte; 20]),
                TrustedAuthority::Name(name),
                TrustedAuthority::CertificateHash([hash_byte; 20]),
            ] {
                check(authority, &source)?;
                let raw = list(&vec![authority; count], &source)?;
                let entries = put(&mut source, &raw);
                let (body, _) = check(
                    TrustedAuthorities {
                        authorities: List::new(entries, count),
                    },
                    &source,
                )?;
                prefixed(&body, 2)?;
                agree_extension(3, &body)?;
            }
            let oid = put(&mut source, &[0x55, 0x1d, 0x25]);
            let filter = OidFilter { oid, values: data };
            check(filter, &source)?;
            let raw = list(&vec![filter; count], &source)?;
            let filters = put(&mut source, &raw);
            let (body, _) = check(
                OidFilters {
                    filters: List::new(filters, count),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            let wire = extension(48, &body)?;
            let (_, independent) =
                tls_parser::parse_tls_extension(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsExtension::OidFilters(independent) = independent else {
                return Err(Error::Value);
            };
            let own = one::<OidFilters>(&body)?;
            let ours: Vec<_> = own
                .filters
                .items(&body)
                .map(|filter| (filter.oid.of(&body), filter.values.of(&body)))
                .collect();
            let theirs: Vec<_> = independent
                .iter()
                .map(|filter| (Some(filter.cert_ext_oid), Some(filter.cert_ext_val)))
                .collect();
            assert_eq!(ours, theirs);
        }
        assert_eq!(
            one::<TrustedAuthority>(&[4]).err(),
            Some(Error::Shape(Flaw::Tag))
        );
        Ok(())
    }

    #[test]
    fn status_extensions_preserve_requests_and_responses() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![0x30, 0];
            let data = span(&source);
            let responder = ResponderId { id: data };
            check(responder, &source)?;
            let raw = list(&vec![responder; count], &source)?;
            let responders = put(&mut source, &raw);
            let request = OcspRequest {
                responders: List::new(responders, count),
                request_extensions: data,
            };
            check(request, &source)?;
            let (body, _) = check(StatusRequest::Ocsp(request), &source)?;
            agree_extension(5, &body)?;
            let (_, other) = check(StatusRequest::Other(9, data), &source)?;
            assert!(matches!(other, StatusRequest::Other(9, _)));
            let request_body = emit(&request, &source)?;
            let request_data = put(&mut source, &request_body);
            let item = StatusRequestItem {
                status_type: 2,
                request: request_data,
            };
            check(item, &source)?;
            let raw = list(&vec![item; count], &source)?;
            let requests = put(&mut source, &raw);
            let (body, _) = check(
                StatusRequests {
                    requests: List::new(requests, count),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(17, &body)?;
            let response = OcspResponse { response: data };
            check(response, &source)?;
            let (body, own) = check(CertificateStatus::Ocsp(response), &source)?;
            let (_, other) = tls_parser::parse_tls_handshake_certificatestatus(&body)
                .map_err(|_| Error::Value)?;
            let CertificateStatus::Ocsp(own) = own else {
                return Err(Error::Value);
            };
            assert_eq!(own.response.of(&body), Some(other.blob));
            let optional = OptionalOcspResponse { response: data };
            check(optional, &source)?;
            let raw = list(
                &[
                    optional,
                    OptionalOcspResponse {
                        response: Span::EMPTY,
                    },
                ],
                &source,
            )?;
            let responses = put(&mut source, &raw);
            let multiple = MultipleOcspResponses {
                responses: List::new(responses, 2),
            };
            check(multiple, &source)?;
            check(CertificateStatus::OcspMulti(multiple), &source)?;
        }
        Ok(())
    }

    #[test]
    fn timestamp_compression_and_delegation_fields_roundtrip() -> Result<(), Error> {
        for length in [1_u8, 7, 31] {
            let mut source = vec![0x53; usize::from(length)];
            let data = span(&source);
            let signed = CertificateVerify {
                algorithm: 0x0403,
                signature: data,
            };
            let timestamp = SignedCertificateTimestamp {
                version: 0,
                log_id: [length; 32],
                timestamp: u64::MAX,
                extensions: Span::EMPTY,
                signed,
            };
            let (body, _) = check(timestamp, &source)?;
            let data = put(&mut source, &body);
            let timestamp = EncodedTimestamp { timestamp: data };
            check(timestamp, &source)?;
            let raw = list(&[timestamp, timestamp], &source)?;
            let timestamps = put(&mut source, &raw);
            let (body, _) = check(
                SignedCertificateTimestamps {
                    timestamps: List::new(timestamps, 2),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            let wire = extension(18, &body)?;
            let (_, other) = tls_parser::parse_tls_extension(&wire).map_err(|_| Error::Value)?;
            let tls_parser::TlsExtension::SignedCertificateTimestamp(Some(other)) = other else {
                return Err(Error::Value);
            };
            let own = one::<SignedCertificateTimestamps>(&body)?;
            assert_eq!(own.timestamps.span.of(&body), Some(other));
            let algorithms = put(&mut source, &[0, 1, 0, 2, 0, 3]);
            let (body, _) = check(
                CertificateCompressionAlgorithms {
                    algorithms: List::new(algorithms, 3),
                },
                &source,
            )?;
            prefixed(&body, 1)?;
            agree_extension(27, &body)?;
            let compressed = CompressedCertificate {
                algorithm: 2,
                uncompressed_length: 1000,
                compressed: data,
            };
            let (body, own) = check(compressed, &source)?;
            prefixed(&body[5..], 3)?;
            assert_eq!(number(&body[2..5])?, own.uncompressed_length as usize);
            let credential = DelegatedCredential {
                valid_time: 604_800,
                certificate_verify_algorithm: 0x0403,
                subject_public_key_info: data,
                algorithm: 0x0804,
                signature: data,
            };
            let (body, _) = check(credential, &source)?;
            agree_extension(34, &body)?;
        }
        Ok(())
    }

    #[test]
    fn ech_bodies_preserve_their_ordered_data() -> Result<(), Error> {
        for length in [1_u8, 7, 32] {
            let mut source = vec![0x5c; usize::from(length)];
            let data = span(&source);
            let outer = EchOuter {
                kdf_id: 1,
                aead_id: 1,
                config_id: length,
                encapsulated_key: data,
                payload: data,
            };
            check(outer, &source)?;
            let (body, _) = check(EncryptedClientHello::Outer(outer), &source)?;
            agree_extension(0xfe0d, &body)?;
            check(EncryptedClientHello::Inner(EmptyExtension), &[])?;
            check(
                EchConfirmation {
                    confirmation: [length; 8],
                },
                &[],
            )?;
            let config = EchConfig {
                version: 0xfe0d,
                contents: data,
            };
            check(config, &source)?;
            let raw = list(&[config, config], &source)?;
            let configs = put(&mut source, &raw);
            let (body, _) = check(
                EchRetryConfigs {
                    configs: List::new(configs, 2),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            let kinds = put(&mut source, &[0, 10, 0, 51]);
            let (body, _) = check(
                EchOuterExtensions {
                    types: List::new(kinds, 2),
                },
                &source,
            )?;
            prefixed(&body, 1)?;
            agree_extension(0xfd00, &body)?;
        }
        Ok(())
    }

    #[test]
    fn url_and_supplemental_bodies_preserve_their_ordered_data() -> Result<(), Error> {
        for length in [1_u8, 7, 32] {
            let mut source = vec![0x5c; usize::from(length)];
            let data = span(&source);
            let url = put(&mut source, b"https://example.test/chain");
            let entry = UrlAndHash {
                url,
                padding: 1,
                sha1_hash: [length; 20],
            };
            check(entry, &source)?;
            let raw = list(&[entry], &source)?;
            let urls = put(&mut source, &raw);
            for chain_type in [0, 1] {
                let (body, _) = check(
                    CertificateUrl {
                        chain_type,
                        urls: List::new(urls, 1),
                    },
                    &source,
                )?;
                prefixed(&body[1..], 2)?;
            }
            let supplemental = SupplementalDataEntry { data_type: 0, data };
            check(supplemental, &source)?;
            let raw = list(&[supplemental, supplemental], &source)?;
            let entries = put(&mut source, &raw);
            let (body, _) = check(
                SupplementalData {
                    entries: List::new(entries, 2),
                },
                &source,
            )?;
            prefixed(&body, 3)?;
        }
        Ok(())
    }

    #[test]
    fn padding_contains_only_zero_bytes() -> Result<(), Error> {
        check(PaddingByte { zero: 0 }, &[])?;
        for length in [0, 1, 7, 256] {
            let raw = vec![0; length];
            let (body, _) = check(
                Padding {
                    zeros: List::new(span(&raw), length),
                },
                &raw,
            )?;
            agree_extension(21, &body)?;
        }
        for value in 1..=255 {
            assert_eq!(one::<PaddingByte>(&[value]).err(), Some(Error::Value));
            assert_eq!(one::<Padding>(&[0, value, 0]).err(), Some(Error::Value));
        }
        Ok(())
    }

    #[test]
    fn srtp_profile_lengths_and_mki_are_independent() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![0, 1, 0, 2, 0, 5];
            let profiles = Span {
                start: 0,
                end: count * 2,
            };
            let mki = put(&mut source, &[0x53; 7]);
            let (body, own) = check(
                UseSrtp {
                    profiles: List::new(profiles, count),
                    mki,
                },
                &source,
            )?;
            assert_eq!(number(&body[..2])?, own.profiles.count * 2);
            prefixed(&body[2 + own.profiles.span.len()..], 1)?;
            agree_extension(14, &body)?;
        }
        Ok(())
    }

    #[test]
    fn nonempty_vectors_reject_zero_lengths() {
        let length = Some(Error::Length);
        assert_eq!(one::<Algorithms>(&[0, 0]).err(), length);
        assert_eq!(one::<SupportedVersions>(&[0]).err(), length);
        assert_eq!(one::<PointFormats>(&[0]).err(), length);
        assert_eq!(one::<PskModes>(&[0]).err(), length);
        assert_eq!(one::<CertificateTypes>(&[0]).err(), length);
        assert_eq!(one::<CertificateCompressionAlgorithms>(&[0]).err(), length);
        assert_eq!(one::<ProtocolNames>(&[0, 0]).err(), length);
        assert_eq!(one::<SelectedProtocol>(&[0, 0]).err(), length);
        assert_eq!(one::<ProtocolName>(&[0]).err(), length);
        assert_eq!(one::<HostName>(&[0, 0]).err(), length);
        assert_eq!(one::<Cookie>(&[0, 0]).err(), length);
        assert_eq!(one::<KeyShare>(&[0, 29, 0, 0]).err(), length);
        assert_eq!(one::<PskIdentity>(&[0, 0, 0, 0, 0, 0]).err(), length);
        assert_eq!(one::<PskBinder>(&[0]).err(), length);
        assert_eq!(one::<CertificateAuthorities>(&[0, 0]).err(), length);
        assert_eq!(one::<DistinguishedName>(&[0, 0]).err(), length);
        assert_eq!(one::<OidFilter>(&[0, 0, 0]).err(), length);
        assert_eq!(one::<ResponderId>(&[0, 0]).err(), length);
        assert_eq!(one::<OcspResponse>(&[0, 0, 0]).err(), length);
        assert_eq!(one::<StatusRequests>(&[0, 0]).err(), length);
        assert_eq!(one::<SignedCertificateTimestamps>(&[0, 0]).err(), length);
        assert_eq!(one::<EncodedTimestamp>(&[0, 0]).err(), length);
        assert_eq!(one::<EchRetryConfigs>(&[0, 0]).err(), length);
        assert_eq!(one::<EchOuterExtensions>(&[0]).err(), length);
        assert_eq!(one::<SupplementalData>(&[0, 0, 0]).err(), length);
        assert_eq!(one::<MultipleOcspResponses>(&[0, 0, 0]).err(), length);
    }

    #[test]
    fn two_byte_lists_cannot_have_odd_lengths() {
        for length in [1, 3, 7, 253, 255] {
            let mut raw = vec![0; usize::from(length) + 1];
            raw[0] = length;
            assert_eq!(one::<SupportedVersions>(&raw).err(), Some(Error::Length));
            assert_eq!(
                one::<CertificateCompressionAlgorithms>(&raw).err(),
                Some(Error::Length)
            );
            assert_eq!(one::<EchOuterExtensions>(&raw).err(), Some(Error::Length));
            raw.insert(0, 0);
            assert_eq!(one::<Algorithms>(&raw).err(), Some(Error::Length));
            assert_eq!(one::<UseSrtp>(&raw).err(), Some(Error::Length));
        }
    }

    #[test]
    fn selected_protocol_and_server_name_lists_have_one_entry() -> Result<(), Error> {
        let raw = list(
            &[ProtocolName {
                name: Span { start: 0, end: 1 },
            }; 2],
            b"a",
        )?;
        assert_eq!(
            emit(
                &SelectedProtocol {
                    protocols: List::new(span(&raw), 2)
                },
                &raw
            )
            .err(),
            Some(Error::Count)
        );
        let raw = list(
            &[ServerName::HostName(HostName {
                name: Span { start: 0, end: 1 },
            }); 2],
            b"a",
        )?;
        assert_eq!(
            emit(
                &ServerNames {
                    names: List::new(span(&raw), 2)
                },
                &raw
            )
            .err(),
            Some(Error::Count)
        );
        let mut wire = vec![0, 8];
        wire.extend(&raw);
        assert_eq!(one::<ServerNames>(&wire).err(), Some(Error::Count));
        Ok(())
    }

    #[test]
    fn fixed_extension_values_reject_reserved_discriminants() {
        for code in [0, 5, 255] {
            assert_eq!(one::<MaxFragmentLength>(&[code]).err(), Some(Error::Value));
        }
        for mode in [0, 3, 255] {
            assert_eq!(one::<HeartbeatMode>(&[mode]).err(), Some(Error::Value));
        }
        for limit in 0u16..64 {
            assert_eq!(
                one::<RecordSizeLimit>(&limit.to_be_bytes()).err(),
                Some(Error::Value)
            );
        }
        for kind in [2, 3, 255] {
            assert_eq!(
                one::<EncryptedClientHello>(&[kind]).err(),
                Some(Error::Shape(Flaw::Tag))
            );
        }
        for version in [0x0301u16, 0x0302, 0x0303, 0x7f1c] {
            assert_eq!(
                one::<SelectedVersion>(&version.to_be_bytes()).err(),
                Some(Error::Version)
            );
        }
    }

    #[test]
    fn framed_values_cannot_end_inside_their_length_or_payload() -> Result<(), Error> {
        let body = [0x31; 19];
        let handshake = handshake(20, &body)?;
        let extension = extension(0xaaaa, &body)?;
        let certificate = emit(
            &Certificate12 {
                certificates: List::new(Span { start: 0, end: 4 }, 1),
            },
            &[0, 0, 1, 0x30],
        )?;
        for cut in 0..handshake.len() {
            assert_eq!(
                <Handshake<'_> as fictionet_pz::Read>::read(&handshake[..cut]),
                Err(CUT)
            );
        }
        for cut in 0..extension.len() {
            assert_eq!(one::<Extension>(&extension[..cut]).err(), Some(Error::Cut));
        }
        for cut in 0..certificate.len() {
            assert_eq!(
                one::<Certificate12>(&certificate[..cut]).err(),
                Some(Error::Cut)
            );
        }
        let mut malformed = vec![0, 4, 0, 0, 0, 1];
        assert_eq!(one::<Extensions>(&malformed).err(), Some(Error::Cut));
        malformed[1] = 3;
        assert_eq!(one::<Extensions>(&malformed).err(), Some(Error::Cut));
        Ok(())
    }

    /// Whether writing `value`, whose spans are into no bytes, is refused.
    fn refused<T: Wire>(value: &T) -> bool {
        write(value, &[], &mut [0; 64]).is_err()
    }

    #[test]
    fn lengths_that_do_not_fit_their_prefix_are_refused() {
        let source = [0x53; 4];
        let compressed = CompressedCertificate {
            algorithm: 2,
            uncompressed_length: 0x100_0000,
            compressed: span(&source),
        };
        assert_eq!(
            emit(&compressed, &source).err(),
            Some(Error::Shape(Flaw::Size))
        );
    }

    #[test]
    fn invalid_payload_handles_and_counts_are_refused() {
        for payload in [
            Span { start: 1, end: 0 },
            Span {
                start: 0,
                end: usize::MAX,
            },
            Span {
                start: usize::MAX,
                end: usize::MAX,
            },
        ] {
            assert!(
                Extension::emitter(
                    &Extension {
                        kind: 43,
                        data: payload
                    },
                    &[]
                )
                .is_err()
            );
            assert!(
                Certificate12::emitter(
                    &Certificate12 {
                        certificates: List::new(payload, 1)
                    },
                    &[]
                )
                .is_err()
            );
            assert!(
                Extensions::emitter(
                    &Extensions {
                        entries: List::new(payload, 1)
                    },
                    &[]
                )
                .is_err()
            );
        }
        assert_eq!(
            emit(
                &Extensions {
                    entries: List::new(span(&[0, 0, 0, 0]), 2)
                },
                &[0, 0, 0, 0]
            )
            .err(),
            Some(Error::Shape(Flaw::Size))
        );
        assert_eq!(
            emit(
                &Certificate12 {
                    certificates: List::new(span(&[0, 0, 1, 0x30]), 2),
                },
                &[0, 0, 1, 0x30]
            )
            .err(),
            Some(Error::Shape(Flaw::Size))
        );
    }

    #[test]
    fn only_application_data_records_can_have_empty_fragments() {
        for content_type in 20..=24 {
            let record = PlaintextRecord {
                content_type,
                legacy_version: 0x0303,
                fragment: &[],
            };
            assert_eq!(record.header().is_ok(), content_type == 23);
            assert_eq!(
                <PlaintextRecord<'_> as fictionet_pz::Read>::read(&[content_type, 3, 3, 0, 0])
                    .is_ok(),
                content_type == 23
            );
        }
    }

    #[test]
    fn psk_binders_are_at_least_the_smallest_hash_length() {
        for length in 0u8..=64 {
            let mut bytes = vec![length];
            bytes.extend(vec![0x53; usize::from(length)]);
            assert_eq!(one::<PskBinder>(&bytes).is_ok(), length >= 32);
        }
    }

    #[test]
    fn certificate_url_padding_is_fixed_and_pkipath_has_one_url() -> Result<(), Error> {
        let url = b"https://example.test/chain";
        let entry = UrlAndHash {
            url: span(url),
            padding: 1,
            sha1_hash: [0x53; 20],
        };
        for padding in [0, 2, 255] {
            assert_eq!(
                emit(&UrlAndHash { padding, ..entry }, url).err(),
                Some(Error::Value)
            );
        }
        let raw = list(&[entry, entry], url)?;
        assert_eq!(
            emit(
                &CertificateUrl {
                    chain_type: 1,
                    urls: List::new(span(&raw), 2)
                },
                &raw
            )
            .err(),
            Some(Error::Count)
        );
        check(
            CertificateUrl {
                chain_type: 0,
                urls: List::new(span(&raw), 2),
            },
            &raw,
        )?;
        Ok(())
    }

    #[test]
    fn retry_detection_distinguishes_every_single_bit_change() -> Result<(), Error> {
        let random = [
            0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65,
            0xb8, 0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2,
            0xc8, 0xa8, 0x33, 0x9c,
        ];
        let versions = extension(43, &[0x03, 0x04])?;
        let hello = ServerHello13 {
            legacy_version: 0x0303,
            random,
            legacy_session_id_echo: Span::EMPTY,
            cipher_suite: 0x1301,
            legacy_compression_method: 0,
            extensions: Extensions {
                entries: List::new(span(&versions), 1),
            },
        };
        let (_, decoded) = check(hello, &versions)?;
        assert!(decoded.is_retry());
        let mut empty = emit(&hello, &versions)?;
        let cut = empty.len() - versions.len();
        empty.truncate(cut);
        let length = empty.len() - 2;
        empty[length..].copy_from_slice(&[0, 0]);
        assert_eq!(one::<ServerHello13>(&empty), Err(Error::Length));
        for byte in 0..32 {
            for bit in 0..8 {
                let mut changed = hello;
                changed.random[byte] ^= 1 << bit;
                assert!(!changed.is_retry());
            }
        }
        Ok(())
    }

    #[test]
    fn plaintext_receivers_ignore_the_legacy_record_version() -> Result<(), Error> {
        let wire = [22, 0x7f, 0xff, 0, 1, 1];
        assert_eq!(one::<RecordHeader>(&wire[..5])?.legacy_version, 0x7fff);
        let (record, _) = <PlaintextRecord<'_> as fictionet_pz::Read>::read(&wire)?;
        assert_eq!(record.legacy_version, 0x7fff);
        Ok(())
    }
}

//! TLS record, handshake, and extension wire layouts.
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
//! Read a record header before its fragment, and a handshake envelope
//! before its body. Body codecs are selected using the negotiated version
//! and key exchange, which are not repeated in those bodies. Step a body
//! parser on only its envelope's bytes, then call `end`. Lengths and payload
//! spans count from the start of the outermost layout. Certificate encodings,
//! signatures, key material and unrecognized extensions remain spans;
//! extensions and certificate entries stay in their original order.
//!
//! These are wire codecs. Negotiation, certificate validation, transcript
//! hashes, signature verification, encryption and reassembly belong to the
//! engine. Every declared layout and the certificate list parser supports
//! the codec packet view.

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
    /// The input is truncated, a span is invalid, or a value is too large.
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

/// The three byte unsigned integer used for TLS handshake lengths.
pub struct Uint24;

impl<'a> Layout<'a> for Uint24 {
    type Value = u32;
    type Error = Flaw;
    type Parser = Uint<3, Be, u32>;
    type Emitter = PutUint<3, Be>;
    const EMPTY: u32 = 0;

    fn parser() -> Self::Parser {
        Uint::new()
    }

    fn emitter(value: &u32, _: &'a [u8]) -> Result<Self::Emitter, Flaw> {
        if *value > 0xff_ffff {
            return Err(Flaw::Long);
        }
        Ok(PutUint::new(u64::from(*value)))
    }

    fn size(_: &u32) -> usize {
        3
    }

    fn shifted(value: u32, _: usize) -> Result<u32, Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &u32, name: Name, at: usize, _: &[u8], view: &mut V) {
        view.field(name, span_at(at, 3), Value::Number(u128::from(*value)));
    }
}

/// A TLS list with a three byte byte length. Only positions and an entry
/// count are retained, regardless of the size of the list.
pub struct List24<T, P = <ListOf<T> as Layout<'static>>::Parser> {
    length: <Uint24 as Layout<'static>>::Parser,
    entries: P,
    left: Option<usize>,
    started: bool,
    done: bool,
    out: Option<Result<Fed<List<T>>, Error>>,
}

impl<T: Layout<'static, Error = Error>> List24<T> {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.started = true;
        if let Some(left) = self.left {
            self.entries.byte(byte);
            if let Some(Err(error)) = self.entries.next() {
                return Err(error);
            }
            self.left = Some(left.checked_sub(1).ok_or(Error::Length)?);
        } else {
            self.length.byte(byte);
            match self.length.next() {
                Some(Ok(Fed::Last(length))) => {
                    self.left = Some(usize::try_from(length).map_err(|_| Error::Length)?);
                }
                Some(Err(error)) => return Err(Flaw::from(error).into()),
                _ => {}
            }
        }
        self.finish()
    }

    fn finish(&mut self) -> Result<(), Error> {
        if self.left == Some(0) {
            self.entries.end()?;
            let entries = match self.entries.next() {
                Some(Ok(Fed::Last(entries))) => entries,
                Some(Err(error)) => return Err(error),
                _ => return Err(Flaw::Cut.into()),
            };
            let entries = ListOf::<T>::shifted(entries, 3)?;
            self.out = Some(Ok(Fed::Last(entries)));
            self.done = true;
        }
        Ok(())
    }
}

impl<T: Layout<'static, Error = Error>> Bytewise for List24<T> {
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let Some(left) = self.left else {
            return 0;
        };
        let Some(bytes) = bytes.get(..bytes.len().min(left)) else {
            return 0;
        };
        let count = self.entries.run(bytes);
        if count != 0 {
            self.started = true;
            self.left = Some(left.saturating_sub(count));
            let result = match self.entries.next() {
                Some(Err(error)) => Err(error),
                _ => self.finish(),
            };
            if let Err(error) = result {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
        count
    }

    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }
}

impl<T: Layout<'static, Error = Error>> SM<u8> for List24<T> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl<T: Layout<'static, Error = Error>> Source<Result<Fed<List<T>>, Error>> for List24<T> {
    fn next(&mut self) -> Option<Result<Fed<List<T>>, Error>> {
        self.out.take()
    }
}

impl<T: Layout<'static, Error = Error>> Parse for List24<T> {
    type Out = List<T>;
    type Error = Error;

    fn end(&mut self) -> Result<(), Error> {
        if self.done || !self.started && self.left.is_none() {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }

    fn reset(&mut self) {
        *self = Self::parser();
    }

    fn show<V: View>(&self, found: &List<T>, place: Place<'_>, view: &mut V) {
        List24::<T>::show_fields(
            found,
            Name::Is("list"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}

impl<'a, T: Layout<'static, Error = Error>> Layout<'a> for List24<T> {
    type Value = List<T>;
    type Error = Error;
    type Parser = Self;
    type Emitter = Seq<PutUint<3, Be>, PutBytes<'a>>;
    const EMPTY: List<T> = List::EMPTY;

    fn parser() -> Self {
        Self {
            length: Uint24::parser(),
            entries: ListOf::<T>::parser(),
            left: None,
            started: false,
            done: false,
            out: None,
        }
    }

    fn emitter(value: &List<T>, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        let length = u32::try_from(value.span.len()).map_err(|_| Error::Length)?;
        Ok(Seq::new(
            Uint24::emitter(&length, bytes)?,
            ListOf::<T>::emitter(value, bytes)?,
        ))
    }

    fn size(value: &List<T>) -> usize {
        Self::wire_size(value)
    }

    fn shifted(value: List<T>, by: usize) -> Result<List<T>, Flaw> {
        ListOf::<T>::shifted(value, by)
    }

    fn show<V: View>(value: &List<T>, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl<T: Layout<'static, Error = Error>> List24<T> {
    const fn wire_size(value: &List<T>) -> usize {
        value.span.len().saturating_add(3)
    }
    fn show_fields<V: View>(value: &List<T>, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, 3),
            Value::Number(value.span.len() as u128),
        );
        ListOf::<T>::show(
            value,
            Name::Is("entries"),
            at.saturating_add(3),
            bytes,
            view,
        );
        view.close();
    }
}

layout! {
    /// A record header, including the TLS 1.2 ciphertext size ceiling.
    /// Plaintext is limited to 16384 bytes; TLS 1.3 ciphertext to 16640.
    pub struct RecordHeader else Error {
        /// Record content type as carried on the wire.
        content_type: u8 where (20..=24, else Error::Value),
        /// Legacy version field from the wire, ignored on receipt (RFC 8446 section 5.1).
        legacy_version: u16 be,
        /// Declared byte length of the following data.
        length: u16 be where (0..=18432, else Error::Length)
            where { length != 0 || content_type == 23, else Error::Length },
    }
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
}

/// The TLS 1.2 change and TLS 1.3 compatibility message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChangeCipherSpec {
    /// Compatibility marker, whose value must be one.
    pub value: u8,
}

mod change_cipher_spec {
    use super::{
        Be, Bytewise, ChangeCipherSpec, Error, Fed, Flaw, Layout, Name, Parse, Place, PutUint, SM,
        Source, Time, Value, View, span_at,
    };
    pub struct Parser {
        done: bool,
        out: Option<Result<Fed<ChangeCipherSpec>, Error>>,
    }

    impl Bytewise for Parser {
        fn full(&self) -> bool {
            self.done || self.out.is_some()
        }

        fn byte(&mut self, byte: u8) {
            if self.full() {
                return;
            }

            self.out = Some(if byte == 1 {
                Ok(Fed::Last(ChangeCipherSpec { value: byte }))
            } else {
                Err(Error::Value)
            });
            self.done = true;
        }
    }

    impl SM<u8> for Parser {
        fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
            fictionet_codec::parse::pull(self, now, inputs)
        }
    }

    impl Source<Result<Fed<ChangeCipherSpec>, Error>> for Parser {
        fn next(&mut self) -> Option<Result<Fed<ChangeCipherSpec>, Error>> {
            self.out.take()
        }
    }

    impl Parse for Parser {
        type Out = ChangeCipherSpec;
        type Error = Error;

        fn end(&mut self) -> Result<(), Error> {
            Ok(())
        }

        fn reset(&mut self) {
            self.done = false;
            self.out = None;
        }

        fn show<V: View>(&self, found: &ChangeCipherSpec, place: Place<'_>, view: &mut V) {
            let at = span_at(place.fed, 1);
            view.open(Name::Is("ChangeCipherSpec"), at);
            view.field(
                Name::Is("value"),
                at,
                Value::Number(u128::from(found.value)),
            );
            view.close();
        }
    }

    impl<'a> Layout<'a> for ChangeCipherSpec {
        type Value = Self;
        type Error = Error;
        type Parser = Parser;
        type Emitter = PutUint<1, Be>;
        const EMPTY: Self = Self { value: 0 };

        fn parser() -> Parser {
            Parser {
                done: false,
                out: None,
            }
        }

        fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Error> {
            if value.value == 1 {
                Ok(PutUint::new(u64::from(value.value)))
            } else {
                Err(Error::Value)
            }
        }

        fn size(_: &Self) -> usize {
            1
        }

        fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
            Ok(value)
        }

        fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
            view.open(name, span_at(at, 1));
            view.field(
                Name::Is("value"),
                span_at(at, 1),
                Value::Number(u128::from(value.value)),
            );
            view.close();
        }
    }
}

layout! {
    /// One extension, including unknown and GREASE types. Read its data
    /// with the body layout selected by its kind and enclosing message.
    pub struct Extension {
        /// Extension type number.
        kind: u16 be,
        /// Span of the extension body.
        data: bytes(u16 be),
    }
}

/// An ordered extension vector. Both TLS versions prohibit duplicate
/// types. All 65536 possible types, including GREASE, are tracked with
/// one bit each; the parser keeps no extension data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extensions {
    /// The extensions in wire order.
    pub entries: List<Extension>,
}

fn mark_extension(seen: &mut [u64; 1024], kind: u16) -> Result<(), Error> {
    let index = usize::from(kind / 64);
    let bit = 1u64 << u32::from(kind % 64);
    let word = *seen.get(index).ok_or(Error::Value)?;
    if word & bit != 0 {
        return Err(Error::DuplicateExtension);
    }
    seen[index] = word | bit;
    Ok(())
}

/// The state machine for an ordered extension vector.
pub struct ReadExtensions {
    length: Uint<2, Be, u16>,
    entry: <Extension as Layout<'static>>::Parser,
    left: Option<usize>,
    taken: usize,
    count: usize,
    started: bool,
    done: bool,
    seen: [u64; 1024],
    out: Option<Result<Fed<Extensions>, Error>>,
}

impl ReadExtensions {
    fn finish(&mut self) -> Result<(), Error> {
        self.entry.end()?;
        if self.entry.next().is_some() {
            return Err(Error::Length);
        }
        self.out = Some(Ok(Fed::Last(Extensions {
            entries: List::new(
                Span {
                    start: 2,
                    end: self.taken.checked_add(2).ok_or(Error::Length)?,
                },
                self.count,
            ),
        })));
        self.done = true;
        Ok(())
    }

    fn entry_byte(&mut self, byte: u8, left: usize) -> Result<(), Error> {
        self.entry.byte(byte);
        self.taken = self.taken.checked_add(1).ok_or(Error::Length)?;
        self.left = Some(left.checked_sub(1).ok_or(Error::Length)?);
        self.entry_result()
    }

    fn entry_result(&mut self) -> Result<(), Error> {
        match self.entry.next() {
            Some(Ok(Fed::Last(entry))) => {
                mark_extension(&mut self.seen, entry.kind)?;
                self.count = self.count.checked_add(1).ok_or(Error::Count)?;
                self.entry.reset();
            }
            Some(Err(error)) => return Err(error.into()),
            _ => {}
        }
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.started = true;
        if let Some(left) = self.left {
            self.entry_byte(byte, left)?;
        } else {
            self.length.byte(byte);
            match self.length.next() {
                Some(Ok(Fed::Last(length))) => self.left = Some(usize::from(length)),
                Some(Err(error)) => return Err(Flaw::from(error).into()),
                _ => {}
            }
        }
        if self.left == Some(0) {
            self.finish()?;
        }
        Ok(())
    }
}

impl Bytewise for ReadExtensions {
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let Some(left) = self.left else {
            return 0;
        };
        let available = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.taken));
        let Some(bytes) = bytes.get(..available) else {
            return 0;
        };
        let count = self.entry.run(bytes);
        if count != 0 {
            self.started = true;
            self.taken = self.taken.saturating_add(count);
            self.left = Some(left.saturating_sub(count));
            let result = match self.entry_result() {
                Ok(()) => {
                    if self.left == Some(0) {
                        self.finish()
                    } else {
                        Ok(())
                    }
                }
                Err(error) => Err(error),
            };
            if let Err(error) = result {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
        count
    }

    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }
}

impl SM<u8> for ReadExtensions {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Extensions>, Error>> for ReadExtensions {
    fn next(&mut self) -> Option<Result<Fed<Extensions>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadExtensions {
    type Out = Extensions;
    type Error = Error;

    fn end(&mut self) -> Result<(), Error> {
        if self.done || !self.started && self.left.is_none() {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }

    fn reset(&mut self) {
        *self = Extensions::parser();
    }

    fn show<V: View>(&self, found: &Extensions, place: Place<'_>, view: &mut V) {
        Extensions::show_fields(
            found,
            Name::Is("extensions"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}

impl<'a> Layout<'a> for Extensions {
    type Value = Self;
    type Error = Error;
    type Parser = ReadExtensions;
    type Emitter = Seq<PutUint<2, Be>, PutBytes<'a>>;
    const EMPTY: Self = Self {
        entries: List::EMPTY,
    };

    fn parser() -> ReadExtensions {
        ReadExtensions {
            length: Uint::new(),
            entry: Extension::parser(),
            left: None,
            taken: 0,
            count: 0,
            started: false,
            done: false,
            seen: [0; 1024],
            out: None,
        }
    }

    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        let length = u16::try_from(value.entries.span.len()).map_err(|_| Error::Length)?;
        let entries = ListOf::<Extension>::emitter(&value.entries, bytes)?;
        let mut seen = [0; 1024];
        let mut result = Ok(());
        for entry in value.entries.items(bytes) {
            if result.is_ok() {
                result = mark_extension(&mut seen, entry.kind);
            }
        }
        result?;
        Ok(Seq::new(PutUint::new(u64::from(length)), entries))
    }

    fn size(value: &Self) -> usize {
        Self::wire_size(value)
    }

    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            entries: ListOf::<Extension>::shifted(value.entries, by)?,
        })
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl Extensions {
    const fn wire_size(value: &Self) -> usize {
        value.entries.span.len().saturating_add(2)
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, 2),
            Value::Number(value.entries.span.len() as u128),
        );
        ListOf::<Extension>::show(
            &value.entries,
            Name::Is("entries"),
            at.saturating_add(2),
            bytes,
            view,
        );
        view.close();
    }
}

layout! {
    /// A TLS 1.2 ClientHello, including the legal absence of extensions.
    pub struct ClientHello12 else Error {
        /// Protocol version selected or advertised by this message.
        version: u16 be where (0x0303, else Error::Version),
        /// Random bytes sent by the peer.
        random: [u8; 32],
        /// Byte length of the vector it prefixes.
        session_length: u8 where (0..=32, else Error::Length) covers {
            /// Span of the session identifier.
            session_id: bytes,
        },
        /// Byte length of the vector it prefixes.
        cipher_length: u16 be where (2..=65534, else Error::Length)
            where { cipher_length.is_multiple_of(2), else Error::Length } covers {
            /// Cipher suites listed in preference order.
            cipher_suites: list(u16 be),
        },
        /// Length of the legacy compression methods vector.
        compression_length: u8 where (1..=255, else Error::Length) covers {
            /// Compression methods offered by the client.
            compression_methods: list(u8),
        },
        /// Optional extension vector, represented as zero or one entry.
        extensions: list(Extensions) where { extensions.count <= 1, else Error::Count },
    }
}

layout! {
    /// A TLS 1.3 ClientHello. The legacy compression vector is exactly
    /// one null method, and the extensions vector is mandatory.
    pub struct ClientHello13 else Error {
        /// Legacy version field from the wire.
        legacy_version: u16 be where (0x0303, else Error::Version),
        /// Random bytes sent by the peer.
        random: [u8; 32],
        /// Byte length of the vector it prefixes.
        session_length: u8 where (0..=32, else Error::Length) covers {
            /// Session identifier carried for compatibility with earlier peers.
            legacy_session_id: bytes,
        },
        /// Byte length of the vector it prefixes.
        cipher_length: u16 be where (2..=65534, else Error::Length)
            where { cipher_length.is_multiple_of(2), else Error::Length } covers {
            /// Cipher suites listed in preference order.
            cipher_suites: list(u16 be),
        },
        /// Length of the legacy compression methods vector.
        compression_length: u8 where (1, else Error::Compression),
        /// Compression method from the wire.
        compression_method: u8 where (0, else Error::Compression),
        /// Extensions in the order sent by the peer.
        extensions: Extensions
            where { extensions.entries.span.len() >= 8, else Error::Length },
    }
}

layout! {
    /// A TLS 1.2 ServerHello with an optional extension vector.
    pub struct ServerHello12 else Error {
        /// Protocol version selected or advertised by this message.
        version: u16 be where (0x0303, else Error::Version),
        /// Random bytes sent by the peer.
        random: [u8; 32],
        /// Byte length of the vector it prefixes.
        session_length: u8 where (0..=32, else Error::Length) covers {
            /// Span of the session identifier.
            session_id: bytes,
        },
        /// Cipher suite selected by the server.
        cipher_suite: u16 be,
        /// Compression method from the wire.
        compression_method: u8,
        /// Optional extension vector, represented as zero or one entry.
        extensions: list(Extensions) where { extensions.count <= 1, else Error::Count },
    }
}

layout! {
    /// A TLS 1.3 ServerHello or HelloRetryRequest. The latter uses the
    /// distinguished random specified in RFC 8446 section 4.1.3.
    pub struct ServerHello13 else Error {
        /// Legacy version field from the wire.
        legacy_version: u16 be where (0x0303, else Error::Version),
        /// Random bytes sent by the peer.
        random: [u8; 32],
        /// Byte length of the vector it prefixes.
        session_length: u8 where (0..=32, else Error::Length) covers {
            /// Echo of the client's legacy session identifier.
            legacy_session_id_echo: bytes,
        },
        /// Cipher suite selected by the server.
        cipher_suite: u16 be,
        /// Legacy compression method, which must be null.
        legacy_compression_method: u8 where (0, else Error::Compression),
        /// Extensions in the order sent by the peer.
        extensions: Extensions
            where { extensions.entries.span.len() >= 6, else Error::Length },
    }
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

layout! {
    /// The empty TLS 1.2 HelloRequest body.
    #[repr(transparent)]
    pub struct HelloRequest {
        /// Zero-byte marker for an empty body.
        empty: [u8; 0],
    }
}

layout! {
    /// The empty TLS 1.2 ServerHelloDone body.
    #[repr(transparent)]
    pub struct ServerHelloDone {
        /// Zero-byte marker for an empty body.
        empty: [u8; 0],
    }
}

layout! {
    /// The empty TLS 1.3 EndOfEarlyData body.
    #[repr(transparent)]
    pub struct EndOfEarlyData {
        /// Zero-byte marker for an empty body.
        empty: [u8; 0],
    }
}

layout! {
    /// TLS 1.3 EncryptedExtensions.
    pub struct EncryptedExtensions else Error {
        /// Extensions in the order sent by the peer.
        extensions: Extensions,
    }
}

layout! {
    /// One TLS 1.2 certificate. This is also the raw public key
    /// Certificate body from RFC 7250 section 3, which has one prefix
    /// rather than a chain prefix followed by entry prefixes. DER
    /// validation is performed separately.
    pub struct CertificateEntry12 else Error {
        /// Span of the encoded certificate.
        certificate: bytes(Uint24)
            where { !certificate.is_empty(), else Error::Length },
    }
}

layout! {
    /// One TLS 1.3 certificate or raw public key, followed by its extensions.
    pub struct CertificateEntry13 else Error {
        /// Span of the encoded certificate.
        certificate: bytes(Uint24)
            where { !certificate.is_empty(), else Error::Length },
        /// Extensions associated with this certificate.
        extensions: Extensions,
    }
}

layout! {
    /// A TLS 1.2 certificate chain. An empty client chain is legal.
    pub struct Certificate12 else Error {
        /// Certificate list in wire order.
        certificates: List24<CertificateEntry12>,
    }
}

layout! {
    /// A TLS 1.3 certificate chain and its request context.
    pub struct Certificate13 else Error {
        /// Opaque context that identifies a certificate request.
        request_context: bytes(u8),
        /// Certificate list in wire order.
        certificates: List24<CertificateEntry13>,
    }
}

layout! {
    /// A nonempty encoded distinguished name.
    pub struct DistinguishedName else Error {
        /// Span of the DER-encoded distinguished name.
        name: bytes(u16 be) where { !name.is_empty(), else Error::Length },
    }
}

layout! {
    /// A TLS 1.2 CertificateRequest.
    pub struct CertificateRequest12 else Error {
        /// Byte length of the vector it prefixes.
        type_length: u8 where (1..=255, else Error::Length) covers {
            /// Certificate types accepted by the server.
            certificate_types: list(u8),
        },
        /// Byte length of the vector it prefixes.
        algorithm_length: u16 be where (2..=65534, else Error::Length)
            where { algorithm_length.is_multiple_of(2), else Error::Length } covers {
            /// Signature algorithms accepted by the server.
            signature_algorithms: list(u16 be),
        },
        /// Byte length of the vector it prefixes.
        authority_length: u16 be covers {
            /// Accepted certificate authorities in wire order.
            authorities: list(DistinguishedName),
        },
    }
}

layout! {
    /// A TLS 1.3 CertificateRequest. Its signature algorithms extension
    /// is required by negotiation and is not interpreted as TLS 1.2 data.
    pub struct CertificateRequest13 else Error {
        /// Opaque context that identifies a certificate request.
        request_context: bytes(u8),
        /// Extensions in the order sent by the peer.
        extensions: Extensions
            where { extensions.entries.span.len() >= 2, else Error::Length },
    }
}

layout! {
    /// The TLS 1.2 DigitallySigned and TLS 1.3 CertificateVerify encoding.
    /// TLS 1.2 interprets the two algorithm bytes as hash and signature.
    pub struct CertificateVerify {
        /// Numeric identifier of the algorithm in use.
        algorithm: u16 be,
        /// Span of the signature bytes.
        signature: bytes(u16 be),
    }
}

layout! {
    /// Finite field DH parameters in a TLS 1.2 ServerKeyExchange.
    pub struct ServerDhParameters else Error {
        /// Span of the Diffie–Hellman modulus.
        prime: bytes(u16 be) where { !prime.is_empty(), else Error::Length },
        /// Span of the Diffie–Hellman generator.
        generator: bytes(u16 be) where { !generator.is_empty(), else Error::Length },
        /// Span of the peer's encoded public key.
        public_key: bytes(u16 be) where { !public_key.is_empty(), else Error::Length },
    }
}

layout! {
    /// Authenticated finite field DH ServerKeyExchange in TLS 1.2.
    pub struct ServerDhKeyExchange else Error {
        /// Public key exchange parameters.
        parameters: ServerDhParameters,
        /// Signature algorithm and signature for the parameters.
        signed: CertificateVerify,
    }
}

layout! {
    /// Anonymous finite field DH ServerKeyExchange in TLS 1.2.
    pub struct ServerAnonymousDhKeyExchange else Error {
        /// Public key exchange parameters.
        parameters: ServerDhParameters,
    }
}

layout! {
    /// Named curve ECDH ServerKeyExchange parameters from RFC 4492.
    pub struct ServerEcdhParameters else Error {
        /// Elliptic curve parameter representation.
        curve_type: u8 where (3, else Error::Value),
        /// Selected named group.
        named_group: u16 be,
        /// Span of the peer's encoded public key.
        public_key: bytes(u8) where { !public_key.is_empty(), else Error::Length },
    }
}

layout! {
    /// Authenticated named curve ECDH ServerKeyExchange in TLS 1.2.
    pub struct ServerEcdhKeyExchange else Error {
        /// Public key exchange parameters.
        parameters: ServerEcdhParameters,
        /// Signature algorithm and signature for the parameters.
        signed: CertificateVerify,
    }
}

layout! {
    /// Anonymous named curve ECDH ServerKeyExchange in TLS 1.2.
    pub struct ServerAnonymousEcdhKeyExchange else Error {
        /// Public key exchange parameters.
        parameters: ServerEcdhParameters,
    }
}

layout! {
    /// RSA ClientKeyExchange, whose encrypted premaster secret is opaque.
    pub struct ClientRsaKeyExchange {
        /// Span of the encrypted premaster secret.
        encrypted_premaster_secret: bytes(u16 be),
    }
}

layout! {
    /// Explicit finite field DH ClientKeyExchange.
    pub struct ClientDhKeyExchange else Error {
        /// Span of the peer's encoded public key.
        public_key: bytes(u16 be) where { !public_key.is_empty(), else Error::Length },
    }
}

layout! {
    /// Explicit ECDH ClientKeyExchange from RFC 4492.
    pub struct ClientEcdhKeyExchange else Error {
        /// Span of the peer's encoded public key.
        public_key: bytes(u8) where { !public_key.is_empty(), else Error::Length },
    }
}

layout! {
    /// A fixed DH or ECDH client certificate supplies the public key,
    /// leaving an empty ClientKeyExchange body.
    #[repr(transparent)]
    pub struct ClientImplicitKeyExchange {
        /// Zero-byte marker for an empty body.
        empty: [u8; 0],
    }
}

layout! {
    /// Finished. The engine checks verify_data against the negotiated
    /// PRF length in TLS 1.2 or transcript hash length in TLS 1.3.
    pub struct Finished {
        /// Span of the verification data computed over the handshake transcript.
        verify_data: bytes,
    }
}

layout! {
    /// The synthetic transcript MessageHash from RFC 8446 section 4.4.1.
    pub struct MessageHash {
        /// Span of the stored transcript hash.
        hash: bytes,
    }
}

layout! {
    /// TLS 1.2 NewSessionTicket from RFC 5077 section 3.3.
    pub struct NewSessionTicket12 {
        /// Suggested ticket lifetime in seconds.
        lifetime_hint: u32 be,
        /// Span of the opaque session ticket.
        ticket: bytes(u16 be),
    }
}

layout! {
    /// TLS 1.3 NewSessionTicket. Its lifetime cannot exceed seven days.
    pub struct NewSessionTicket13 else Error {
        /// Ticket lifetime in seconds.
        lifetime: u32 be where (0..=604_800, else Error::Value),
        /// Random value added to the reported ticket age.
        age_add: u32 be,
        /// Ticket-specific nonce used to derive its resumption secret.
        nonce: bytes(u8),
        /// Span of the opaque session ticket.
        ticket: bytes(u16 be) where { !ticket.is_empty(), else Error::Length },
        /// Extensions in the order sent by the peer.
        extensions: Extensions
            where { extensions.entries.span.len() <= 65534, else Error::Length },
    }
}

/// TLS 1.3 `KeyUpdate`, including the peer update request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyUpdate {
    /// Whether the sender asks the peer to update its keys too.
    pub request_update: u8,
}

mod key_update {
    use super::{
        Be, Bytewise, Error, Fed, Flaw, KeyUpdate, Layout, Name, Parse, Place, PutUint, SM, Source,
        Time, Value, View, span_at,
    };
    pub struct Parser {
        done: bool,
        out: Option<Result<Fed<KeyUpdate>, Error>>,
    }

    impl Bytewise for Parser {
        fn full(&self) -> bool {
            self.done || self.out.is_some()
        }

        fn byte(&mut self, byte: u8) {
            if self.full() {
                return;
            }

            self.out = Some(if byte <= 1 {
                Ok(Fed::Last(KeyUpdate {
                    request_update: byte,
                }))
            } else {
                Err(Error::Value)
            });
            self.done = true;
        }
    }

    impl SM<u8> for Parser {
        fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
            fictionet_codec::parse::pull(self, now, inputs)
        }
    }

    impl Source<Result<Fed<KeyUpdate>, Error>> for Parser {
        fn next(&mut self) -> Option<Result<Fed<KeyUpdate>, Error>> {
            self.out.take()
        }
    }

    impl Parse for Parser {
        type Out = KeyUpdate;
        type Error = Error;

        fn end(&mut self) -> Result<(), Error> {
            Ok(())
        }

        fn reset(&mut self) {
            self.done = false;
            self.out = None;
        }

        fn show<V: View>(&self, found: &KeyUpdate, place: Place<'_>, view: &mut V) {
            let at = span_at(place.fed, 1);
            view.open(Name::Is("KeyUpdate"), at);
            view.field(
                Name::Is("request_update"),
                at,
                Value::Number(u128::from(found.request_update)),
            );
            view.close();
        }
    }

    impl<'a> Layout<'a> for KeyUpdate {
        type Value = Self;
        type Error = Error;
        type Parser = Parser;
        type Emitter = PutUint<1, Be>;
        const EMPTY: Self = Self { request_update: 0 };

        fn parser() -> Parser {
            Parser {
                done: false,
                out: None,
            }
        }

        fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Error> {
            if value.request_update <= 1 {
                Ok(PutUint::new(u64::from(value.request_update)))
            } else {
                Err(Error::Value)
            }
        }

        fn size(_: &Self) -> usize {
            1
        }

        fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
            Ok(value)
        }

        fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
            view.open(name, span_at(at, 1));
            view.field(
                Name::Is("request_update"),
                span_at(at, 1),
                Value::Number(u128::from(value.request_update)),
            );
            view.close();
        }
    }
}

layout! {
    /// Empty extension data: server acknowledgements, truncated HMAC,
    /// encrypt then MAC, extended master secret, early data in hellos,
    /// client certificate URLs, and post handshake authentication.
    #[repr(transparent)]
    pub struct EmptyExtension {
        /// Zero-byte marker for an empty body.
        empty: [u8; 0],
    }
}

layout! {
    /// The host_name entry of server_name, from RFC 6066 section 3.
    pub enum ServerName: u8 else Error {
        /// A server name expressed as a host name.
        HostName(HostName) = 0,
    }
}

layout! {
    /// A nonempty server name. DNS name policy is applied by the engine.
    pub struct HostName else Error {
        /// Span of the server's host name.
        name: bytes(u16 be) where { !name.is_empty(), else Error::Length },
    }
}

layout! {
    /// Client server_name extension data. RFC 6066 defines one name type
    /// and prohibits repeating a name type, so this list has one entry.
    pub struct ServerNames else Error {
        /// Declared byte length of the following data.
        length: u16 be where (1..=65535, else Error::Length) covers {
            /// Server names listed by the peer.
            names: list(ServerName) where { names.count == 1, else Error::Count },
        },
    }
}

/// `max_fragment_length` data from RFC 6066 section 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaxFragmentLength {
    /// Code selecting the negotiated fragment length limit.
    pub code: u8,
}

mod max_fragment_length {
    use super::{
        Be, Bytewise, Error, Fed, Flaw, Layout, MaxFragmentLength, Name, Parse, Place, PutUint, SM,
        Source, Time, Value, View, span_at,
    };
    pub struct Parser {
        done: bool,
        out: Option<Result<Fed<MaxFragmentLength>, Error>>,
    }

    impl Bytewise for Parser {
        fn full(&self) -> bool {
            self.done || self.out.is_some()
        }

        fn byte(&mut self, byte: u8) {
            if self.full() {
                return;
            }

            self.out = Some(if matches!(byte, 1..=4) {
                Ok(Fed::Last(MaxFragmentLength { code: byte }))
            } else {
                Err(Error::Value)
            });
            self.done = true;
        }
    }

    impl SM<u8> for Parser {
        fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
            fictionet_codec::parse::pull(self, now, inputs)
        }
    }

    impl Source<Result<Fed<MaxFragmentLength>, Error>> for Parser {
        fn next(&mut self) -> Option<Result<Fed<MaxFragmentLength>, Error>> {
            self.out.take()
        }
    }

    impl Parse for Parser {
        type Out = MaxFragmentLength;
        type Error = Error;

        fn end(&mut self) -> Result<(), Error> {
            Ok(())
        }

        fn reset(&mut self) {
            self.done = false;
            self.out = None;
        }

        fn show<V: View>(&self, found: &MaxFragmentLength, place: Place<'_>, view: &mut V) {
            let at = span_at(place.fed, 1);
            view.open(Name::Is("MaxFragmentLength"), at);
            view.field(Name::Is("code"), at, Value::Number(u128::from(found.code)));
            view.close();
        }
    }

    impl<'a> Layout<'a> for MaxFragmentLength {
        type Value = Self;
        type Error = Error;
        type Parser = Parser;
        type Emitter = PutUint<1, Be>;
        const EMPTY: Self = Self { code: 0 };

        fn parser() -> Parser {
            Parser {
                done: false,
                out: None,
            }
        }

        fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Error> {
            if value.code >= 1 && value.code <= 4 {
                Ok(PutUint::new(u64::from(value.code)))
            } else {
                Err(Error::Value)
            }
        }

        fn size(_: &Self) -> usize {
            1
        }

        fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
            Ok(value)
        }

        fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
            view.open(name, span_at(at, 1));
            view.field(
                Name::Is("code"),
                span_at(at, 1),
                Value::Number(u128::from(value.code)),
            );
            view.close();
        }
    }
}

layout! {
    /// A trusted_ca_keys authority identifier, RFC 6066 section 6.
    pub enum TrustedAuthority: u8 else Error {
        /// Use a trust anchor already agreed with the peer.
        PreAgreed(EmptyExtension) = 0,
        /// Identify the authority by a SHA-1 hash of its public key.
        KeyHash([u8; 20]) = 1,
        /// Identify the authority by its distinguished name.
        Name(DistinguishedName) = 2,
        /// Identify the authority by a SHA-1 hash of its certificate.
        CertificateHash([u8; 20]) = 3,
    }
}

layout! {
    /// trusted_ca_keys data, in preference order.
    pub struct TrustedAuthorities else Error {
        /// Declared byte length of the following data.
        length: u16 be covers {
            /// Accepted certificate authorities in wire order.
            authorities: list(TrustedAuthority),
        },
    }
}

layout! {
    /// A DER OCSP responder identifier, RFC 6066 section 8.
    pub struct ResponderId else Error {
        /// Span of the encoded responder identifier.
        id: bytes(u16 be) where { !id.is_empty(), else Error::Length },
    }
}

layout! {
    /// The OCSP request inside status_request. Its request_extensions
    /// bytes are a DER encoding, rather than a TLS extension vector.
    pub struct OcspRequest else Error {
        /// Byte length of the vector it prefixes.
        responder_length: u16 be covers {
            /// Responder identifiers acceptable to the client.
            responders: list(ResponderId),
        },
        /// Span of the encoded OCSP request extensions.
        request_extensions: bytes(u16 be),
    }
}

layout! {
    /// Client status_request data. Unknown status types stay opaque.
    pub enum StatusRequest: u8 else Error {
        /// Requests OCSP status information.
        Ocsp(OcspRequest) = 1,
        _ => Other(bytes),
    }
}

layout! {
    /// A stapled OCSP response from RFC 6066 section 8.
    pub struct OcspResponse else Error {
        /// Span of the encoded OCSP response.
        response: bytes(Uint24) where { !response.is_empty(), else Error::Length },
    }
}

layout! {
    /// The TLS 1.2 CertificateStatus body and TLS 1.3 certificate entry
    /// status_request data. Only OCSP is defined by RFC 6066.
    pub enum CertificateStatus: u8 else Error {
        /// One encoded OCSP response.
        Ocsp(OcspResponse) = 1,
        /// OCSP responses for multiple certificates.
        OcspMulti(MultipleOcspResponses) = 2,
        _ => Other(bytes),
    }
}

layout! {
    /// supported_groups, signature_algorithms, signature_algorithms_cert,
    /// and delegated_credentials each carry an ordered vector of two
    /// byte identifiers. Unknown and GREASE identifiers are retained.
    pub struct Algorithms else Error {
        /// Declared byte length of the following data.
        length: u16 be where (2..=65534, else Error::Length)
            where { length.is_multiple_of(2), else Error::Length } covers {
            /// Algorithm identifiers in wire order.
            algorithms: list(u16 be),
        },
    }
}

layout! {
    /// ec_point_formats, RFC 4492 section 5.1.2. Unknown formats are
    /// retained so the engine can ignore them as the specification says.
    pub struct PointFormats else Error {
        /// Declared byte length of the following data.
        length: u8 where (1..=255, else Error::Length) covers {
            /// Point formats accepted by the peer.
            formats: list(u8),
        },
    }
}

layout! {
    /// An opaque nonempty ALPN protocol name.
    pub struct ProtocolName else Error {
        /// Span of the advertised application protocol name.
        name: bytes(u8) where { !name.is_empty(), else Error::Length },
    }
}

layout! {
    /// Client ALPN data, RFC 7301 section 3. The protocol names stay in
    /// descending order of preference. ALPS client offers use this shape.
    pub struct ProtocolNames else Error {
        /// Declared byte length of the following data.
        length: u16 be where (2..=65535, else Error::Length) covers {
            /// Application protocol names in wire order.
            protocols: list(ProtocolName),
        },
    }
}

layout! {
    /// Server ALPN data contains exactly one selected protocol.
    pub struct SelectedProtocol else Error {
        /// Declared byte length of the following data.
        length: u16 be where (2..=65535, else Error::Length) covers {
            /// Application protocol names in wire order.
            protocols: list(ProtocolName) where { protocols.count == 1, else Error::Count },
        },
    }
}

layout! {
    /// use_srtp data from RFC 5764 section 4.1.1.
    pub struct UseSrtp else Error {
        /// Byte length of the vector it prefixes.
        profile_length: u16 be where (2..=65534, else Error::Length)
            where { profile_length.is_multiple_of(2), else Error::Length } covers {
            /// SRTP protection profiles in wire order.
            profiles: list(u16 be),
        },
        /// Span of the SRTP master key identifier.
        mki: bytes(u8),
    }
}

/// heartbeat mode, RFC 6520 section 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeartbeatMode {
    /// Code indicating whether the peer may send heartbeat requests.
    pub mode: u8,
}

mod heartbeat_mode {
    use super::{
        Be, Bytewise, Error, Fed, Flaw, HeartbeatMode, Layout, Name, Parse, Place, PutUint, SM,
        Source, Time, Value, View, span_at,
    };
    pub struct Parser {
        done: bool,
        out: Option<Result<Fed<HeartbeatMode>, Error>>,
    }

    impl Bytewise for Parser {
        fn full(&self) -> bool {
            self.done || self.out.is_some()
        }

        fn byte(&mut self, byte: u8) {
            if self.full() {
                return;
            }

            self.out = Some(if byte == 1 || byte == 2 {
                Ok(Fed::Last(HeartbeatMode { mode: byte }))
            } else {
                Err(Error::Value)
            });
            self.done = true;
        }
    }

    impl SM<u8> for Parser {
        fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
            fictionet_codec::parse::pull(self, now, inputs)
        }
    }

    impl Source<Result<Fed<HeartbeatMode>, Error>> for Parser {
        fn next(&mut self) -> Option<Result<Fed<HeartbeatMode>, Error>> {
            self.out.take()
        }
    }

    impl Parse for Parser {
        type Out = HeartbeatMode;
        type Error = Error;

        fn end(&mut self) -> Result<(), Error> {
            Ok(())
        }

        fn reset(&mut self) {
            self.done = false;
            self.out = None;
        }

        fn show<V: View>(&self, found: &HeartbeatMode, place: Place<'_>, view: &mut V) {
            let at = span_at(place.fed, 1);
            view.open(Name::Is("HeartbeatMode"), at);
            view.field(Name::Is("mode"), at, Value::Number(u128::from(found.mode)));
            view.close();
        }
    }

    impl<'a> Layout<'a> for HeartbeatMode {
        type Value = Self;
        type Error = Error;
        type Parser = Parser;
        type Emitter = PutUint<1, Be>;
        const EMPTY: Self = Self { mode: 0 };

        fn parser() -> Parser {
            Parser {
                done: false,
                out: None,
            }
        }

        fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Error> {
            if value.mode == 1 || value.mode == 2 {
                Ok(PutUint::new(u64::from(value.mode)))
            } else {
                Err(Error::Value)
            }
        }

        fn size(_: &Self) -> usize {
            1
        }

        fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
            Ok(value)
        }

        fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
            view.open(name, span_at(at, 1));
            view.field(
                Name::Is("mode"),
                span_at(at, 1),
                Value::Number(u128::from(value.mode)),
            );
            view.close();
        }
    }
}

layout! {
    /// Client offers for client_certificate_type and
    /// server_certificate_type, RFC 7250 section 4.1.
    pub struct CertificateTypes else Error {
        /// Declared byte length of the following data.
        length: u8 where (1..=255, else Error::Length) covers {
            /// Type identifiers listed by the sender.
            types: list(u8),
        },
    }
}

layout! {
    /// The server's selected certificate type, RFC 7250 section 4.2.
    pub struct SelectedCertificateType {
        /// Selected certificate encoding type.
        certificate_type: u8,
    }
}

/// A zero byte in padding, RFC 7685 section 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaddingByte {
    /// Padding byte, which must be zero.
    pub zero: u8,
}

mod padding_byte {
    use super::{
        Be, Bytewise, Error, Fed, Flaw, Layout, Name, PaddingByte, Parse, Place, PutUint, SM,
        Source, Time, Value, View, span_at,
    };
    pub struct Parser {
        done: bool,
        out: Option<Result<Fed<PaddingByte>, Error>>,
    }

    impl Bytewise for Parser {
        fn full(&self) -> bool {
            self.done || self.out.is_some()
        }

        fn byte(&mut self, byte: u8) {
            if self.full() {
                return;
            }

            self.out = Some(if byte == 0 {
                Ok(Fed::Last(PaddingByte { zero: byte }))
            } else {
                Err(Error::Value)
            });
            self.done = true;
        }
    }

    impl SM<u8> for Parser {
        fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
            fictionet_codec::parse::pull(self, now, inputs)
        }
    }

    impl Source<Result<Fed<PaddingByte>, Error>> for Parser {
        fn next(&mut self) -> Option<Result<Fed<PaddingByte>, Error>> {
            self.out.take()
        }
    }

    impl Parse for Parser {
        type Out = PaddingByte;
        type Error = Error;

        fn end(&mut self) -> Result<(), Error> {
            Ok(())
        }

        fn reset(&mut self) {
            self.done = false;
            self.out = None;
        }

        fn show<V: View>(&self, found: &PaddingByte, place: Place<'_>, view: &mut V) {
            let at = span_at(place.fed, 1);
            view.open(Name::Is("PaddingByte"), at);
            view.field(Name::Is("zero"), at, Value::Number(u128::from(found.zero)));
            view.close();
        }
    }

    impl<'a> Layout<'a> for PaddingByte {
        type Value = Self;
        type Error = Error;
        type Parser = Parser;
        type Emitter = PutUint<1, Be>;
        const EMPTY: Self = Self { zero: 0 };

        fn parser() -> Parser {
            Parser {
                done: false,
                out: None,
            }
        }

        fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Error> {
            if value.zero == 0 {
                Ok(PutUint::new(u64::from(value.zero)))
            } else {
                Err(Error::Value)
            }
        }

        fn size(_: &Self) -> usize {
            1
        }

        fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
            Ok(value)
        }

        fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
            view.open(name, span_at(at, 1));
            view.field(
                Name::Is("zero"),
                span_at(at, 1),
                Value::Number(u128::from(value.zero)),
            );
            view.close();
        }
    }
}

layout! {
    /// padding data. Every padding byte must be zero.
    pub struct Padding else Error {
        /// Count and span of the zero-valued padding bytes.
        zeros: list(PaddingByte),
    }
}

layout! {
    /// session_ticket data, RFC 5077 section 3.2. Empty data requests a
    /// new ticket; nonempty data is an opaque previously issued ticket.
    pub struct SessionTicket {
        /// Span of the opaque session ticket.
        ticket: bytes,
    }
}

layout! {
    /// Client supported_versions data, RFC 8446 section 4.2.1.
    pub struct SupportedVersions else Error {
        /// Declared byte length of the following data.
        length: u8 where (2..=254, else Error::Length)
            where { length.is_multiple_of(2), else Error::Length } covers {
            /// Supported protocol versions in order of preference.
            versions: list(u16 be),
        },
    }
}

layout! {
    /// Server and retry supported_versions data in TLS 1.3.
    pub struct SelectedVersion else Error {
        /// Protocol version selected or advertised by this message.
        version: u16 be where (0x0304, else Error::Version),
    }
}

layout! {
    /// cookie data, RFC 8446 section 4.2.2.
    pub struct Cookie else Error {
        /// Span of the server's retry cookie.
        cookie: bytes(u16 be) where { !cookie.is_empty(), else Error::Length },
    }
}

layout! {
    /// psk_key_exchange_modes. Unknown modes are ignored by negotiation,
    /// rather than making the whole ClientHello unparsable.
    pub struct PskModes else Error {
        /// Declared byte length of the following data.
        length: u8 where (1..=255, else Error::Length) covers {
            /// Pre-shared key exchange modes offered by the client.
            modes: list(u8),
        },
    }
}

layout! {
    /// One key_share entry, RFC 8446 section 4.2.8. A ServerHello's
    /// key_share extension contains this entry without a vector prefix.
    pub struct KeyShare else Error {
        /// Named group identifying the key exchange format.
        group: u16 be,
        /// Span of the encoded key share.
        key_exchange: bytes(u16 be) where { !key_exchange.is_empty(), else Error::Length },
    }
}

layout! {
    /// Client key_share data; an empty offer explicitly requests a retry.
    pub struct KeyShares else Error {
        /// Declared byte length of the following data.
        length: u16 be covers {
            /// Key shares offered by the client.
            shares: list(KeyShare),
        },
    }
}

layout! {
    /// HelloRetryRequest key_share data has no key_exchange vector.
    pub struct RetryKeyShare {
        /// Group requested by the server for the next client hello.
        selected_group: u16 be,
    }
}

layout! {
    /// A pre_shared_key identity and its obfuscated ticket age.
    pub struct PskIdentity else Error {
        /// Span of the opaque pre-shared key identity.
        identity: bytes(u16 be) where { !identity.is_empty(), else Error::Length },
        /// Ticket age in milliseconds plus the ticket's age addition value.
        obfuscated_ticket_age: u32 be,
    }
}

layout! {
    /// A pre_shared_key binder is at least 32 bytes long.
    pub struct PskBinder else Error {
        /// Span of the handshake binder bytes.
        binder: bytes(u8) where { binder.len() >= 32, else Error::Length },
    }
}

layout! {
    /// Client pre_shared_key data, RFC 8446 section 4.2.11. Identities
    /// and binders are paired by their places, never sorted by identity.
    pub struct OfferedPsks else Error {
        /// Byte length of the vector it prefixes.
        identity_length: u16 be where (7..=65535, else Error::Length) covers {
            /// Offered pre-shared key identities in wire order.
            identities: list(PskIdentity),
        },
        /// Byte length of the vector it prefixes.
        binder_length: u16 be where (33..=65535, else Error::Length) covers {
            /// Binder for each offered identity, in the same order.
            binders: list(PskBinder)
                where { binders.count == identities.count, else Error::Count },
        },
    }
}

layout! {
    /// Server pre_shared_key data identifies one of the offered identities.
    pub struct SelectedPsk {
        /// Index of the selected identity in the client's offer.
        identity: u16 be,
    }
}

layout! {
    /// NewSessionTicket early_data data, RFC 8446 section 4.2.10.
    pub struct EarlyDataLimit {
        /// Maximum early application data in bytes.
        max_early_data_size: u32 be,
    }
}

layout! {
    /// certificate_authorities data, RFC 8446 section 4.2.4.
    pub struct CertificateAuthorities else Error {
        /// Declared byte length of the following data.
        length: u16 be where (3..=65535, else Error::Length) covers {
            /// Accepted certificate authorities in wire order.
            authorities: list(DistinguishedName),
        },
    }
}

layout! {
    /// One oid_filters entry, RFC 8446 section 4.2.5.
    pub struct OidFilter else Error {
        /// Span of the DER-encoded object identifier.
        oid: bytes(u8) where { !oid.is_empty(), else Error::Length },
        /// Span of the encoded extension values matched by the filter.
        values: bytes(u16 be),
    }
}

layout! {
    /// Ordered oid_filters data.
    pub struct OidFilters else Error {
        /// Declared byte length of the following data.
        length: u16 be covers {
            /// Certificate extension filters in wire order.
            filters: list(OidFilter),
        },
    }
}

layout! {
    /// renegotiation_info, RFC 5746 section 3.2. The engine verifies the
    /// concatenated Finished values against its prior handshake.
    pub struct RenegotiationInfo {
        /// Span of the verification data binding the renegotiation.
        renegotiated_connection: bytes(u8),
    }
}

layout! {
    /// One encoded signed certificate timestamp, RFC 6962 section 3.3.
    pub struct EncodedTimestamp else Error {
        /// Span of the encoded signed certificate timestamp.
        timestamp: bytes(u16 be) where { !timestamp.is_empty(), else Error::Length },
    }
}

layout! {
    /// signed_certificate_timestamp data. The client request is empty;
    /// the server response and certificate entry carry this list.
    pub struct SignedCertificateTimestamps else Error {
        /// Declared byte length of the following data.
        length: u16 be where (1..=65535, else Error::Length) covers {
            /// Signed certificate timestamp entries in wire order.
            timestamps: list(EncodedTimestamp),
        },
    }
}

layout! {
    /// The decoded version one signed certificate timestamp.
    pub struct SignedCertificateTimestamp else Error {
        /// Version of the signed certificate timestamp format.
        version: u8 where (0, else Error::Version),
        /// Identifier of the certificate transparency log.
        log_id: [u8; 32],
        /// Timestamp in milliseconds since the Unix epoch.
        timestamp: u64 be,
        /// Extensions in the order sent by the peer.
        extensions: bytes(u16 be),
        /// Signature algorithm and signature for the parameters.
        signed: CertificateVerify,
    }
}

layout! {
    /// compress_certificate data, RFC 8879 section 3.
    pub struct CertificateCompressionAlgorithms else Error {
        /// Declared byte length of the following data.
        length: u8 where (2..=254, else Error::Length)
            where { length.is_multiple_of(2), else Error::Length } covers {
            /// Algorithm identifiers in wire order.
            algorithms: list(u16 be),
        },
    }
}

layout! {
    /// CompressedCertificate from RFC 8879 section 4. Decompression and
    /// verification of the declared decompressed size are engine work.
    pub struct CompressedCertificate else Error {
        /// Numeric identifier of the algorithm in use.
        algorithm: u16 be,
        /// Length of the certificate message after decompression, in bytes.
        uncompressed_length: Uint24,
        /// Span of the compressed certificate message.
        compressed: bytes(Uint24) where { !compressed.is_empty(), else Error::Length },
    }
}

layout! {
    /// record_size_limit data, RFC 8449 section 4. Values above 16385
    /// are reserved for future versions and are retained by the codec.
    pub struct RecordSizeLimit else Error {
        /// Maximum protected record plaintext size in bytes.
        limit: u16 be where (64..=65535, else Error::Value),
    }
}

layout! {
    /// PSK and RSA PSK ServerKeyExchange, RFC 4279 section 2.
    pub struct ServerPskKeyExchange {
        /// Span of the pre-shared key identity hint.
        identity_hint: bytes(u16 be),
    }
}

layout! {
    /// DHE PSK ServerKeyExchange, RFC 4279 section 3.
    pub struct ServerDhePskKeyExchange else Error {
        /// Span of the pre-shared key identity hint.
        identity_hint: bytes(u16 be),
        /// Public key exchange parameters.
        parameters: ServerDhParameters,
    }
}

layout! {
    /// ECDHE PSK ServerKeyExchange, RFC 5489 section 2.
    pub struct ServerEcdhePskKeyExchange else Error {
        /// Span of the pre-shared key identity hint.
        identity_hint: bytes(u16 be),
        /// Public key exchange parameters.
        parameters: ServerEcdhParameters,
    }
}

layout! {
    /// PSK ClientKeyExchange, RFC 4279 section 2.
    pub struct ClientPskKeyExchange {
        /// Pre-shared key identity from the wire.
        identity: bytes(u16 be),
    }
}

layout! {
    /// DHE PSK ClientKeyExchange, RFC 4279 section 3.
    pub struct ClientDhePskKeyExchange else Error {
        /// Pre-shared key identity from the wire.
        identity: bytes(u16 be),
        /// Span of the peer's encoded public key.
        public_key: bytes(u16 be) where { !public_key.is_empty(), else Error::Length },
    }
}

layout! {
    /// RSA PSK ClientKeyExchange, RFC 4279 section 4.
    pub struct ClientRsaPskKeyExchange {
        /// Pre-shared key identity from the wire.
        identity: bytes(u16 be),
        /// Span of the encrypted premaster secret.
        encrypted_premaster_secret: bytes(u16 be),
    }
}

layout! {
    /// ECDHE PSK ClientKeyExchange, RFC 5489 section 2.
    pub struct ClientEcdhePskKeyExchange else Error {
        /// Pre-shared key identity from the wire.
        identity: bytes(u16 be),
        /// Span of the peer's encoded public key.
        public_key: bytes(u8) where { !public_key.is_empty(), else Error::Length },
    }
}

layout! {
    /// One status_request_v2 method, RFC 6961 section 2.2. The request
    /// for the defined OCSP methods is decoded with OcspRequest.
    pub struct StatusRequestItem {
        /// Requested certificate status format.
        status_type: u8,
        /// Opaque request body for the indicated status type.
        request: bytes(u16 be),
    }
}

layout! {
    /// Client status_request_v2 data, in descending preference order.
    pub struct StatusRequests else Error {
        /// Declared byte length of the following data.
        length: u16 be where (1..=65535, else Error::Length) covers {
            /// Certificate status requests in wire order.
            requests: list(StatusRequestItem),
        },
    }
}

layout! {
    /// One certificate URL and hash, RFC 6066 section 5.
    pub struct UrlAndHash else Error {
        /// Span of the URL for the certificate or certificate chain.
        url: bytes(u16 be) where { !url.is_empty(), else Error::Length },
        /// Fixed padding byte from the wire.
        padding: u8 where (1, else Error::Value),
        /// SHA-1 hash of the referenced certificate or chain.
        sha1_hash: [u8; 20],
    }
}

layout! {
    /// CertificateURL, RFC 6066 section 5. A PkiPath uses a single URL.
    pub struct CertificateUrl else Error {
        /// Whether the URLs identify individual certificates or a packed chain.
        chain_type: u8 where (0 | 1, else Error::Value),
        /// Declared byte length of the following data.
        length: u16 be where (1..=65535, else Error::Length) covers {
            /// Certificate or chain locations in wire order.
            urls: list(UrlAndHash)
                where { chain_type == 0 || urls.count == 1, else Error::Count },
        },
    }
}

layout! {
    /// Certificate entry delegated_credential data, RFC 9345 section 4.
    /// Signature and certificate validity checks belong to the engine.
    pub struct DelegatedCredential else Error {
        /// Credential validity time in seconds relative to the certificate's start.
        valid_time: u32 be,
        /// Expected signature scheme for the delegated credential's use.
        certificate_verify_algorithm: u16 be,
        /// Span of the encoded delegated public key.
        subject_public_key_info: bytes(Uint24)
            where { !subject_public_key_info.is_empty(), else Error::Length },
        /// Numeric identifier of the algorithm in use.
        algorithm: u16 be,
        /// Span of the signature bytes.
        signature: bytes(u16 be) where { !signature.is_empty(), else Error::Length },
    }
}

layout! {
    /// The outer encrypted_client_hello data, RFC 9849 section 5.
    pub struct EchOuter else Error {
        /// Key derivation function identifier for the selected cipher suite.
        kdf_id: u16 be,
        /// Authenticated encryption algorithm identifier.
        aead_id: u16 be,
        /// Identifier of the server encryption configuration.
        config_id: u8,
        /// Span of the encapsulated key from the client.
        encapsulated_key: bytes(u16 be),
        /// Span of the encrypted client hello payload.
        payload: bytes(u16 be) where { !payload.is_empty(), else Error::Length },
    }
}

layout! {
    /// Client encrypted_client_hello data. The inner form is empty.
    pub enum EncryptedClientHello: u8 else Error {
        /// Outer client hello carrying an encrypted inner message.
        Outer(EchOuter) = 0,
        /// Marker sent within the encrypted inner client hello.
        Inner(EmptyExtension) = 1,
    }
}

layout! {
    /// HelloRetryRequest ECH acceptance confirmation, RFC 9849 section 5.
    pub struct EchConfirmation {
        /// Confirmation bytes returned by the server.
        confirmation: [u8; 8],
    }
}

layout! {
    /// One ECH configuration, RFC 9849 section 4. Configuration versions
    /// determine the interpretation of their contents.
    pub struct EchConfig {
        /// Version of the encrypted client hello configuration format.
        version: u16 be,
        /// Span of the version-specific encryption configuration.
        contents: bytes(u16 be),
    }
}

layout! {
    /// ECH retry configurations carried in EncryptedExtensions.
    pub struct EchRetryConfigs else Error {
        /// Declared byte length of the following data.
        length: u16 be where (1..=65535, else Error::Length) covers {
            /// Server encryption configurations in wire order.
            configs: list(EchConfig),
        },
    }
}

layout! {
    /// ech_outer_extensions data in an encoded ClientHelloInner.
    pub struct EchOuterExtensions else Error {
        /// Declared byte length of the following data.
        length: u8 where (2..=254, else Error::Length)
            where { length.is_multiple_of(2), else Error::Length } covers {
            /// Extension types copied from the outer client hello.
            types: list(u16 be),
        },
    }
}

layout! {
    /// A response in an OCSP multi list may be empty for a certificate
    /// without a response, RFC 6961 section 2.2.
    pub struct OptionalOcspResponse else Error {
        /// Span of the encoded OCSP response.
        response: bytes(Uint24),
    }
}

layout! {
    /// The OCSP multi CertificateStatus body after its status type.
    pub struct MultipleOcspResponses else Error {
        /// Per-certificate OCSP responses in wire order.
        responses: List24<OptionalOcspResponse>
            where { !responses.span.is_empty(), else Error::Length },
    }
}

layout! {
    /// One supplemental_data item, RFC 4680 section 2.
    pub struct SupplementalDataEntry else Error {
        /// Numeric identifier of the supplemental data format.
        data_type: u16 be,
        /// Span of the opaque wire data.
        data: bytes(u16 be),
    }
}

layout! {
    /// SupplementalData, RFC 4680 section 2.
    pub struct SupplementalData else Error {
        /// Supplemental data records in wire order.
        entries: List24<SupplementalDataEntry>
            where { !entries.span.is_empty(), else Error::Length },
    }
}

#[cfg(test)]
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;

#[cfg(test)]
mod tests {

    #[test]
    fn byte_parsers_stay_stopped() {
        fn stopped<P: Parse + Bytewise>(mut parser: P, first: u8, later: u8) {
            parser.byte(first);
            assert!(parser.full());
            assert!(parser.next().is_some());
            parser.byte(later);
            assert!(parser.full());
            assert!(parser.next().is_none());
        }
        for first in 0..=u8::MAX {
            for later in 0..=u8::MAX {
                stopped(ChangeCipherSpec::parser(), first, later);
                stopped(KeyUpdate::parser(), first, later);
                stopped(MaxFragmentLength::parser(), first, later);
                stopped(HeartbeatMode::parser(), first, later);
                stopped(PaddingByte::parser(), first, later);
            }
        }
    }
    use super::drive::{Kept, Tree, emit_in};
    use super::*;
    use core::fmt::Debug;
    use fictionet_core::Piece;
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

    fn read<'wire, L: Layout<'wire>>(chunks: &[&[u8]]) -> Result<Vec<L::Value>, Error>
    where
        L::Error: Into<Error>,
    {
        let mut parser = L::parser();
        let mut found = Vec::new();
        let mut done = false;
        for chunk in chunks {
            let mut piece = Piece::new(*chunk);
            parser.step(Time(7), &mut piece);
            while let Some(output) = parser.next() {
                let output = output.map_err(|error| Into::<L::Error>::into(error).into())?;
                assert!(!done);
                done = output.is_last();
                found.push(output.found());
            }
            assert!(piece.is_empty(), "one message consumes all its input");
        }
        parser
            .end()
            .map_err(|error| Into::<L::Error>::into(error).into())?;
        while let Some(output) = parser.next() {
            let output = output.map_err(|error| Into::<L::Error>::into(error).into())?;
            assert!(!done);
            done = output.is_last();
            found.push(output.found());
        }
        assert!(parser.end().is_ok());
        let mut empty = Piece::new([]);
        assert!(parser.step(Time(7), &mut empty).is_none());
        assert!(parser.next().is_none());
        Ok(found)
    }

    fn one<'wire, L: Layout<'wire>>(bytes: &[u8]) -> Result<L::Value, Error>
    where
        L::Error: Into<Error>,
    {
        let values = read::<L>(&[bytes])?;
        match values.as_slice() {
            [value] => Ok(*value),
            _ => Err(Error::Count),
        }
    }

    fn write<'wire, L: Layout<'wire>>(
        value: &L::Value,
        bytes: &'wire [u8],
        room: usize,
    ) -> Result<Vec<u8>, Error>
    where
        L::Error: Into<Error>,
    {
        if room == 0 {
            return Err(Error::Length);
        }
        Ok(emit_in(L::emitter(value, bytes).map_err(Into::into)?, room))
    }

    fn fields<'wire, L: Layout<'wire>>(value: &L::Value, bytes: &[u8]) -> Vec<(Vec<Name>, Kept)> {
        let mut tree = Tree::default();
        L::show(value, Name::Is("message"), 0, bytes, &mut tree);
        tree.closed();
        tree.leaves
            .into_iter()
            .map(|leaf| (leaf.path, leaf.value))
            .collect()
    }

    fn check<L, V, E>(value: V, source: &[u8]) -> Result<(Vec<u8>, V), Error>
    where
        L: for<'wire> Layout<'wire, Value = V, Error = E>,
        V: Copy + Debug + PartialEq,
        E: Into<Error>,
    {
        let bytes = write::<L>(&value, source, 4096)?;
        assert_eq!(L::size(&value), bytes.len());
        for room in [1, 2, 7] {
            assert_eq!(write::<L>(&value, source, room)?, bytes);
        }
        let decoded = one::<L>(&bytes)?;
        // Payload handles refer to different sources; compare the named
        // fields and the bytes they denote rather than their positions.
        assert_eq!(fields::<L>(&decoded, &bytes), fields::<L>(&value, source));
        assert_eq!(write::<L>(&decoded, &bytes, 7)?, bytes);
        for cut in 0..=bytes.len() {
            assert_eq!(read::<L>(&[&bytes[..cut], &bytes[cut..]])?, [decoded]);
        }
        let chunks: Vec<_> = bytes.chunks(1).collect();
        if !chunks.is_empty() {
            assert_eq!(read::<L>(&chunks)?, [decoded]);
        }
        // Handles now refer to wire positions, so equality is literal.
        assert_eq!(one::<L>(&write::<L>(&decoded, &bytes, 1)?)?, decoded);
        Ok((bytes, decoded))
    }

    fn list<'wire, L: Layout<'wire>>(
        values: &[L::Value],
        source: &'wire [u8],
    ) -> Result<Vec<u8>, Error>
    where
        L::Error: Into<Error>,
    {
        let mut bytes = Vec::new();
        for value in values {
            bytes.extend(write::<L>(value, source, 7)?);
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
        Ok(check::<Extension, _, _>(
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

    fn leaves_next_message<'wire, L: Layout<'wire>>(bytes: &[u8]) -> Result<(), Error>
    where
        L::Value: Debug + PartialEq,
        L::Error: Into<Error>,
    {
        let expected = one::<L>(bytes)?;
        let joined = [bytes, bytes].concat();
        let mut piece = Piece::new(joined.as_slice());
        let mut parser = L::parser();
        for remaining in [bytes.len(), 0] {
            assert!(parser.step(Time(7), &mut piece).is_some());
            assert_eq!(piece.len(), remaining);
            assert!(parser.step(Time(7), &mut piece).is_none());
            assert_eq!(piece.len(), remaining);
            parser
                .end()
                .map_err(|error| Into::<L::Error>::into(error).into())?;
            let found = parser
                .next()
                .ok_or(Error::Count)?
                .map_err(|error| Into::<L::Error>::into(error).into())?;
            assert!(found.is_last());
            assert_eq!(found.found(), expected);
            assert!(parser.next().is_none());
            assert!(parser.step(Time(7), &mut piece).is_none());
            assert_eq!(piece.len(), remaining);
            parser.reset();
        }
        Ok(())
    }

    #[test]
    fn completed_parsers_leave_the_next_message_in_the_source() -> Result<(), Error> {
        let raw = extensions()?;
        let wire = write::<Extensions>(
            &Extensions {
                entries: List::new(span(&raw), 2),
            },
            &raw,
            7,
        )?;
        leaves_next_message::<Extensions>(&wire)?;
        leaves_next_message::<Extensions>(&write::<Extensions>(&Extensions::EMPTY, &[], 7)?)?;
        let raw = [0, 0, 1, 0x30];
        let wire = write::<List24<CertificateEntry12>>(&List::new(span(&raw), 1), &raw, 7)?;
        leaves_next_message::<List24<CertificateEntry12>>(&wire)?;
        leaves_next_message::<List24<CertificateEntry12>>(&write::<List24<CertificateEntry12>>(
            &List::EMPTY,
            &[],
            7,
        )?)?;
        let wire = write::<HandshakeHeader>(
            &HandshakeHeader {
                kind: 11,
                length: 257,
            },
            &[],
            7,
        )?;
        leaves_next_message::<HandshakeHeader>(&wire)
    }

    fn error_leaves_source<'wire, L: Layout<'wire>>(malformed: &[u8], valid: &[u8])
    where
        L::Error: Into<Error>,
    {
        let mut parser = L::parser();
        parser.step(Time(7), &mut Piece::new(malformed));
        let mut next = Piece::new(valid);
        assert!(parser.step(Time(7), &mut next).is_none());
        assert_eq!(next.len(), valid.len());
        assert!(matches!(parser.next(), Some(Err(_))));
        assert!(parser.next().is_none());
        assert!(parser.step(Time(7), &mut next).is_none());
        assert_eq!(next.len(), valid.len());
        parser.reset();
        parser.step(Time(7), &mut next);
        assert!(next.is_empty());
        assert!(matches!(parser.next(), Some(Ok(Fed::Last(_)))));
    }

    #[test]
    fn errors_stay_stopped_until_reset() -> Result<(), Error> {
        let entry = extension(65535, &[])?;
        let mut duplicate = u16::try_from(entry.len().checked_mul(2).ok_or(Error::Length)?)
            .map_err(|_| Error::Length)?
            .to_be_bytes()
            .to_vec();
        duplicate.extend_from_slice(&entry);
        duplicate.extend_from_slice(&entry);
        let valid = write::<Extensions>(
            &Extensions {
                entries: List::new(span(&entry), 1),
            },
            &entry,
            7,
        )?;
        error_leaves_source::<Extensions>(&duplicate, &valid);
        let valid = write::<List24<CertificateEntry12>>(&List::EMPTY, &[], 7)?;
        error_leaves_source::<List24<CertificateEntry12>>(&[0, 0, 1, 0], &valid);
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
            assert_eq!(header.length, independent.len);
            assert_eq!(header.legacy_version, independent.version.0);
            assert_eq!(header.content_type, independent.record_type.0);
            let (_, independent) =
                tls_parser::parse_tls_raw_record(&bytes).map_err(|_| Error::Value)?;
            assert_eq!(read.fragment, independent.data);
        }
        for length in [1, 17, 16640] {
            let source = vec![0xa5; length];
            let (bytes, _) = check::<Ciphertext13, _, _>(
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
            assert!(
                RecordHeader::emitter(
                    &RecordHeader {
                        content_type: kind,
                        legacy_version: 0x0303,
                        length: 0,
                    },
                    &[]
                )
                .is_err()
            );
        }
        assert!(one::<RecordHeader>(&[22, 3, 3, 0x48, 1]).is_err());
        assert!(one::<Ciphertext13>(&[22, 3, 3, 0, 1, 0]).is_err());
        assert!(one::<Ciphertext13>(&[23, 3, 1, 0, 1, 0]).is_err());
        assert!(one::<Ciphertext13>(&[23, 3, 3, 0, 0]).is_err());
        assert!(one::<Ciphertext13>(&[23, 3, 3, 0x41, 1]).is_err());
    }

    #[test]
    fn header_and_handshake_lengths_roundtrip() -> Result<(), Error> {
        for length in [0, 1, 255, 256, 65535, 65536, 0xff_ffff] {
            check::<Uint24, _, _>(length, &[])?;
            check::<HandshakeHeader, _, _>(HandshakeHeader { kind: 11, length }, &[])?;
        }
        assert!(Uint24::emitter(&0x100_0000, &[]).is_err());
        for length in [0, 1, 15, 256] {
            let source = vec![0x16; length];
            let wire = handshake(20, &source)?;
            prefixed(&wire[1..], 3)?;
        }
        for kind in [20, 21, 22, 23, 24] {
            check::<RecordHeader, _, _>(
                RecordHeader {
                    content_type: kind,
                    legacy_version: 0x0303,
                    length: 18432,
                },
                &[],
            )?;
        }
        Ok(())
    }

    #[test]
    fn alerts_and_cipher_changes_preserve_their_fields() -> Result<(), Error> {
        for level in [1, 2] {
            for description in [0, 10, 20, 22, 40, 42, 47, 70, 80, 109, 110, 120, 121] {
                let (bytes, own) = check::<Alert, _, _>(Alert { level, description }, &[])?;
                let (_, independent) =
                    tls_parser::parse_tls_message_alert(&bytes).map_err(|_| Error::Value)?;
                let tls_parser::TlsMessage::Alert(independent) = independent else {
                    return Err(Error::Value);
                };
                assert_eq!(own.level, independent.severity.0);
                assert_eq!(own.description, independent.code.0);
            }
        }
        check::<ChangeCipherSpec, _, _>(ChangeCipherSpec { value: 1 }, &[])?;
        for value in [0, 2, 255] {
            assert!(one::<ChangeCipherSpec>(&[value]).is_err());
            assert!(one::<Alert>(&[value, 0]).is_err() || value == 2);
        }
        Ok(())
    }

    #[test]
    fn empty_handshake_bodies_finish_without_input() -> Result<(), Error> {
        check::<HelloRequest, _, _>(HelloRequest { empty: [] }, &[])?;
        check::<ServerHelloDone, _, _>(ServerHelloDone { empty: [] }, &[])?;
        check::<EndOfEarlyData, _, _>(EndOfEarlyData { empty: [] }, &[])?;
        check::<ClientImplicitKeyExchange, _, _>(ClientImplicitKeyExchange { empty: [] }, &[])?;
        check::<EmptyExtension, _, _>(EmptyExtension { empty: [] }, &[])?;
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
        let (bytes, value) = check::<Extensions, _, _>(value, &raw)?;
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
        let mut tree = Tree::default();
        fictionet_codec::view::read(&mut Extensions::parser(), &bytes, 0, &mut tree)?;
        tree.closed();
        let shown: Vec<_> = tree
            .leaves
            .iter()
            .filter_map(|leaf| match (leaf.path.last(), &leaf.value) {
                (Some(Name::Is("kind")), Kept::Number(kind)) => {
                    Some(u16::try_from(*kind).map_err(|_| Error::Value))
                }
                _ => None,
            })
            .collect::<Result<_, _>>()?;
        assert_eq!(shown, kinds);
        Ok(())
    }

    #[test]
    fn extension_types_cannot_repeat_and_reset_clears_history() -> Result<(), Error> {
        for kind in [0, 63, 64, 0xaaaa, 65535] {
            let entry = extension(kind, &[])?;
            let duplicate = [entry.as_slice(), entry.as_slice()].concat();
            let value = Extensions {
                entries: List::new(span(&duplicate), 2),
            };
            assert!(matches!(
                Extensions::emitter(&value, &duplicate),
                Err(Error::DuplicateExtension)
            ));
            let mut bytes = u16::try_from(duplicate.len())
                .map_err(|_| Error::Length)?
                .to_be_bytes()
                .to_vec();
            bytes.extend(duplicate);
            for cut in 0..=bytes.len() {
                assert_eq!(
                    read::<Extensions>(&[&bytes[..cut], &bytes[cut..]]).err(),
                    Some(Error::DuplicateExtension)
                );
            }
            let valid = Extensions {
                entries: List::new(span(&entry), 1),
            };
            let bytes = write::<Extensions>(&valid, &entry, 7)?;
            let mut parser = Extensions::parser();
            for _ in 0..3 {
                let mut piece = Piece::new(bytes.as_slice());
                assert!(parser.step(Time(7), &mut piece).is_some());
                assert!(matches!(parser.next(), Some(Ok(Fed::Last(_)))));
                assert!(piece.is_empty());
                let mut again = Piece::new(bytes.as_slice());
                assert!(parser.step(Time(7), &mut again).is_none());
                assert!(parser.next().is_none());
                assert_eq!(again.len(), bytes.len());
                parser.reset();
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
            let block = write::<Extensions>(&extension_value, &source, 7)?;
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
            check::<ClientHello13, _, _>(hello, &source)?;
            agree_server_hello12(common.random, session_id, block_span, &source)?;
            check::<ServerHello13, _, _>(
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
            let (bytes, parsed) = check::<ClientHello12, _, _>(value, source)?;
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
            let (bytes, own) = check::<ServerHello12, _, _>(server, source)?;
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
        let mut parser = ClientHello12::parser();
        parser.step(Time(7), &mut Piece::new(bytes.as_slice()));
        assert!(matches!(parser.next(), Some(Err(Error::Length))));
        let mut parser = ClientHello13::parser();
        parser.step(Time(7), &mut Piece::new(bytes.as_slice()));
        assert!(matches!(parser.next(), Some(Err(Error::Length))));
        let mut parser = ServerHello12::parser();
        parser.step(Time(7), &mut Piece::new(bytes.as_slice()));
        assert!(matches!(parser.next(), Some(Err(Error::Length))));
        let mut parser = ServerHello13::parser();
        parser.step(Time(7), &mut Piece::new(bytes.as_slice()));
        assert!(matches!(parser.next(), Some(Err(Error::Length))));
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
        assert!(ClientHello13::emitter(&hello, &source).is_err());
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
            assert!(ClientHello13::emitter(&value, &pool).is_err());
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
            check::<CertificateEntry12, _, _>(entry, &source)?;
            let raw = list::<CertificateEntry12>(&vec![entry; count], &source)?;
            let value = Certificate12 {
                certificates: List::new(span(&raw), count),
            };
            let (bytes, own) = check::<Certificate12, _, _>(value, &raw)?;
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
            check::<CertificateEntry13, _, _>(entry, &source)?;
            let raw = list::<CertificateEntry13>(&vec![entry; count], &source)?;
            let mut pool = raw.clone();
            let context = put(&mut pool, &[0x51; 4]);
            let cert = Certificate13 {
                request_context: context,
                certificates: List::new(span(&raw), count),
            };
            let (bytes, own) = check::<Certificate13, _, _>(cert, &pool)?;
            let chain_at = 1 + own.request_context.len();
            prefixed(&bytes[chain_at..], 3)?;
            assert_eq!(own.certificates.count, count);
            let mut tree = Tree::default();
            fictionet_codec::view::read(&mut Certificate13::parser(), &bytes, 0, &mut tree)?;
            tree.closed();
            let shown = tree
                .leaves
                .iter()
                .filter(|leaf| {
                    leaf.path.contains(&Name::Is("certificate"))
                        && leaf.path.last() == Some(&Name::Is("bytes"))
                })
                .count();
            assert_eq!(shown, count);
        }
        assert!(one::<Certificate12>(&[0, 0, 3, 0, 0, 0]).is_err());
        assert!(one::<Certificate13>(&[0, 0, 0, 3, 0, 0, 1]).is_err());
        Ok(())
    }

    #[test]
    fn signatures_finished_hashes_and_tickets_roundtrip() -> Result<(), Error> {
        for length in [1, 12, 32, 48, 64] {
            let source = vec![0x6b; length];
            let bytes_span = span(&source);
            check::<CertificateVerify, _, _>(
                CertificateVerify {
                    algorithm: 0x0804,
                    signature: bytes_span,
                },
                &source,
            )?;
            let (body, own) = check::<Finished, _, _>(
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
            check::<MessageHash, _, _>(MessageHash { hash: bytes_span }, &source)?;
            check::<NewSessionTicket12, _, _>(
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
            check::<NewSessionTicket13, _, _>(ticket, &source)?;
            assert!(
                NewSessionTicket13::emitter(
                    &NewSessionTicket13 {
                        lifetime: 604_801,
                        ..ticket
                    },
                    &source
                )
                .is_err()
            );
            assert!(
                NewSessionTicket13::emitter(
                    &NewSessionTicket13 {
                        ticket: Span::EMPTY,
                        ..ticket
                    },
                    &source
                )
                .is_err()
            );
        }
        Ok(())
    }

    #[test]
    fn key_updates_roundtrip() -> Result<(), Error> {
        for request_update in [0, 1] {
            let (body, own) = check::<KeyUpdate, _, _>(KeyUpdate { request_update }, &[])?;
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
            assert!(one::<KeyUpdate>(&[request]).is_err());
        }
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
            let (bytes, own) = check::<ServerDhParameters, _, _>(dh, &source)?;
            let (tail, other) = tls_parser::parse_dh_params(&bytes).map_err(|_| Error::Value)?;
            assert_eq!(tail, []);
            assert_eq!(own.prime.of(&bytes), Some(other.dh_p));
            assert_eq!(own.generator.of(&bytes), Some(other.dh_g));
            assert_eq!(own.public_key.of(&bytes), Some(other.dh_ys));
            let signed = CertificateVerify {
                algorithm: 0x0401,
                signature: data,
            };
            check::<ServerDhKeyExchange, _, _>(
                ServerDhKeyExchange {
                    parameters: dh,
                    signed,
                },
                &source,
            )?;
            check::<ServerAnonymousDhKeyExchange, _, _>(
                ServerAnonymousDhKeyExchange { parameters: dh },
                &source,
            )?;
            let ecdh = ServerEcdhParameters {
                curve_type: 3,
                named_group: 0x001d,
                public_key: data,
            };
            check::<ServerEcdhParameters, _, _>(ecdh, &source)?;
            check::<ServerEcdhKeyExchange, _, _>(
                ServerEcdhKeyExchange {
                    parameters: ecdh,
                    signed,
                },
                &source,
            )?;
            check::<ServerAnonymousEcdhKeyExchange, _, _>(
                ServerAnonymousEcdhKeyExchange { parameters: ecdh },
                &source,
            )?;
            check::<ClientRsaKeyExchange, _, _>(
                ClientRsaKeyExchange {
                    encrypted_premaster_secret: data,
                },
                &source,
            )?;
            check::<ClientDhKeyExchange, _, _>(ClientDhKeyExchange { public_key: data }, &source)?;
            check::<ClientEcdhKeyExchange, _, _>(
                ClientEcdhKeyExchange { public_key: data },
                &source,
            )?;
            check_psk_key_exchange(dh, ecdh, data, &source)?;
        }
        assert!(one::<ServerDhParameters>(&[0, 0]).is_err());
        assert!(one::<ClientDhKeyExchange>(&[0, 0]).is_err());
        assert!(one::<ClientEcdhKeyExchange>(&[0]).is_err());
        for curve_type in [0, 1, 2, 4, 255] {
            assert!(one::<ServerEcdhParameters>(&[curve_type, 0, 29, 1, 4]).is_err());
        }
        Ok(())
    }

    fn check_psk_key_exchange(
        dh: ServerDhParameters,
        ecdh: ServerEcdhParameters,
        data: Span,
        source: &[u8],
    ) -> Result<(), Error> {
        check::<ServerPskKeyExchange, _, _>(
            ServerPskKeyExchange {
                identity_hint: data,
            },
            source,
        )?;
        check::<ServerDhePskKeyExchange, _, _>(
            ServerDhePskKeyExchange {
                identity_hint: data,
                parameters: dh,
            },
            source,
        )?;
        check::<ServerEcdhePskKeyExchange, _, _>(
            ServerEcdhePskKeyExchange {
                identity_hint: data,
                parameters: ecdh,
            },
            source,
        )?;
        check::<ClientPskKeyExchange, _, _>(ClientPskKeyExchange { identity: data }, source)?;
        check::<ClientDhePskKeyExchange, _, _>(
            ClientDhePskKeyExchange {
                identity: data,
                public_key: data,
            },
            source,
        )?;
        check::<ClientRsaPskKeyExchange, _, _>(
            ClientRsaPskKeyExchange {
                identity: data,
                encrypted_premaster_secret: data,
            },
            source,
        )?;
        check::<ClientEcdhePskKeyExchange, _, _>(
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
            check::<DistinguishedName, _, _>(DistinguishedName { name }, &source)?;
            let authority_data =
                list::<DistinguishedName>(&vec![DistinguishedName { name }; count], &source)?;
            let authorities = put(&mut source, &authority_data);
            let request = CertificateRequest12 {
                certificate_types: List::new(types, count),
                signature_algorithms: List::new(algorithms, 2),
                authorities: List::new(authorities, count),
            };
            let (bytes, own) = check::<CertificateRequest12, _, _>(request, &source)?;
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
            check::<CertificateRequest13, _, _>(request, &source)?;
            check::<EncryptedExtensions, _, _>(
                EncryptedExtensions {
                    extensions: request.extensions,
                },
                &source,
            )?;
        }
        assert!(one::<CertificateRequest12>(&[0]).is_err());
        assert!(one::<CertificateRequest12>(&[1, 1, 0, 1, 4]).is_err());
        assert!(one::<CertificateRequest13>(&[0, 0, 0]).is_err());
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
            Other::RecordSizeLimit(limit) => assert_eq!(one::<RecordSizeLimit>(body)?.limit, limit),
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
                assert_eq!(one::<EarlyDataLimit>(body)?.max_early_data_size, limit);
            }
            Other::SupportedVersions(versions) if body.len() == 2 => {
                let own = one::<SelectedVersion>(body)?;
                assert_eq!(
                    versions.iter().map(|v| v.0).collect::<Vec<_>>(),
                    [own.version]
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
            check::<HostName, _, _>(HostName { name }, &source)?;
            check::<ServerName, _, _>(host, &source)?;
            let raw = list::<ServerName>(&[host], &source)?;
            let names = put(&mut source, &raw);
            let (body, _) = check::<ServerNames, _, _>(
                ServerNames {
                    names: List::new(names, 1),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(0, &body)?;
            let protocol = ProtocolName { name };
            check::<ProtocolName, _, _>(protocol, &source)?;
            let raw = list::<ProtocolName>(&[protocol, protocol], &source)?;
            let protocols = put(&mut source, &raw);
            let (body, _) = check::<ProtocolNames, _, _>(
                ProtocolNames {
                    protocols: List::new(protocols, 2),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(16, &body)?;
            let raw = list::<ProtocolName>(&[protocol], &source)?;
            let protocols = put(&mut source, &raw);
            let (body, _) = check::<SelectedProtocol, _, _>(
                SelectedProtocol {
                    protocols: List::new(protocols, 1),
                },
                &source,
            )?;
            agree_extension(16, &body)?;
            let (body, _) = check::<SessionTicket, _, _>(SessionTicket { ticket: name }, &source)?;
            agree_extension(35, &body)?;
            let (body, _) = check::<RenegotiationInfo, _, _>(
                RenegotiationInfo {
                    renegotiated_connection: name,
                },
                &source,
            )?;
            agree_extension(0xff01, &body)?;
            check::<Cookie, _, _>(Cookie { cookie: name }, &source)?;
            check::<SelectedCertificateType, _, _>(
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
        let (body, _) = check::<Algorithms, _, _>(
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
        let (body, _) = check::<PointFormats, _, _>(
            PointFormats {
                formats: List::new(span(&raw), 3),
            },
            &raw,
        )?;
        prefixed(&body, 1)?;
        agree_extension(11, &body)?;
        let (body, _) = check::<CertificateTypes, _, _>(
            CertificateTypes {
                types: List::new(span(&raw), 3),
            },
            &raw,
        )?;
        for kind in [19, 20] {
            agree_extension(kind, &body)?;
        }
        for code in 1..=4 {
            let (body, _) = check::<MaxFragmentLength, _, _>(MaxFragmentLength { code }, &[])?;
            agree_extension(1, &body)?;
        }
        for mode in [1, 2] {
            let (body, _) = check::<HeartbeatMode, _, _>(HeartbeatMode { mode }, &[])?;
            agree_extension(15, &body)?;
        }
        for limit in [64, 1024, 16384, 16385, 65535] {
            let (body, _) = check::<RecordSizeLimit, _, _>(RecordSizeLimit { limit }, &[])?;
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
            let (body, _) = check::<SupportedVersions, _, _>(
                SupportedVersions {
                    versions: List::new(versions, count),
                },
                &source,
            )?;
            prefixed(&body, 1)?;
            agree_extension(43, &body)?;
            let (body, _) =
                check::<SelectedVersion, _, _>(SelectedVersion { version: 0x0304 }, &[])?;
            agree_extension(43, &body)?;
            let modes = put(&mut source, &[0, 1, 0x7a]);
            let (body, _) = check::<PskModes, _, _>(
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
            let (body, _) = check::<KeyShare, _, _>(share, &source)?;
            agree_extension(51, &body)?;
            let raw = list::<KeyShare>(&[share], &source)?;
            let shares = put(&mut source, &raw);
            let (body, _) = check::<KeyShares, _, _>(
                KeyShares {
                    shares: List::new(shares, 1),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(51, &body)?;
            check::<KeyShares, _, _>(
                KeyShares {
                    shares: List::EMPTY,
                },
                &[],
            )?;
            check::<RetryKeyShare, _, _>(RetryKeyShare { selected_group: 29 }, &[])?;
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
            check::<PskIdentity, _, _>(identity, &source)?;
            let raw = list::<PskIdentity>(&vec![identity; count], &source)?;
            let identities = put(&mut source, &raw);
            let binder = PskBinder { binder: data };
            check::<PskBinder, _, _>(binder, &source)?;
            let raw = list::<PskBinder>(&vec![binder; count], &source)?;
            let binders = put(&mut source, &raw);
            let psks = OfferedPsks {
                identities: List::new(identities, count),
                binders: List::new(binders, count),
            };
            let (body, own) = check::<OfferedPsks, _, _>(psks, &source)?;
            assert_eq!(own.identities.count, own.binders.count);
            let after_identities = 2 + number(&body[..2])?;
            prefixed(&body[after_identities..], 2)?;
            agree_extension(41, &body)?;
            assert!(
                OfferedPsks::emitter(
                    &OfferedPsks {
                        binders: List::EMPTY,
                        ..psks
                    },
                    &source
                )
                .is_err()
            );
            check::<SelectedPsk, _, _>(
                SelectedPsk {
                    identity: u16::try_from(count - 1).map_err(|_| Error::Length)?,
                },
                &[],
            )?;
            let (body, _) = check::<EarlyDataLimit, _, _>(
                EarlyDataLimit {
                    max_early_data_size: u32::try_from(count).map_err(|_| Error::Length)? * 1024,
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
            let raw = list::<DistinguishedName>(&vec![name; count], &source)?;
            let authorities = put(&mut source, &raw);
            let (body, _) = check::<CertificateAuthorities, _, _>(
                CertificateAuthorities {
                    authorities: List::new(authorities, count),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(47, &body)?;
            let hash_byte = u8::try_from(count).map_err(|_| Error::Length)?;
            for authority in [
                TrustedAuthority::PreAgreed(EmptyExtension { empty: [] }),
                TrustedAuthority::KeyHash([hash_byte; 20]),
                TrustedAuthority::Name(name),
                TrustedAuthority::CertificateHash([hash_byte; 20]),
            ] {
                check::<TrustedAuthority, _, _>(authority, &source)?;
                let raw = list::<TrustedAuthority>(&vec![authority; count], &source)?;
                let entries = put(&mut source, &raw);
                let (body, _) = check::<TrustedAuthorities, _, _>(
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
            check::<OidFilter, _, _>(filter, &source)?;
            let raw = list::<OidFilter>(&vec![filter; count], &source)?;
            let filters = put(&mut source, &raw);
            let (body, _) = check::<OidFilters, _, _>(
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
        Ok(())
    }

    #[test]
    fn status_extensions_preserve_requests_and_responses() -> Result<(), Error> {
        for count in [1, 2, 3] {
            let mut source = vec![0x30, 0];
            let data = span(&source);
            let responder = ResponderId { id: data };
            check::<ResponderId, _, _>(responder, &source)?;
            let raw = list::<ResponderId>(&vec![responder; count], &source)?;
            let responders = put(&mut source, &raw);
            let request = OcspRequest {
                responders: List::new(responders, count),
                request_extensions: data,
            };
            check::<OcspRequest, _, _>(request, &source)?;
            let (body, _) = check::<StatusRequest, _, _>(StatusRequest::Ocsp(request), &source)?;
            agree_extension(5, &body)?;
            let request_body = write::<OcspRequest>(&request, &source, 7)?;
            let request_data = put(&mut source, &request_body);
            let item = StatusRequestItem {
                status_type: 2,
                request: request_data,
            };
            check::<StatusRequestItem, _, _>(item, &source)?;
            let raw = list::<StatusRequestItem>(&vec![item; count], &source)?;
            let requests = put(&mut source, &raw);
            let (body, _) = check::<StatusRequests, _, _>(
                StatusRequests {
                    requests: List::new(requests, count),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            agree_extension(17, &body)?;
            let response = OcspResponse { response: data };
            check::<OcspResponse, _, _>(response, &source)?;
            let (body, own) =
                check::<CertificateStatus, _, _>(CertificateStatus::Ocsp(response), &source)?;
            let (_, other) = tls_parser::parse_tls_handshake_certificatestatus(&body)
                .map_err(|_| Error::Value)?;
            let CertificateStatus::Ocsp(own) = own else {
                return Err(Error::Value);
            };
            assert_eq!(own.response.of(&body), Some(other.blob));
            let optional = OptionalOcspResponse { response: data };
            check::<OptionalOcspResponse, _, _>(optional, &source)?;
            let raw = list::<OptionalOcspResponse>(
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
            check::<MultipleOcspResponses, _, _>(multiple, &source)?;
            check::<CertificateStatus, _, _>(CertificateStatus::OcspMulti(multiple), &source)?;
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
            let (body, _) = check::<SignedCertificateTimestamp, _, _>(timestamp, &source)?;
            let data = put(&mut source, &body);
            let timestamp = EncodedTimestamp { timestamp: data };
            check::<EncodedTimestamp, _, _>(timestamp, &source)?;
            let raw = list::<EncodedTimestamp>(&[timestamp, timestamp], &source)?;
            let timestamps = put(&mut source, &raw);
            let (body, _) = check::<SignedCertificateTimestamps, _, _>(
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
            let (body, _) = check::<CertificateCompressionAlgorithms, _, _>(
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
            let (body, own) = check::<CompressedCertificate, _, _>(compressed, &source)?;
            prefixed(&body[5..], 3)?;
            assert_eq!(number(&body[2..5])?, own.uncompressed_length as usize);
            let credential = DelegatedCredential {
                valid_time: 604_800,
                certificate_verify_algorithm: 0x0403,
                subject_public_key_info: data,
                algorithm: 0x0804,
                signature: data,
            };
            let (body, _) = check::<DelegatedCredential, _, _>(credential, &source)?;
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
            check::<EchOuter, _, _>(outer, &source)?;
            let (body, _) =
                check::<EncryptedClientHello, _, _>(EncryptedClientHello::Outer(outer), &source)?;
            agree_extension(0xfe0d, &body)?;
            check::<EncryptedClientHello, _, _>(
                EncryptedClientHello::Inner(EmptyExtension { empty: [] }),
                &[],
            )?;
            check::<EchConfirmation, _, _>(
                EchConfirmation {
                    confirmation: [length; 8],
                },
                &[],
            )?;
            let config = EchConfig {
                version: 0xfe0d,
                contents: data,
            };
            check::<EchConfig, _, _>(config, &source)?;
            let raw = list::<EchConfig>(&[config, config], &source)?;
            let configs = put(&mut source, &raw);
            let (body, _) = check::<EchRetryConfigs, _, _>(
                EchRetryConfigs {
                    configs: List::new(configs, 2),
                },
                &source,
            )?;
            prefixed(&body, 2)?;
            let kinds = put(&mut source, &[0, 10, 0, 51]);
            let (body, _) = check::<EchOuterExtensions, _, _>(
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
            check::<UrlAndHash, _, _>(entry, &source)?;
            let raw = list::<UrlAndHash>(&[entry], &source)?;
            let urls = put(&mut source, &raw);
            for chain_type in [0, 1] {
                let (body, _) = check::<CertificateUrl, _, _>(
                    CertificateUrl {
                        chain_type,
                        urls: List::new(urls, 1),
                    },
                    &source,
                )?;
                prefixed(&body[1..], 2)?;
            }
            let supplemental = SupplementalDataEntry { data_type: 0, data };
            check::<SupplementalDataEntry, _, _>(supplemental, &source)?;
            let raw = list::<SupplementalDataEntry>(&[supplemental, supplemental], &source)?;
            let entries = put(&mut source, &raw);
            let (body, _) = check::<SupplementalData, _, _>(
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
        check::<PaddingByte, _, _>(PaddingByte { zero: 0 }, &[])?;
        for length in [0, 1, 7, 256] {
            let raw = vec![0; length];
            let (body, _) = check::<Padding, _, _>(
                Padding {
                    zeros: List::new(span(&raw), length),
                },
                &raw,
            )?;
            agree_extension(21, &body)?;
        }
        for value in 1..=255 {
            assert!(one::<PaddingByte>(&[value]).is_err());
            assert!(one::<Padding>(&[0, value, 0]).is_err());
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
            let (body, own) = check::<UseSrtp, _, _>(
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
        assert!(one::<Algorithms>(&[0, 0]).is_err());
        assert!(one::<SupportedVersions>(&[0]).is_err());
        assert!(one::<PointFormats>(&[0]).is_err());
        assert!(one::<PskModes>(&[0]).is_err());
        assert!(one::<CertificateTypes>(&[0]).is_err());
        assert!(one::<CertificateCompressionAlgorithms>(&[0]).is_err());
        assert!(one::<ProtocolNames>(&[0, 0]).is_err());
        assert!(one::<SelectedProtocol>(&[0, 0]).is_err());
        assert!(one::<ProtocolName>(&[0]).is_err());
        assert!(one::<HostName>(&[0, 0]).is_err());
        assert!(one::<Cookie>(&[0, 0]).is_err());
        assert!(one::<KeyShare>(&[0, 29, 0, 0]).is_err());
        assert!(one::<PskIdentity>(&[0, 0, 0, 0, 0, 0]).is_err());
        assert!(one::<PskBinder>(&[0]).is_err());
        assert!(one::<CertificateAuthorities>(&[0, 0]).is_err());
        assert!(one::<DistinguishedName>(&[0, 0]).is_err());
        assert!(one::<OidFilter>(&[0, 0, 0]).is_err());
        assert!(one::<ResponderId>(&[0, 0]).is_err());
        assert!(one::<OcspResponse>(&[0, 0, 0]).is_err());
        assert!(one::<StatusRequests>(&[0, 0]).is_err());
        assert!(one::<SignedCertificateTimestamps>(&[0, 0]).is_err());
        assert!(one::<EncodedTimestamp>(&[0, 0]).is_err());
        assert!(one::<EchRetryConfigs>(&[0, 0]).is_err());
        assert!(one::<EchOuterExtensions>(&[0]).is_err());
        assert!(one::<SupplementalData>(&[0, 0, 0]).is_err());
        assert!(one::<MultipleOcspResponses>(&[0, 0, 0]).is_err());
    }

    #[test]
    fn two_byte_lists_cannot_have_odd_lengths() {
        for length in [1, 3, 7, 253, 255] {
            let mut raw = vec![0; usize::from(length) + 1];
            raw[0] = length;
            assert!(one::<SupportedVersions>(&raw).is_err());
            assert!(one::<CertificateCompressionAlgorithms>(&raw).is_err());
            assert!(one::<EchOuterExtensions>(&raw).is_err());
            raw.insert(0, 0);
            assert!(one::<Algorithms>(&raw).is_err());
            assert!(one::<UseSrtp>(&raw).is_err());
        }
    }

    #[test]
    fn selected_protocol_and_server_name_lists_have_one_entry() -> Result<(), Error> {
        let raw = list::<ProtocolName>(
            &[ProtocolName {
                name: Span { start: 0, end: 1 },
            }; 2],
            b"a",
        )?;
        assert!(
            SelectedProtocol::emitter(
                &SelectedProtocol {
                    protocols: List::new(span(&raw), 2)
                },
                &raw
            )
            .is_err()
        );
        let raw = list::<ServerName>(
            &[ServerName::HostName(HostName {
                name: Span { start: 0, end: 1 },
            }); 2],
            b"a",
        )?;
        assert!(
            ServerNames::emitter(
                &ServerNames {
                    names: List::new(span(&raw), 2)
                },
                &raw
            )
            .is_err()
        );
        Ok(())
    }

    #[test]
    fn fixed_extension_values_reject_reserved_discriminants() {
        for code in [0, 5, 255] {
            assert!(one::<MaxFragmentLength>(&[code]).is_err());
        }
        for mode in [0, 3, 255] {
            assert!(one::<HeartbeatMode>(&[mode]).is_err());
        }
        for limit in 0u16..64 {
            assert!(one::<RecordSizeLimit>(&limit.to_be_bytes()).is_err());
        }
        for kind in [2, 3, 255] {
            assert!(one::<EncryptedClientHello>(&[kind]).is_err());
        }
        for version in [0x0301u16, 0x0302, 0x0303, 0x7f1c] {
            assert!(one::<SelectedVersion>(&version.to_be_bytes()).is_err());
        }
    }

    #[test]
    fn framed_values_cannot_end_inside_their_length_or_payload() -> Result<(), Error> {
        let body = [0x31; 19];
        let handshake = handshake(20, &body)?;
        let extension = extension(0xaaaa, &body)?;
        let certificate = write::<Certificate12>(
            &Certificate12 {
                certificates: List::new(Span { start: 0, end: 4 }, 1),
            },
            &[0, 0, 1, 0x30],
            7,
        )?;
        for cut in 0..handshake.len() {
            assert_eq!(
                <Handshake<'_> as fictionet_pz::Read>::read(&handshake[..cut]),
                Err(CUT)
            );
        }
        for cut in 0..extension.len() {
            assert!(one::<Extension>(&extension[..cut]).is_err());
        }
        for cut in 0..certificate.len() {
            assert!(one::<Certificate12>(&certificate[..cut]).is_err());
        }
        let mut malformed = vec![0, 4, 0, 0, 0, 1];
        assert!(one::<Extensions>(&malformed).is_err());
        malformed[1] = 3;
        assert!(one::<Extensions>(&malformed).is_err());
        Ok(())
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
        assert!(
            Extensions::emitter(
                &Extensions {
                    entries: List::new(span(&[0, 0, 0, 0]), 2)
                },
                &[0, 0, 0, 0]
            )
            .is_err()
        );
        assert!(
            Certificate12::emitter(
                &Certificate12 {
                    certificates: List::new(span(&[0, 0, 1, 0x30]), 2),
                },
                &[0, 0, 1, 0x30]
            )
            .is_err()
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
            assert!(UrlAndHash::emitter(&UrlAndHash { padding, ..entry }, url).is_err());
        }
        let raw = list::<UrlAndHash>(&[entry, entry], url)?;
        assert!(
            CertificateUrl::emitter(
                &CertificateUrl {
                    chain_type: 1,
                    urls: List::new(span(&raw), 2)
                },
                &raw
            )
            .is_err()
        );
        check::<CertificateUrl, _, _>(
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
        let (_, decoded) = check::<ServerHello13, _, _>(hello, &versions)?;
        assert!(decoded.is_retry());
        let mut empty = write::<ServerHello13>(&hello, &versions, 4096)?;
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

    #[test]
    fn resetting_a_partial_list_clears_lengths_counts_and_entries() -> Result<(), Error> {
        let raw = extensions()?;
        let value = Extensions {
            entries: List::new(span(&raw), 2),
        };
        let bytes = write::<Extensions>(&value, &raw, 7)?;
        let whole = one::<Extensions>(&bytes)?;
        for cut in 0..bytes.len() {
            let mut parser = Extensions::parser();
            parser.step(
                Time(7),
                &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
            );
            parser.reset();
            let mut piece = Piece::new(bytes.as_slice());
            parser.step(Time(7), &mut piece);
            assert!(matches!(parser.next(), Some(Ok(Fed::Last(value))) if value == whole));
            assert!(piece.is_empty());
        }
        let raw = [0, 0, 1, 0x30];
        let value = List::new(span(&raw), 1);
        let bytes = write::<List24<CertificateEntry12>>(&value, &raw, 7)?;
        let whole = one::<List24<CertificateEntry12>>(&bytes)?;
        for cut in 0..bytes.len() {
            let mut parser = List24::<CertificateEntry12>::parser();
            parser.step(
                Time(7),
                &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
            );
            parser.reset();
            let mut piece = Piece::new(bytes.as_slice());
            parser.step(Time(7), &mut piece);
            assert!(matches!(parser.next(), Some(Ok(Fed::Last(value))) if value == whole));
            assert!(piece.is_empty());
        }
        Ok(())
    }
}

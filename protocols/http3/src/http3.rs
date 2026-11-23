//! HTTP/3 frames, unidirectional stream prefixes, and priority dictionaries.
//!
//! Frame and stream syntax follows RFC 9114 sections 6 and 7. Priority
//! dictionaries use the structured field grammar of RFC 8941 and the members
//! from RFC 9218. `ENABLE_CONNECT_PROTOCOL` follows RFC 9220 section 3.
//! QPACK field sections remain opaque spans.
//!
//! Parsers keep fields, never input buffers. Spans count from the start
//! of the message. Integer widths are retained, including nonminimal
//! encodings. Stream placement, negotiated limits, HTTP field semantics,
//! QPACK tables and connection state belong to the engine.

use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

use fictionet_proto_quic::quic::{Integer, PutInteger, VarInt};

/// Largest QUIC variable-length integer.
pub const MAX_VARINT: u64 = fictionet_proto_quic::quic::MAX_VARINT;
/// Largest frame header, in octets.
pub const MAX_FRAME_HEADER: usize = 16;
/// Maximum number of entries in a SETTINGS frame.
pub const MAX_SETTINGS: usize = 128;
/// Maximum encoded SETTINGS payload, in octets.
pub const MAX_SETTINGS_BYTES: usize = MAX_SETTINGS * 16;
/// Maximum encoded unidirectional stream prefix, in octets.
pub const MAX_STREAM_HEADER: usize = 16;
/// Maximum encoded Priority dictionary size, in octets.
pub const MAX_PRIORITY_BYTES: usize = 4096;
/// Maximum number of dictionary members and parameters accepted by the Priority parser.
pub const MAX_PRIORITY_MEMBERS: usize = 128;
/// Maximum number of inner-list items accepted by the Priority parser.
pub const MAX_PRIORITY_ITEMS: usize = 128;

/// Frame type values used by HTTP/3.
pub mod frame_type {
    /// Request or response body data.
    pub const DATA: u64 = 0;
    /// An encoded field section.
    pub const HEADERS: u64 = 1;
    /// Cancellation of a server push.
    pub const CANCEL_PUSH: u64 = 3;
    /// Settings for the connection.
    pub const SETTINGS: u64 = 4;
    /// The request fields and identifier of a server push.
    pub const PUSH_PROMISE: u64 = 5;
    /// A limit on new requests or pushes during shutdown.
    pub const GOAWAY: u64 = 7;
    /// The largest permitted push identifier.
    pub const MAX_PUSH_ID: u64 = 0x0d;
    /// A priority update for a request stream.
    pub const PRIORITY_UPDATE_REQUEST: u64 = 0x0f_0700;
    /// A priority update for a server push.
    pub const PRIORITY_UPDATE_PUSH: u64 = 0x0f_0701;
}

/// HTTP/3 setting identifiers.
pub mod setting {
    /// Maximum permitted QPACK dynamic table capacity.
    pub const QPACK_MAX_TABLE_CAPACITY: u64 = 1;
    /// Maximum field section size accepted by the peer.
    pub const MAX_FIELD_SECTION_SIZE: u64 = 6;
    /// Maximum number of streams that may block on QPACK state.
    pub const QPACK_BLOCKED_STREAMS: u64 = 7;
    /// Whether the peer supports the extended CONNECT protocol.
    pub const ENABLE_CONNECT_PROTOCOL: u64 = 8;
}

/// HTTP/3 and QPACK application error codes.
pub mod error_code {
    /// Graceful shutdown without an error.
    pub const NO_ERROR: u64 = 0x100;
    /// An unspecific HTTP/3 protocol violation.
    pub const GENERAL_PROTOCOL_ERROR: u64 = 0x101;
    /// An internal endpoint failure.
    pub const INTERNAL_ERROR: u64 = 0x102;
    /// An invalid unidirectional stream or stream prefix.
    pub const STREAM_CREATION_ERROR: u64 = 0x103;
    /// A critical stream closed unexpectedly.
    pub const CLOSED_CRITICAL_STREAM: u64 = 0x104;
    /// A frame is forbidden on its stream or at its position.
    pub const FRAME_UNEXPECTED: u64 = 0x105;
    /// A frame is malformed.
    pub const FRAME_ERROR: u64 = 0x106;
    /// The peer is producing excessive load.
    pub const EXCESSIVE_LOAD: u64 = 0x107;
    /// A stream or push identifier is invalid.
    pub const ID_ERROR: u64 = 0x108;
    /// A setting is malformed, invalid, or duplicated.
    pub const SETTINGS_ERROR: u64 = 0x109;
    /// The control stream omitted its initial SETTINGS frame.
    pub const MISSING_SETTINGS: u64 = 0x10a;
    /// The request was refused before application processing.
    pub const REQUEST_REJECTED: u64 = 0x10b;
    /// The requester or responder cancelled the request.
    pub const REQUEST_CANCELLED: u64 = 0x10c;
    /// The request stream closed before the request was complete.
    pub const REQUEST_INCOMPLETE: u64 = 0x10d;
    /// The HTTP message was malformed.
    pub const MESSAGE_ERROR: u64 = 0x10e;
    /// A CONNECT tunnel failed.
    pub const CONNECT_ERROR: u64 = 0x10f;
    /// The peer should retry with HTTP/1.1.
    pub const VERSION_FALLBACK: u64 = 0x110;
    /// A QPACK field section could not be decoded.
    pub const QPACK_DECOMPRESSION_FAILED: u64 = 0x200;
    /// The QPACK encoder stream carried an invalid instruction.
    pub const QPACK_ENCODER_STREAM_ERROR: u64 = 0x201;
    /// The QPACK decoder stream carried an invalid instruction.
    pub const QPACK_DECODER_STREAM_ERROR: u64 = 0x202;
}

/// HTTP/3 wire parsing or emission error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A codec field had an invalid shape or span.
    Shape(Flaw),
    /// The frame or stream field length was invalid.
    Length,
    /// Input exceeded an implementation limit.
    Limit,
    /// A frame type is forbidden or disagrees with its payload.
    Kind,
    /// The frame carried a stream or push identifier that was invalid for its type.
    Id,
    /// A SETTINGS frame repeated this identifier.
    DuplicateSetting(u64),
    /// A SETTINGS frame used this forbidden HTTP/2 identifier.
    Http2Setting(u64),
    /// A recognized setting carried an invalid value.
    SettingValue,
    /// The Priority dictionary did not follow the structured field grammar.
    Priority,
}

impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        Self::Shape(error)
    }
}

/// Returns whether the value has the reserved HTTP/3 pattern.
#[must_use]
pub const fn is_reserved(value: u64) -> bool {
    value >= 0x21 && value <= MAX_VARINT && (value - 0x21).is_multiple_of(0x1f)
}

const fn allowed_kind(kind: u64) -> bool {
    !matches!(kind, 2 | 6 | 8 | 9)
}

const fn known_kind(kind: u64) -> bool {
    matches!(kind, 0..=9 | 0x0d | 0x0f_0700 | 0x0f_0701)
}

/// Whether a frame of type `kind` can have a payload of `length` octets on
/// the wire (RFC 9114 7.1, 7.2): any length a variable-length integer holds,
/// except that a payload of exactly one variable-length integer
/// (`CANCEL_PUSH`, `GOAWAY`, `MAX_PUSH_ID`) takes one to eight octets. Limits on
/// what a reader keeps are the reader's, not the header's: see
/// [`local_limit`].
const fn allowed_length(kind: u64, length: u64) -> bool {
    !matches!(kind, 3 | 7 | 0x0d) || matches!(length, 1..=8)
}

/// The largest payload this crate's frame reader takes of a type whose
/// payload it reads into a value (`SETTINGS`, `PRIORITY_UPDATE`), or `None` for
/// a type whose payload it only spans or skips (`DATA`, `HEADERS`, `PUSH_PROMISE`
/// field sections, unknown types), which may be as long as the wire allows.
const fn local_limit(kind: u64) -> Option<u64> {
    match kind {
        4 => Some(MAX_SETTINGS_BYTES as u64),
        0x0f_0700 | 0x0f_0701 => Some(MAX_PRIORITY_BYTES as u64 + 8),
        _ => None,
    }
}

/// Two QUIC variable-length integers one after the other, the wire shape of
/// a frame header and of a setting, with the rule each must pass once it is
/// read.
pub trait Pair: Copy {
    /// The value's name in a view.
    fn name() -> &'static str;
    /// The names of the two integers in a view.
    fn fields() -> (&'static str, &'static str);
    /// The value of the two integers.
    fn of(first: VarInt, second: VarInt) -> Self;
    /// The two integers of the value.
    fn parts(&self) -> (VarInt, VarInt);
    /// The rule on the first integer.
    ///
    /// # Errors
    ///
    /// The refusal of `first`.
    fn first(first: VarInt) -> Result<(), Error>;
    /// The rule on the second integer, which may depend on the first.
    ///
    /// # Errors
    ///
    /// The refusal of `second`.
    fn second(first: VarInt, second: VarInt) -> Result<(), Error>;
}

/// Frame type and payload length with their encoded widths (RFC 9114 7.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    /// Wire frame type.
    pub kind: VarInt,
    /// Length of the frame payload, in octets.
    pub length: VarInt,
}
impl Pair for FrameHeader {
    fn name() -> &'static str {
        "FrameHeader"
    }
    fn fields() -> (&'static str, &'static str) {
        ("kind", "length")
    }
    fn of(kind: VarInt, length: VarInt) -> Self {
        Self { kind, length }
    }
    fn parts(&self) -> (VarInt, VarInt) {
        (self.kind, self.length)
    }
    fn first(kind: VarInt) -> Result<(), Error> {
        if allowed_kind(kind.value) {
            Ok(())
        } else {
            Err(Error::Kind)
        }
    }
    fn second(kind: VarInt, length: VarInt) -> Result<(), Error> {
        if allowed_length(kind.value, length.value) {
            Ok(())
        } else {
            Err(Error::Length)
        }
    }
}

/// One setting identifier and its value (RFC 9114 7.2.4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Setting {
    /// Registered or unrecognized setting identifier.
    pub id: VarInt,
    /// Value interpreted according to the identifier.
    pub value: VarInt,
}
impl Pair for Setting {
    fn name() -> &'static str {
        "Setting"
    }
    fn fields() -> (&'static str, &'static str) {
        ("id", "value")
    }
    fn of(id: VarInt, value: VarInt) -> Self {
        Self { id, value }
    }
    fn parts(&self) -> (VarInt, VarInt) {
        (self.id, self.value)
    }
    /// The HTTP/2 identifiers 2 to 5 are refused (RFC 9114 7.2.4.1).
    fn first(id: VarInt) -> Result<(), Error> {
        if matches!(id.value, 2..=5) {
            Err(Error::Http2Setting(id.value))
        } else {
            Ok(())
        }
    }
    /// `ENABLE_CONNECT_PROTOCOL` is 0 or 1 (RFC 9220 3).
    fn second(id: VarInt, value: VarInt) -> Result<(), Error> {
        if id.value != setting::ENABLE_CONNECT_PROTOCOL || value.value <= 1 {
            Ok(())
        } else {
            Err(Error::SettingValue)
        }
    }
}

/// The value a parser's output holds: `None` before the parser gives one,
/// the parser's error if it failed.
///
/// # Errors
///
/// The parser's error.
fn found<T, E>(out: Option<Result<Fed<T>, E>>) -> Result<Option<T>, E> {
    match out {
        None => Ok(None),
        Some(Ok(fed)) => Ok(Some(fed.found())),
        Some(Err(error)) => Err(error),
    }
}

/// Incremental reader for a [`Pair`]: each integer is checked as soon as
/// its last octet is read.
pub struct ReadPair<T> {
    integer: Integer,
    first: Option<VarInt>,
    used: usize,
    done: bool,
    out: Option<Result<Fed<T>, Error>>,
}
impl<T: Pair> ReadPair<T> {
    fn new() -> Self {
        Self {
            integer: Integer::default(),
            first: None,
            used: 0,
            done: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<T>, Error> {
        self.used = self.used.checked_add(1).ok_or(Flaw::Long)?;
        self.integer.byte(byte);
        let Some(number) = found(self.integer.next())? else {
            return Ok(None);
        };
        if let Some(first) = self.first {
            T::second(first, number)?;
            return Ok(Some(T::of(first, number)));
        }
        T::first(number)?;
        self.first = Some(number);
        self.integer.reset();
        Ok(None)
    }
}
impl<T: Pair> Bytewise for ReadPair<T> {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }
}
impl<T: Pair> SM<u8> for ReadPair<T> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl<T> Source<Result<Fed<T>, Error>> for ReadPair<T> {
    fn next(&mut self) -> Option<Result<Fed<T>, Error>> {
        self.out.take()
    }
}
impl<T: Pair> Parse for ReadPair<T> {
    type Out = T;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &T, place: Place<'_>, view: &mut V) {
        show_pair(found, Name::Is(T::name()), place.fed, view);
    }
}
/// The span of `size` octets from position `at`.
const fn span_at(at: usize, size: usize) -> Span {
    Span {
        start: at,
        end: at.saturating_add(size),
    }
}
/// The octets of both integers of `value`.
fn pair_size<T: Pair>(value: &T) -> usize {
    let (first, second) = value.parts();
    VarInt::size(&first).saturating_add(VarInt::size(&second))
}
/// A group over `value` with its two integers inside it.
fn show_pair<T: Pair, V: View>(value: &T, name: Name, at: usize, view: &mut V) {
    let (first, second) = value.parts();
    let (first_name, second_name) = T::fields();
    view.open(name, span_at(at, pair_size(value)));
    VarInt::show(&first, Name::Is(first_name), at, view);
    VarInt::show(
        &second,
        Name::Is(second_name),
        at.saturating_add(VarInt::size(&first)),
        view,
    );
    view.close();
}
/// The emitter of `value`'s two integers, once both pass their rules.
fn pair_emitter<T: Pair>(value: &T) -> Result<Seq<PutInteger, PutInteger>, Error> {
    let (first, second) = value.parts();
    T::first(first)?;
    T::second(first, second)?;
    Ok(Seq::new(
        VarInt::emitter(&first)?,
        VarInt::emitter(&second)?,
    ))
}
impl FrameHeader {
    /// A type of zero and a length of zero, each in one octet.
    pub const EMPTY: Self = Self {
        kind: VarInt::EMPTY,
        length: VarInt::EMPTY,
    };
    /// A reader for one frame header.
    #[must_use]
    pub fn parser() -> ReadPair<Self> {
        ReadPair::new()
    }
    /// An emitter that writes `value`'s two integers in their widths.
    ///
    /// # Errors
    ///
    /// Returns an error if either integer does not fit its width.
    pub fn emitter(value: &Self) -> Result<Seq<PutInteger, PutInteger>, Error> {
        pair_emitter(value)
    }
    /// The octets `value` takes on the wire.
    #[must_use]
    pub fn size(value: &Self) -> usize {
        pair_size(value)
    }
    /// Shows `value` as the group `name` from octet `at`.
    pub fn show<V: View>(value: &Self, name: Name, at: usize, view: &mut V) {
        show_pair(value, name, at, view);
    }
}
impl Setting {
    /// Identifier zero with value zero, each in one octet.
    pub const EMPTY: Self = Self {
        id: VarInt::EMPTY,
        value: VarInt::EMPTY,
    };
    /// A reader for one setting.
    #[must_use]
    pub fn parser() -> ReadPair<Self> {
        ReadPair::new()
    }
    /// An emitter that writes `value`'s identifier and value in their
    /// widths.
    ///
    /// # Errors
    ///
    /// Returns an error if the setting is refused (RFC 9114 7.2.4.1, RFC
    /// 9220 3) or an integer does not fit its width.
    pub fn emitter(value: &Self) -> Result<Seq<PutInteger, PutInteger>, Error> {
        pair_emitter(value)
    }
    /// The octets `value` takes on the wire.
    #[must_use]
    pub fn size(value: &Self) -> usize {
        pair_size(value)
    }
    /// Shows `value` as the group `name` from octet `at`.
    pub fn show<V: View>(value: &Self, name: Name, at: usize, view: &mut V) {
        show_pair(value, name, at, view);
    }
}

/// The settings of a SETTINGS frame: where their octets are and how many
/// settings they hold. Each setting is read from its octets with
/// [`Setting::parser`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettingList {
    /// The octets of every setting, in wire order.
    pub span: Span,
    /// The count of settings.
    pub count: usize,
}
impl SettingList {
    /// No settings.
    pub const EMPTY: Self = Self {
        span: Span::EMPTY,
        count: 0,
    };
    /// The list of `count` settings whose octets are at `span`.
    #[must_use]
    pub const fn new(span: Span, count: usize) -> Self {
        Self { span, count }
    }
}

/// Settings whose wire entries remain in the caller-held payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// Entries in wire order.
    pub entries: SettingList,
}

/// Incremental reader for one SETTINGS payload.
pub struct ReadSettings {
    entry: ReadPair<Setting>,
    ids: [u64; MAX_SETTINGS],
    count: usize,
    used: usize,
    boundary: usize,
    done: bool,
    out: Option<Result<Fed<Settings>, Error>>,
}
impl ReadSettings {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Settings>, Error> {
        let Some(used) = self.used.checked_add(1) else {
            return Err(Error::Limit);
        };
        if used > MAX_SETTINGS_BYTES {
            return Err(Error::Limit);
        }
        self.used = used;
        self.entry.byte(byte);
        if let Some(entry) = found(self.entry.next())? {
            if self
                .ids
                .get(..self.count)
                .ok_or(Error::Limit)?
                .contains(&entry.id.value)
            {
                return Err(Error::DuplicateSetting(entry.id.value));
            }
            let Some(slot) = self.ids.get_mut(self.count) else {
                return Err(Error::Limit);
            };
            *slot = entry.id.value;
            self.count = self.count.checked_add(1).ok_or(Error::Limit)?;
            self.boundary = self.used;
            self.entry.reset();
        }
        Ok(None)
    }
}

impl Bytewise for ReadSettings {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }
}
impl SM<u8> for ReadSettings {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Settings>, Error>> for ReadSettings {
    fn next(&mut self) -> Option<Result<Fed<Settings>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadSettings {
    type Out = Settings;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done {
            return Ok(());
        }
        if self.used != self.boundary {
            return Err(Flaw::Cut.into());
        }
        self.done = true;
        self.out = Some(Ok(Fed::Last(Settings {
            entries: SettingList::new(span_at(0, self.used), self.count),
        })));
        Ok(())
    }
    /// `Settings::parser()`, but for the identifiers past the count: the
    /// reader reads `ids[..count]` only, and a fresh count is zero, so
    /// those are never read before they are written again.
    fn reset(&mut self) {
        self.entry = Setting::parser();
        self.count = 0;
        self.used = 0;
        self.boundary = 0;
        self.done = false;
        self.out = None;
    }
    fn show<V: View>(&self, found: &Settings, place: Place<'_>, view: &mut V) {
        Settings::show(
            found,
            Name::Is("settings"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
impl Settings {
    /// No settings.
    pub const EMPTY: Self = Self {
        entries: SettingList::EMPTY,
    };

    /// A reader for one SETTINGS payload.
    #[must_use]
    pub fn parser() -> ReadSettings {
        ReadSettings {
            entry: Setting::parser(),
            ids: [0; MAX_SETTINGS],
            count: 0,
            used: 0,
            boundary: 0,
            done: false,
            out: None,
        }
    }

    /// An emitter that writes the octets at `value`'s span of `bytes` as
    /// they are, after a check that they hold its count of settings, each
    /// allowed, and nothing else.
    ///
    /// # Errors
    ///
    /// Returns an error if the span is outside `bytes`, a setting is
    /// refused, or the count differs.
    pub fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<PutBytes<'a>, Error> {
        let entries = value.entries.span.of(bytes).ok_or(Flaw::Span)?;
        let mut parser = Self::parser();
        let mut i = 0;
        while i < entries.len() {
            parser.byte(entries[i]);
            i += 1;
        }
        parser.end()?;
        let found = parser.next().ok_or(Flaw::Short)??.found();
        if found.entries.count != value.entries.count {
            return Err(Error::Length);
        }
        Ok(PutBytes::new(entries))
    }

    /// The octets `value` takes on the wire.
    #[must_use]
    pub const fn size(value: &Self) -> usize {
        value.entries.span.len()
    }

    /// `value` with its span moved `by` octets later.
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            entries: SettingList::new(
                value.entries.span.shifted(by).ok_or(Flaw::Long)?,
                value.entries.count,
            ),
        })
    }

    /// Shows `value` as the group `name` from octet `at`, with each setting
    /// inside it, named by its place. Its span counts in `bytes`.
    pub fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, value.entries.span.len()));
        let mut at = at;
        let mut nth = 0usize;
        for item in value.entries.items(bytes) {
            Setting::show(&item, Name::Nth(nth), at, view);
            at = at.saturating_add(Setting::size(&item));
            nth = nth.saturating_add(1);
        }
        view.close();
    }
}

impl SettingList {
    /// The settings, read from `bytes`, which the span counts in.
    #[must_use]
    pub fn items<'a>(&self, bytes: &'a [u8]) -> SettingItems<'a> {
        SettingItems {
            rest: match self.span.of(bytes) {
                Some(entries) => entries,
                None => &[],
            },
            left: self.count,
        }
    }
}

/// The settings of a [`SettingList`], each read from its octets in turn.
pub struct SettingItems<'a> {
    rest: &'a [u8],
    left: usize,
}
impl Iterator for SettingItems<'_> {
    type Item = Setting;
    /// The next setting, or `None` once the count is read or the octets
    /// do not hold another whole allowed setting.
    fn next(&mut self) -> Option<Setting> {
        if self.left == 0 {
            return None;
        }
        let mut parser = Setting::parser();
        let mut used = 0;
        while let Some(&byte) = self.rest.get(used) {
            parser.byte(byte);
            used = used.saturating_add(1);
            if let Some(found) = parser.next() {
                let (Ok(found), Some(rest)) = (found, self.rest.get(used..)) else {
                    break;
                };
                self.rest = rest;
                self.left = self.left.saturating_sub(1);
                return Some(found.found());
            }
        }
        self.left = 0;
        None
    }
}

/// A push identifier and its request fields (RFC 9114 7.2.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PushPromise {
    /// Identifier for this server push.
    pub push_id: VarInt,
    /// Span of the QPACK-encoded request fields.
    pub field_section: Span,
}
impl PushPromise {
    const fn size(&self) -> usize {
        VarInt::size(&self.push_id).saturating_add(self.field_section.len())
    }
    fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<Seq<PutInteger, PutBytes<'a>>, Error> {
        id_then_bytes(self.push_id, self.field_section, bytes)
    }
    fn show<V: View>(&self, at: usize, bytes: &[u8], view: &mut V) {
        show_id_then_bytes(
            ("promise", "push_id", "field_section"),
            self.push_id,
            self.field_section,
            at,
            bytes,
            view,
        );
    }
}
/// Element identifier and the priority field value as encoded (RFC 9218
/// 7.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PriorityUpdate {
    /// Request stream or push identifier.
    pub element: VarInt,
    /// Span of the encoded structured field dictionary.
    pub value: Span,
}
impl PriorityUpdate {
    const fn size(&self) -> usize {
        VarInt::size(&self.element).saturating_add(self.value.len())
    }
    fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<Seq<PutInteger, PutBytes<'a>>, Error> {
        id_then_bytes(self.element, self.value, bytes)
    }
    fn show<V: View>(&self, at: usize, bytes: &[u8], view: &mut V) {
        show_id_then_bytes(
            ("priority update", "element", "value"),
            self.element,
            self.value,
            at,
            bytes,
            view,
        );
    }
}
/// The emitter of an integer and then the octets at `span` of `bytes`.
fn id_then_bytes(
    id: VarInt,
    span: Span,
    bytes: &[u8],
) -> Result<Seq<PutInteger, PutBytes<'_>>, Error> {
    let id = VarInt::emitter(&id)?;
    let octets = span.of(bytes).ok_or(Flaw::Span)?;
    Ok(Seq::new(id, PutBytes::new(octets)))
}
/// A group named `names.0` over an integer named `names.1` and then the
/// octets at `span`, named `names.2`.
fn show_id_then_bytes<V: View>(
    names: (&'static str, &'static str, &'static str),
    id: VarInt,
    span: Span,
    at: usize,
    bytes: &[u8],
    view: &mut V,
) {
    let (group, id_name, bytes_name) = names;
    let id_size = VarInt::size(&id);
    view.open(
        Name::Is(group),
        span_at(at, id_size.saturating_add(span.len())),
    );
    VarInt::show(&id, Name::Is(id_name), at, view);
    let field = span_at(at.saturating_add(id_size), span.len());
    let place = Place {
        input: bytes,
        fed: 0,
        at: field,
    };
    view.field(Name::Is(bytes_name), field, place.bytes(span));
    view.close();
}

/// A payload's variant determines its frame type; unknown types remain
/// visible. `PRIORITY_UPDATE` syntax is decoded separately as a Priority,
/// so a capture can inspect malformed dictionaries too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payload {
    /// Request or response body bytes.
    Data(Span),
    /// A QPACK field section.
    Headers(Span),
    /// Push identifier to cancel.
    CancelPush(VarInt),
    /// Settings for the connection.
    Settings(Settings),
    /// A server-push identifier and its request field section.
    PushPromise(PushPromise),
    /// Identifier limiting new requests or pushes during shutdown.
    Goaway(VarInt),
    /// Largest push identifier permitted by the receiver.
    MaxPushId(VarInt),
    /// Priority data for a request stream.
    PriorityUpdateRequest(PriorityUpdate),
    /// Priority data for a push.
    PriorityUpdatePush(PriorityUpdate),
    /// Span of the opaque payload of an unrecognized frame type.
    Unknown(Span),
}

impl Payload {
    const fn size(&self) -> usize {
        match self {
            Self::Data(s) | Self::Headers(s) | Self::Unknown(s) => s.len(),
            Self::CancelPush(n) | Self::Goaway(n) | Self::MaxPushId(n) => VarInt::size(n),
            Self::Settings(s) => Settings::size(s),
            Self::PushPromise(p) => p.size(),
            Self::PriorityUpdateRequest(p) | Self::PriorityUpdatePush(p) => p.size(),
        }
    }

    const fn fits(&self, kind: u64) -> bool {
        match self {
            Self::Data(_) => kind == 0,
            Self::Headers(_) => kind == 1,
            Self::CancelPush(_) => kind == 3,
            Self::Settings(_) => kind == 4,
            Self::PushPromise(_) => kind == 5,
            Self::Goaway(_) => kind == 7,
            Self::MaxPushId(_) => kind == 0x0d,
            Self::PriorityUpdateRequest(p) => {
                kind == 0x0f_0700 && p.element.value.is_multiple_of(4)
            }
            Self::PriorityUpdatePush(_) => kind == 0x0f_0701,
            Self::Unknown(_) => !known_kind(kind),
        }
    }
}

/// One HTTP/3 frame and its decoded payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// Wire type and payload length, including their encoded widths.
    pub header: FrameHeader,
    /// Decoded fields and spans into the frame bytes.
    pub payload: Payload,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameAt {
    Header,
    Id,
    Bytes,
    Settings,
    Done,
}

/// Incremental reader for one HTTP/3 frame.
pub struct ReadFrame {
    head: ReadPair<FrameHeader>,
    header: FrameHeader,
    integer: Integer,
    id: VarInt,
    settings: ReadSettings,
    at: FrameAt,
    used: usize,
    body: usize,
    start: usize,
    /// Payload octets still to come: up to the largest variable-length
    /// integer, whatever the platform's `usize`.
    left: u64,
    out: Option<Result<Fed<Frame>, Error>>,
}
impl ReadFrame {
    fn finish(&mut self) -> Result<Frame, Error> {
        let bytes = Span {
            start: self.start,
            end: self.used,
        };
        let payload = match self.header.kind.value {
            0 => Payload::Data(bytes),
            1 => Payload::Headers(bytes),
            3 => Payload::CancelPush(self.id),
            4 => Payload::Settings(Settings::shifted(
                {
                    self.settings.end()?;
                    self.settings.next().ok_or(Flaw::Short)??.found()
                },
                self.body,
            )?),
            5 => Payload::PushPromise(PushPromise {
                push_id: self.id,
                field_section: bytes,
            }),
            7 => Payload::Goaway(self.id),
            0x0d => Payload::MaxPushId(self.id),
            0x0f_0700 => Payload::PriorityUpdateRequest(PriorityUpdate {
                element: self.id,
                value: bytes,
            }),
            0x0f_0701 => Payload::PriorityUpdatePush(PriorityUpdate {
                element: self.id,
                value: bytes,
            }),
            _ => Payload::Unknown(bytes),
        };
        self.finish_frame(payload)
    }

    const fn finish_frame(&mut self, payload: Payload) -> Result<Frame, Error> {
        if !payload.fits(self.header.kind.value) {
            return Err(Error::Id);
        }
        self.at = FrameAt::Done;
        Ok(Frame {
            header: self.header,
            payload,
        })
    }
}

/// The QUIC variable-length integer at the start of `bytes` and its width,
/// when all of its octets are there (RFC 9000 section 16): the width is in
/// the first two bits.
fn varint_at(bytes: &[u8]) -> Option<VarInt> {
    if bytes.is_empty() {
        return None;
    }
    let first = bytes[0];
    let width = 1usize << (first >> 6);
    let Some(octets) = bytes.get(..width) else {
        return None;
    };
    let mut value = u64::from(first & 0x3f);
    let mut i = 1;
    while i < octets.len() {
        value = value << 8 | u64::from(octets[i]);
        i += 1;
    }
    Some(VarInt {
        value,
        width: width as u8,
    })
}

impl ReadFrame {
    /// The frame header has been read, ending at `used`: the payload's
    /// reader and, for an empty payload, the frame.
    fn begin(&mut self, header: FrameHeader) -> Result<Option<Frame>, Error> {
        self.header = header;
        if let Some(limit) = local_limit(header.kind.value)
            && header.length.value > limit
        {
            return Err(Error::Limit);
        }
        self.left = header.length.value;
        self.body = self.used;
        self.start = self.used;
        self.at = match header.kind.value {
            3 | 5 | 7 | 0x0d | 0x0f_0700 | 0x0f_0701 => FrameAt::Id,
            4 => FrameAt::Settings,
            _ => FrameAt::Bytes,
        };
        if self.left == 0 {
            if self.at == FrameAt::Id {
                return Err(Error::Length);
            }
            return match self.finish() {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(error),
            };
        }
        Ok(None)
    }

    /// What `byte` does with the outcome of one octet.
    const fn settle(&mut self, outcome: Result<Option<Frame>, Error>) {
        match outcome {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.at = FrameAt::Done;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.at = FrameAt::Done;
                self.out = Some(Err(error));
            }
        }
    }

    /// The frame header read straight from the start of `bytes`, before any
    /// octet of it went to the header parser, when both of its integers are
    /// there and the header's rules pass: the octets taken, with the outcome
    /// the header parser would reach on them. A header refused, or cut,
    /// is left to the octet path (0 taken).
    fn read_header(&mut self, bytes: &[u8]) -> usize {
        let Some(kind) = varint_at(bytes) else {
            return 0;
        };
        let after = usize::from(kind.width);
        let Some(length) = varint_at(fictionet_codec::parse::rest(bytes, after)) else {
            return 0;
        };
        if !allowed_kind(kind.value) || !allowed_length(kind.value, length.value) {
            return 0;
        }
        let used = after + usize::from(length.width);
        self.used = used;
        let outcome = self.begin(FrameHeader { kind, length });
        self.settle(outcome);
        used
    }

    /// The payload octets of a `DATA`, `HEADERS`, `PUSH_PROMISE` field section or
    /// unknown frame taken from `bytes` in one go.
    fn skip_payload(&mut self, bytes: &[u8]) -> usize {
        if self.full()
            || self.at != FrameAt::Bytes
            || matches!(self.header.kind.value, 0x0f_0700 | 0x0f_0701)
        {
            return 0;
        }
        // At most the payload left, which may be more than a `usize` holds.
        let left = if self.left > usize::MAX as u64 {
            usize::MAX
        } else {
            self.left as usize
        };
        let count = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.used));
        if count == 0 {
            return 0;
        }
        let skipped = count - 1;
        self.used = self.used.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped as u64);
        self.byte(bytes[skipped]);
        count
    }

    fn advance_byte(&mut self, byte: u8) -> Result<Option<Frame>, Error> {
        self.used = self.used.checked_add(1).ok_or(Error::Limit)?;
        if self.at == FrameAt::Header {
            self.head.byte(byte);
            if let Some(header) = found(self.head.next())? {
                return self.begin(header);
            }
            return Ok(None);
        }
        self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
        self.payload_byte(byte)?;
        self.finish_byte()
    }

    fn payload_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.at {
            FrameAt::Id => {
                self.integer.byte(byte);
                if let Some(id) = found(self.integer.next())? {
                    self.id = id;
                    self.start = self.used;
                    if matches!(self.header.kind.value, 3 | 7 | 0x0d) && self.left != 0 {
                        return Err(Error::Length);
                    }
                    if self.header.kind.value == 0x0f_0700 && !id.value.is_multiple_of(4) {
                        return Err(Error::Id);
                    }
                    if matches!(self.header.kind.value, 0x0f_0700 | 0x0f_0701)
                        && self.left > MAX_PRIORITY_BYTES as u64
                    {
                        return Err(Error::Limit);
                    }
                    self.at = FrameAt::Bytes;
                } else if self.left == 0 {
                    return Err(Error::Length);
                }
            }
            FrameAt::Settings => {
                // The SETTINGS reader gives its value only at the payload's
                // end (`finish`): what it gives here is a refusal.
                self.settings.byte(byte);
                found(self.settings.next())?;
            }
            FrameAt::Bytes => {
                if matches!(self.header.kind.value, 0x0f_0700 | 0x0f_0701)
                    && !matches!(byte, b'\t' | 0x20..=0x7e)
                {
                    return Err(Error::Priority);
                }
            }
            _ => return Err(Error::Length),
        }
        Ok(())
    }

    fn finish_byte(&mut self) -> Result<Option<Frame>, Error> {
        if self.left == 0 {
            match self.finish() {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(error),
            }
        } else {
            Ok(None)
        }
    }
}

impl Bytewise for ReadFrame {
    fn full(&self) -> bool {
        self.at == FrameAt::Done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        let outcome = self.advance_byte(byte);
        self.settle(outcome);
    }

    /// The header from the slice when the reader is at its start, then the
    /// payload it only spans or skips.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let taken = if !self.full() && self.at == FrameAt::Header && self.used == 0 {
            self.read_header(bytes)
        } else {
            0
        };
        taken + self.skip_payload(fictionet_codec::parse::rest(bytes, taken))
    }
}
impl SM<u8> for ReadFrame {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Frame>, Error>> for ReadFrame {
    fn next(&mut self) -> Option<Result<Fed<Frame>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadFrame {
    type Out = Frame;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.at == FrameAt::Done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    /// `Frame::parser()`, but for the settings' identifiers past their
    /// count, which are never read (see [`ReadSettings`]'s `reset`): it
    /// leaves the 1 KiB of identifiers as they are.
    fn reset(&mut self) {
        self.head = FrameHeader::parser();
        self.header = FrameHeader::EMPTY;
        self.integer = Integer::default();
        self.id = VarInt::EMPTY;
        self.settings.reset();
        self.out = None;
        self.at = FrameAt::Header;
        self.used = 0;
        self.body = 0;
        self.start = 0;
        self.left = 0;
    }
    fn show<V: View>(&self, found: &Frame, place: Place<'_>, view: &mut V) {
        Frame::show_fields(
            *found,
            Name::Is("frame"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
/// Incremental emitter for a validated frame payload.
pub enum PutPayload<'a> {
    /// Bytes copied from the caller-supplied payload.
    Bytes(PutBytes<'a>),
    /// A payload consisting of one variable-length identifier.
    Id(PutInteger),
    /// The push identifier and field section.
    PushPromise(Seq<PutInteger, PutBytes<'a>>),
    /// The element identifier and priority dictionary bytes.
    PriorityUpdate(Seq<PutInteger, PutBytes<'a>>),
}

impl Emit for PutPayload<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Bytes(p) => p.emit(out),
            Self::Id(p) => p.emit(out),
            Self::PushPromise(p) | Self::PriorityUpdate(p) => p.emit(out),
        }
    }
}

impl Frame {
    /// An empty DATA frame.
    pub const EMPTY: Self = Self {
        header: FrameHeader::EMPTY,
        payload: Payload::Data(Span::EMPTY),
    };

    /// A reader for one frame.
    #[must_use]
    pub fn parser() -> ReadFrame {
        ReadFrame {
            head: FrameHeader::parser(),
            header: FrameHeader::EMPTY,
            integer: Integer::default(),
            id: VarInt::EMPTY,
            settings: Settings::parser(),
            out: None,
            at: FrameAt::Header,
            used: 0,
            body: 0,
            start: 0,
            left: 0,
        }
    }

    /// An emitter that writes `value`'s header and then its payload, whose
    /// spans count in `bytes`.
    ///
    /// # Errors
    ///
    /// Returns an error if the payload does not fit the frame type, the
    /// length is not the payload's, a span is outside `bytes`, or a field
    /// is refused.
    pub fn emitter<'a>(
        value: &Self,
        bytes: &'a [u8],
    ) -> Result<Seq<Seq<PutInteger, PutInteger>, PutPayload<'a>>, Error> {
        let header = FrameHeader::emitter(&value.header)?;
        if !value.payload.fits(value.header.kind.value) {
            return Err(Error::Kind);
        }
        if value.header.length.value != value.payload.size() as u64 {
            return Err(Error::Length);
        }
        let payload = match &value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => {
                PutPayload::Bytes(PutBytes::new(s.of(bytes).ok_or(Flaw::Span)?))
            }
            Payload::CancelPush(n) | Payload::Goaway(n) | Payload::MaxPushId(n) => {
                PutPayload::Id(VarInt::emitter(n)?)
            }
            Payload::Settings(s) => PutPayload::Bytes(Settings::emitter(s, bytes)?),
            Payload::PushPromise(p) => PutPayload::PushPromise(p.emitter(bytes)?),
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                let text = p.value.of(bytes).ok_or(Flaw::Span)?;
                if text.len() > MAX_PRIORITY_BYTES {
                    return Err(Error::Priority);
                }
                let mut valid = true;
                for &byte in text {
                    valid &= matches!(byte, b'\t' | 0x20..=0x7e);
                }
                if !valid {
                    return Err(Error::Priority);
                }
                PutPayload::PriorityUpdate(p.emitter(bytes)?)
            }
        };
        Ok(Seq::new(header, payload))
    }

    /// The octets `value` takes on the wire.
    #[must_use]
    pub fn size(value: &Self) -> usize {
        Self::wire_size(value)
    }

    /// `value` with each span moved `by` octets later: a frame read from
    /// position `by` of a longer input, with spans counting in that input.
    ///
    /// # Errors
    ///
    /// Returns [`Flaw::Long`] if a span would end past `usize::MAX`.
    pub fn shifted(mut value: Self, by: usize) -> Result<Self, Flaw> {
        match &mut value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => {
                *s = s.shifted(by).ok_or(Flaw::Long)?;
            }
            Payload::Settings(s) => *s = Settings::shifted(*s, by)?,
            Payload::PushPromise(p) => {
                p.field_section = p.field_section.shifted(by).ok_or(Flaw::Long)?;
            }
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                p.value = p.value.shifted(by).ok_or(Flaw::Long)?;
            }
            Payload::CancelPush(_) | Payload::Goaway(_) | Payload::MaxPushId(_) => {}
        }
        Ok(value)
    }

    /// Shows `value` as the group `name` from octet `at`; its spans count
    /// in `bytes`.
    pub fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(*value, name, at, bytes, view);
    }

    fn wire_size(value: &Self) -> usize {
        FrameHeader::size(&value.header).saturating_add(value.payload.size())
    }
    fn show_fields<V: View>(value: Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        let size = Self::wire_size(&value);
        let header_size = FrameHeader::size(&value.header);
        view.open(name, span_at(at, size));
        FrameHeader::show(&value.header, Name::Is("header"), at, view);
        let at = at.saturating_add(header_size);
        match value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => {
                let span = span_at(at, s.len());
                let place = Place {
                    input: bytes,
                    fed: 0,
                    at: span,
                };
                view.field(Name::Is("payload"), span, place.bytes(s));
                view.close();
            }
            Payload::CancelPush(n) | Payload::Goaway(n) | Payload::MaxPushId(n) => {
                VarInt::show(&n, Name::Is("id"), at, view);
                view.close();
            }
            Payload::Settings(s) => {
                Settings::show(&s, Name::Is("settings"), at, bytes, view);
                view.close();
            }
            Payload::PushPromise(p) => {
                p.show(at, bytes, view);
                view.close();
            }
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                p.show(at, bytes, view);
                view.close();
            }
        }
    }
}

/// The type of a unidirectional stream, followed by an ID only for push.
/// Unknown types use exactly the same prefix as known non-push types.
#[derive(Clone, Copy, Debug, Eq)]
pub struct StreamHeader {
    /// Wire stream type and its encoded width.
    pub kind: VarInt,
    /// Push identifier, present only for a push stream.
    pub push_id: Option<VarInt>,
}

/// Written out: the derived `PartialEq` compares the `Option` field with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for StreamHeader {
    fn eq(&self, other: &Self) -> bool {
        let same_push_id = match (self.push_id, other.push_id) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        self.kind == other.kind && same_push_id
    }
}

/// Incremental reader for a unidirectional stream prefix.
pub struct ReadStreamHeader {
    integer: Integer,
    kind: Option<VarInt>,
    used: usize,
    done: bool,
    out: Option<Result<Fed<StreamHeader>, Flaw>>,
}
impl Default for ReadStreamHeader {
    fn default() -> Self {
        Self::EMPTY
    }
}
impl ReadStreamHeader {
    /// The reader before its first octet.
    const EMPTY: Self = Self {
        integer: VarInt::parser(),
        kind: None,
        used: 0,
        done: false,
        out: None,
    };
    fn advance_byte(&mut self, byte: u8) -> Result<Option<StreamHeader>, Flaw> {
        self.used = self.used.checked_add(1).ok_or(Flaw::Long)?;
        self.integer.byte(byte);
        let Some(number) = found(self.integer.next())? else {
            return Ok(None);
        };
        if let Some(kind) = self.kind {
            return Ok(Some(StreamHeader {
                kind,
                push_id: Some(number),
            }));
        }
        if number.value == 1 {
            self.kind = Some(number);
            self.integer.reset();
            Ok(None)
        } else {
            Ok(Some(StreamHeader {
                kind: number,
                push_id: None,
            }))
        }
    }
}

impl Bytewise for ReadStreamHeader {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }
}
impl SM<u8> for ReadStreamHeader {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<StreamHeader>, Flaw>> for ReadStreamHeader {
    fn next(&mut self) -> Option<Result<Fed<StreamHeader>, Flaw>> {
        self.out.take()
    }
}
impl Parse for ReadStreamHeader {
    type Out = StreamHeader;
    type Error = Flaw;
    fn end(&mut self) -> Result<(), Flaw> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::EMPTY;
    }
    fn show<V: View>(&self, found: &StreamHeader, place: Place<'_>, view: &mut V) {
        StreamHeader::show(found, Name::Is("stream header"), place.fed, view);
    }
}
/// Incremental emitter for a unidirectional stream prefix.
pub enum PutStreamHeader {
    /// The stream type of any stream but push.
    Kind(PutInteger),
    /// The push stream type and then the push identifier.
    Push(Seq<PutInteger, PutInteger>),
}

impl Emit for PutStreamHeader {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Kind(p) => p.emit(out),
            Self::Push(p) => p.emit(out),
        }
    }
}

impl StreamHeader {
    /// A stream of type zero with no push identifier.
    pub const EMPTY: Self = Self {
        kind: VarInt::EMPTY,
        push_id: None,
    };

    /// A reader for one unidirectional stream prefix.
    #[must_use]
    pub const fn parser() -> ReadStreamHeader {
        ReadStreamHeader::EMPTY
    }

    /// An emitter that writes `value`'s type and, for a push stream, its
    /// push identifier.
    ///
    /// # Errors
    ///
    /// Returns [`Flaw::Size`] if a push identifier is present on any type
    /// but push, or missing on push, or an integer does not fit its width.
    pub fn emitter(value: &Self) -> Result<PutStreamHeader, Flaw> {
        let push = value.kind.value == 1;
        let Some(id) = value.push_id else {
            if push {
                return Err(Flaw::Size);
            }
            return Ok(PutStreamHeader::Kind(VarInt::emitter(&value.kind)?));
        };
        if !push {
            return Err(Flaw::Size);
        }
        Ok(PutStreamHeader::Push(Seq::new(
            VarInt::emitter(&value.kind)?,
            VarInt::emitter(&id)?,
        )))
    }

    /// The octets `value` takes on the wire.
    #[must_use]
    pub const fn size(value: &Self) -> usize {
        let size = VarInt::size(&value.kind);
        let Some(id) = &value.push_id else {
            return size;
        };
        size.saturating_add(VarInt::size(id))
    }

    /// Shows `value` as the group `name` from octet `at`.
    pub fn show<V: View>(value: &Self, name: Name, at: usize, view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
        VarInt::show(&value.kind, Name::Is("type"), at, view);
        if let Some(id) = value.push_id {
            VarInt::show(
                &id,
                Name::Is("push id"),
                at.saturating_add(VarInt::size(&value.kind)),
                view,
            );
        }
        view.close();
    }
}

/// Recognized members of a Priority dictionary. Unknown members and
/// parameters are parsed and ignored; the last duplicate member wins.
#[derive(Clone, Copy, Debug, Eq)]
pub struct Priority {
    /// Urgency between zero and seven, when a recognized member was present.
    pub urgency: Option<u8>,
    /// Whether incremental delivery was requested, when a recognized member was present.
    pub incremental: Option<bool>,
}

/// Written out: the derived `Default` builds each field with the standard
/// library's `Option::default`, which Aeneas translates to an axiom.
impl Default for Priority {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Written out: the derived `PartialEq` compares the `Option` fields with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for Priority {
    fn eq(&self, other: &Self) -> bool {
        let same_urgency = match (self.urgency, other.urgency) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        let same_incremental = match (self.incremental, other.incremental) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        same_urgency && same_incremental
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    Member,
    Parameter,
    Item,
    ItemParameter,
}

#[derive(Clone, Copy)]
enum Scalar {
    Integer(i64),
    Boolean(bool),
    Other,
}

#[derive(Clone, Copy)]
enum DictAt {
    Start,
    Comma,
    Key {
        first: u8,
        single: bool,
    },
    Parameter,
    Value,
    Sign,
    Number {
        negative: bool,
        digits: u8,
        whole: i64,
        fraction: Option<u8>,
    },
    Boolean,
    Token,
    Quote,
    Escape,
    Binary {
        remainder: u8,
        padding: u8,
    },
    AfterMember,
    Ows,
    InnerSpace,
    AfterItem,
    Done,
}

/// Incremental reader for a structured Priority dictionary.
pub struct ReadPriority {
    out: Option<Result<Fed<Priority>, Error>>,
    at: DictAt,
    site: Site,
    key: u8,
    members: usize,
    items: usize,
    used: usize,
    value: Priority,
}

const fn key_first(byte: u8) -> bool {
    matches!(byte, b'a'..=b'z' | b'*')
}
const fn key_rest(byte: u8) -> bool {
    key_first(byte) || matches!(byte, b'0'..=b'9' | b'_' | b'-' | b'.')
}

/// Whether `byte` is an ASCII digit.
#[expect(
    clippy::manual_is_ascii_check,
    reason = "u8::is_ascii_digit translates to an axiom."
)]
const fn is_digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9')
}

/// The value of the ASCII digit `byte`. `as` in a `const fn`: Aeneas
/// translates `i64::from(u8)` to an axiom.
const fn digit_value(byte: u8) -> i64 {
    (byte - b'0') as i64
}

/// `whole` with the ASCII digit `byte` appended, or an error when that
/// overflows. Written as one check per step: `Option::and_then` translates
/// to an axiom.
const fn next_whole(whole: i64, byte: u8) -> Result<i64, Error> {
    let Some(times_ten) = whole.checked_mul(10) else {
        return Err(Error::Priority);
    };
    match times_ten.checked_add(digit_value(byte)) {
        Some(next) => Ok(next),
        None => Err(Error::Priority),
    }
}

impl ReadPriority {
    fn scalar(&mut self, scalar: Scalar) {
        if self.site == Site::Member {
            match self.key {
                b'u' => {
                    self.value.urgency = match scalar {
                        Scalar::Integer(n @ 0..=7) => Some(n as u8),
                        _ => None,
                    }
                }
                b'i' => {
                    self.value.incremental = match scalar {
                        Scalar::Boolean(b) => Some(b),
                        _ => None,
                    }
                }
                _ => {}
            }
        }
        self.at = if matches!(self.site, Site::Item | Site::ItemParameter) {
            DictAt::AfterItem
        } else {
            DictAt::AfterMember
        };
    }

    fn key(&mut self, byte: u8) -> Result<(), Error> {
        if !key_first(byte) {
            return Err(Error::Priority);
        }
        self.members = self.members.checked_add(1).ok_or(Error::Limit)?;
        if self.members > MAX_PRIORITY_MEMBERS {
            return Err(Error::Limit);
        }
        self.at = DictAt::Key {
            first: byte,
            single: true,
        };
        Ok(())
    }

    /// A state may finish before this byte, in which case the next state
    /// reads that same byte. Every such transition advances the grammar.
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let mut again = true;
        let mut result = Ok(());
        while again && result.is_ok() {
            match self.transition(byte) {
                Ok(reuse) => again = reuse,
                Err(error) => result = Err(error),
            }
        }
        result
    }

    fn transition(&mut self, byte: u8) -> Result<bool, Error> {
        match self.at {
            DictAt::Start | DictAt::Parameter if byte == b' ' => {}
            DictAt::Start | DictAt::Comma => {
                if matches!(self.at, DictAt::Comma) && matches!(byte, b' ' | b'\t') {
                    return Ok(false);
                }
                self.site = Site::Member;
                self.key(byte)?;
            }
            DictAt::Key { first, single } => return Ok(self.key_byte(byte, first, single)),
            DictAt::Parameter => self.key(byte)?,
            DictAt::Value => self.value_byte(byte)?,
            DictAt::Sign => {
                if !is_digit(byte) {
                    return Err(Error::Priority);
                }
                self.at = DictAt::Number {
                    negative: true,
                    digits: 1,
                    whole: digit_value(byte),
                    fraction: None,
                };
            }
            DictAt::Number {
                negative,
                digits,
                whole,
                fraction,
            } => return self.number_byte(byte, negative, digits, whole, fraction),
            DictAt::Boolean => match byte {
                b'0' | b'1' => self.scalar(Scalar::Boolean(byte == b'1')),
                _ => return Err(Error::Priority),
            },
            DictAt::Token => {
                if !fictionet_codec::ascii::is_tchar(byte) && !matches!(byte, b':' | b'/') {
                    self.scalar(Scalar::Other);
                    return Ok(true);
                }
            }
            DictAt::Quote => match byte {
                b'"' => self.scalar(Scalar::Other),
                b'\\' => self.at = DictAt::Escape,
                0x20..=0x7e => {}
                _ => return Err(Error::Priority),
            },
            DictAt::Escape => {
                if !matches!(byte, b'"' | b'\\') {
                    return Err(Error::Priority);
                }
                self.at = DictAt::Quote;
            }
            DictAt::Binary { remainder, padding } => self.binary_byte(byte, remainder, padding)?,
            DictAt::AfterMember | DictAt::Ows => self.member_separator(byte)?,
            DictAt::InnerSpace => return self.inner_space_byte(byte),
            DictAt::AfterItem => match byte {
                b';' => {
                    self.site = Site::ItemParameter;
                    self.at = DictAt::Parameter;
                }
                b' ' => self.at = DictAt::InnerSpace,
                b')' => self.at = DictAt::AfterMember,
                _ => return Err(Error::Priority),
            },
            DictAt::Done => return Err(Error::Priority),
        }
        Ok(false)
    }

    fn key_byte(&mut self, byte: u8, first: u8, single: bool) -> bool {
        if key_rest(byte) {
            self.at = DictAt::Key {
                first,
                single: false,
            };
        } else {
            if self.site == Site::Member {
                self.key = if single { first } else { 0 };
            }
            if byte == b'=' {
                self.at = DictAt::Value;
            } else {
                self.scalar(Scalar::Boolean(true));
                return true;
            }
        }
        false
    }

    fn value_byte(&mut self, byte: u8) -> Result<(), Error> {
        match byte {
            b'(' if self.site == Site::Member => {
                self.scalar(Scalar::Other);
                self.at = DictAt::InnerSpace;
            }
            b'?' => self.at = DictAt::Boolean,
            b'-' => self.at = DictAt::Sign,
            b'0'..=b'9' => {
                self.at = DictAt::Number {
                    negative: false,
                    digits: 1,
                    whole: digit_value(byte),
                    fraction: None,
                }
            }
            b'"' => self.at = DictAt::Quote,
            b':' => {
                self.at = DictAt::Binary {
                    remainder: 0,
                    padding: 0,
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'*' => self.at = DictAt::Token,
            _ => return Err(Error::Priority),
        }
        Ok(())
    }

    fn number_byte(
        &mut self,
        byte: u8,
        negative: bool,
        digits: u8,
        whole: i64,
        fraction: Option<u8>,
    ) -> Result<bool, Error> {
        if is_digit(byte) {
            let (digits, whole, fraction) = if let Some(fraction) = fraction {
                if fraction >= 3 {
                    return Err(Error::Priority);
                }
                (digits, whole, Some(fraction.saturating_add(1)))
            } else {
                if digits >= 15 {
                    return Err(Error::Priority);
                }
                (digits.saturating_add(1), next_whole(whole, byte)?, None)
            };
            self.at = DictAt::Number {
                negative,
                digits,
                whole,
                fraction,
            };
        } else if byte == b'.' && fraction.is_none() && digits <= 12 {
            self.at = DictAt::Number {
                negative,
                digits,
                whole,
                fraction: Some(0),
            };
        } else {
            self.number(negative, whole, fraction)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn binary_byte(&mut self, byte: u8, remainder: u8, padding: u8) -> Result<(), Error> {
        if byte == b':' {
            let allowed = match remainder {
                0 => 0,
                2 => 2,
                3 => 1,
                _ => return Err(Error::Priority),
            };
            if padding > allowed {
                return Err(Error::Priority);
            }
            self.scalar(Scalar::Other);
        } else if byte == b'=' && padding < 2 {
            self.at = DictAt::Binary {
                remainder,
                padding: padding.saturating_add(1),
            };
        } else if padding == 0
            && matches!(byte, b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'+' | b'/')
        {
            self.at = DictAt::Binary {
                remainder: remainder.saturating_add(1) % 4,
                padding,
            };
        } else {
            return Err(Error::Priority);
        }
        Ok(())
    }

    const fn member_separator(&mut self, byte: u8) -> Result<(), Error> {
        match byte {
            b';' if matches!(self.at, DictAt::AfterMember) => {
                self.site = Site::Parameter;
                self.at = DictAt::Parameter;
            }
            b',' => self.at = DictAt::Comma,
            b' ' | b'\t' => self.at = DictAt::Ows,
            _ => return Err(Error::Priority),
        }
        Ok(())
    }

    fn inner_space_byte(&mut self, byte: u8) -> Result<bool, Error> {
        match byte {
            b' ' => {}
            b')' => self.at = DictAt::AfterMember,
            _ => {
                self.items = self.items.checked_add(1).ok_or(Error::Limit)?;
                if self.items > MAX_PRIORITY_ITEMS {
                    return Err(Error::Limit);
                }
                self.site = Site::Item;
                self.at = DictAt::Value;
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn number(&mut self, negative: bool, whole: i64, fraction: Option<u8>) -> Result<(), Error> {
        match fraction {
            Some(0) => return Err(Error::Priority),
            Some(_) => self.scalar(Scalar::Other),
            None => {
                let value = if negative {
                    // 0 - whole overflows for exactly the value `checked_neg`
                    // refuses, `i64::MIN`; `checked_neg` translates to an axiom.
                    match 0i64.checked_sub(whole) {
                        Some(value) => value,
                        None => return Err(Error::Priority),
                    }
                } else {
                    whole
                };
                self.scalar(Scalar::Integer(value));
            }
        }
        Ok(())
    }
}

impl Bytewise for ReadPriority {
    fn full(&self) -> bool {
        (matches!(self.at, DictAt::Done)) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        let result = match self.used.checked_add(1) {
            Some(used) if used <= MAX_PRIORITY_BYTES => {
                self.used = used;
                self.advance_byte(byte)
            }
            _ => Err(Error::Limit),
        };
        if let Err(error) = result {
            self.at = DictAt::Done;
            self.out = Some(Err(error));
        }
    }
}
impl SM<u8> for ReadPriority {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Priority>, Error>> for ReadPriority {
    fn next(&mut self) -> Option<Result<Fed<Priority>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadPriority {
    type Out = Priority;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        match self.at {
            DictAt::Done => return Ok(()),
            DictAt::Number {
                negative,
                whole,
                fraction,
                ..
            } => self.number(negative, whole, fraction)?,
            DictAt::Key { first, single } => {
                if self.site == Site::Member {
                    self.key = if single { first } else { 0 };
                }
                self.scalar(Scalar::Boolean(true));
            }
            DictAt::Token => self.scalar(Scalar::Other),
            _ => {}
        }
        if !matches!(self.at, DictAt::Start | DictAt::AfterMember | DictAt::Ows) {
            return Err(Error::Priority);
        }
        self.at = DictAt::Done;
        self.out = Some(Ok(Fed::Last(self.value)));
        Ok(())
    }

    fn reset(&mut self) {
        *self = Priority::parser();
    }

    fn show<V: View>(&self, found: &Priority, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("priority"), place.at);
        if let Some(urgency) = found.urgency {
            view.field(
                Name::Is("urgency"),
                place.at,
                Value::Number(u128::from(urgency)),
            );
        }
        if let Some(incremental) = found.incremental {
            view.field(Name::Is("incremental"), place.at, Value::Flag(incremental));
        }
        view.close();
    }
}

/// Incremental emitter for the recognized Priority members.
pub struct PutPriority {
    bytes: [u8; 9],
    len: usize,
    at: usize,
}

impl Emit for PutPriority {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let Some(remaining) = self.bytes.get(self.at..self.len) else {
            return (0, true);
        };
        let (n, done) = PutBytes::new(remaining).emit(out);
        self.at = self.at.saturating_add(n);
        (n, done)
    }
}

impl Priority {
    /// No recognized member.
    pub const EMPTY: Self = Self {
        urgency: None,
        incremental: None,
    };

    /// A reader for one Priority dictionary.
    #[must_use]
    pub const fn parser() -> ReadPriority {
        ReadPriority {
            out: None,
            at: DictAt::Start,
            site: Site::Member,
            key: 0,
            members: 0,
            items: 0,
            used: 0,
            value: Self::EMPTY,
        }
    }

    /// An emitter that writes `value`'s members in their shortest form.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Priority`] if the urgency is above seven.
    pub fn emitter(value: &Self) -> Result<PutPriority, Error> {
        let digit = match value.urgency {
            Some(u @ 0..=7) => b'0'.checked_add(u).ok_or(Error::Priority)?,
            Some(_) => return Err(Error::Priority),
            None => b'0',
        };
        let (bytes, len) = match (value.urgency, value.incremental) {
            (None, None) => ([0; 9], 0),
            (Some(_), None) => ([b'u', b'=', digit, 0, 0, 0, 0, 0, 0], 3),
            (None, Some(true)) => ([b'i', 0, 0, 0, 0, 0, 0, 0, 0], 1),
            (None, Some(false)) => ([b'i', b'=', b'?', b'0', 0, 0, 0, 0, 0], 4),
            (Some(_), Some(true)) => ([b'u', b'=', digit, b',', b' ', b'i', 0, 0, 0], 6),
            (Some(_), Some(false)) => ([b'u', b'=', digit, b',', b' ', b'i', b'=', b'?', b'0'], 9),
        };
        Ok(PutPriority { bytes, len, at: 0 })
    }

    /// The octets [`Priority::emitter`] writes for `value`.
    #[must_use]
    pub const fn size(value: &Self) -> usize {
        let urgency: usize = if value.urgency.is_some() { 3 } else { 0 };
        let incremental: usize = match value.incremental {
            None => 0,
            Some(true) => 1,
            Some(false) => 4,
        };
        urgency
            .saturating_add(incremental)
            .saturating_add(if urgency > 0 && incremental > 0 { 2 } else { 0 })
    }

    /// Shows `value` as the group `name` from octet `at`.
    pub fn show<V: View>(value: &Self, name: Name, at: usize, view: &mut V) {
        let span = span_at(at, Self::size(value));
        view.open(name, span);
        if let Some(u) = value.urgency {
            view.field(Name::Is("urgency"), span, Value::Number(u128::from(u)));
        }
        if let Some(i) = value.incremental {
            view.field(Name::Is("incremental"), span, Value::Flag(i));
        }
        view.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::drive::{self, Tree};
    use fictionet_core::Piece;
    use std::vec::Vec;
    fn span(bytes: &[u8]) -> Span {
        Span {
            start: 0,
            end: bytes.len(),
        }
    }
    fn read<P: Parse>(mut parser: P, wire: &[u8], cut: usize) -> Result<Option<P::Out>, P::Error> {
        let mut found = None;
        for bytes in [
            wire.get(..cut).map_or(&[][..], |bytes| bytes),
            wire.get(cut..).map_or(&[][..], |bytes| bytes),
        ] {
            let mut piece = Piece::new(bytes);
            parser.step(Time(7), &mut piece);
            if let Some(output) = parser.next() {
                found = Some(output?.found());
            }
            if found.is_some() {
                let left = piece.len();
                assert!(parser.step(Time(7), &mut piece).is_none());
                assert_eq!(piece.len(), left);
                assert!(parser.next().is_none());
            }
        }
        parser.end()?;
        if let Some(output) = parser.next() {
            found = Some(output?.found());
        }
        Ok(found)
    }
    /// A message the tests write, read back at every cut, and show.
    trait Message: Sized + PartialEq + core::fmt::Debug {
        type Error: From<Flaw>;
        type Parser: Parse<Out = Self, Error: Into<Self::Error>>;
        type Emitter<'a>: Emit;
        fn parser() -> Self::Parser;
        fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Self::Error>;
        fn size(&self) -> usize;
        fn show<V: View>(&self, bytes: &[u8], view: &mut V);
    }
    impl Message for Frame {
        type Error = Error;
        type Parser = ReadFrame;
        type Emitter<'a> = Seq<Seq<PutInteger, PutInteger>, PutPayload<'a>>;
        fn parser() -> ReadFrame {
            Self::parser()
        }
        fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
            Self::emitter(self, bytes)
        }
        fn size(&self) -> usize {
            Self::size(self)
        }
        fn show<V: View>(&self, bytes: &[u8], view: &mut V) {
            Self::show(self, Name::Is("message"), 0, bytes, view);
        }
    }
    impl Message for Settings {
        type Error = Error;
        type Parser = ReadSettings;
        type Emitter<'a> = PutBytes<'a>;
        fn parser() -> ReadSettings {
            Self::parser()
        }
        fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<PutBytes<'a>, Error> {
            Self::emitter(self, bytes)
        }
        fn size(&self) -> usize {
            Self::size(self)
        }
        fn show<V: View>(&self, bytes: &[u8], view: &mut V) {
            Self::show(self, Name::Is("message"), 0, bytes, view);
        }
    }
    impl Message for StreamHeader {
        type Error = Flaw;
        type Parser = ReadStreamHeader;
        type Emitter<'a> = PutStreamHeader;
        fn parser() -> ReadStreamHeader {
            Self::parser()
        }
        fn emitter<'a>(&self, _: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
            Self::emitter(self)
        }
        fn size(&self) -> usize {
            Self::size(self)
        }
        fn show<V: View>(&self, _: &[u8], view: &mut V) {
            Self::show(self, Name::Is("message"), 0, view);
        }
    }
    impl Message for Priority {
        type Error = Error;
        type Parser = ReadPriority;
        type Emitter<'a> = PutPriority;
        fn parser() -> ReadPriority {
            Self::parser()
        }
        fn emitter(&self, _: &[u8]) -> Result<PutPriority, Error> {
            Self::emitter(self)
        }
        fn size(&self) -> usize {
            Self::size(self)
        }
        fn show<V: View>(&self, _: &[u8], view: &mut V) {
            Self::show(self, Name::Is("message"), 0, view);
        }
    }
    fn check<L: Message>(value: &L, bytes: &[u8]) -> Result<Vec<u8>, L::Error> {
        let wire = drive::emit_in(value.emitter(bytes)?, 3);
        assert_eq!(wire.len(), value.size());
        let mut first = None;
        for cut in 0..=wire.len() {
            let found = read(L::parser(), &wire, cut)
                .map_err(Into::into)?
                .ok_or(Flaw::Short)?;
            if let Some(expected) = &first {
                assert_eq!(&found, expected);
            } else {
                first = Some(found);
            }
        }
        let mut view = Tree::default();
        value.show(bytes, &mut view);
        view.closed();
        if let Some(found) = first {
            let mut view = Tree::default();
            L::parser().show(
                &found,
                Place {
                    at: span(&wire),
                    input: &wire,
                    fed: 0,
                },
                &mut view,
            );
            view.closed();
        }
        Ok(wire)
    }
    fn integer(value: u64) -> VarInt {
        VarInt { value, width: 8 }
    }
    fn frame(kind: u64, payload: Payload) -> Frame {
        Frame {
            header: FrameHeader {
                kind: integer(kind),
                length: integer(payload.size() as u64),
            },
            payload,
        }
    }
    fn raw_frame(kind: u64, bytes: &[u8]) -> Result<Vec<u8>, Error> {
        let mut wire = drive::emit_in(VarInt::emitter(&integer(kind))?, 3);
        wire.extend(drive::emit_in(
            VarInt::emitter(&integer(bytes.len() as u64))?,
            3,
        ));
        wire.extend_from_slice(bytes);
        Ok(wire)
    }
    fn priority(bytes: &[u8]) -> Result<Priority, Error> {
        read(Priority::parser(), bytes, bytes.len() / 2)?.ok_or(Error::Priority)
    }
    #[test]
    fn opaque_frames_preserve_payload_spans_and_unknown_kinds() -> Result<(), Error> {
        let bytes = b"fields and payload";
        for kind in [0, 1, 33, MAX_VARINT] {
            let payload = match kind {
                0 => Payload::Data(span(bytes)),
                1 => Payload::Headers(span(bytes)),
                _ => Payload::Unknown(span(bytes)),
            };
            let value = frame(kind, payload);
            let wire = check::<Frame>(&value, bytes)?;
            let found = read(Frame::parser(), &wire, 3)?.ok_or(Flaw::Short)?;
            let (Payload::Data(payload) | Payload::Headers(payload) | Payload::Unknown(payload)) =
                found.payload
            else {
                return Err(Error::Kind);
            };
            assert_eq!(payload.of(&wire), Some(&bytes[..]));
            assert_eq!(found.header, value.header);
        }
        let mut wire = Vec::new();
        for kind in [0, 1, 33] {
            wire.extend(raw_frame(kind, bytes)?);
        }
        let outputs = drive::same_however_cut(Frame::parser, &wire)?;
        assert_eq!(outputs.len(), 3);
        Ok(())
    }
    #[test]
    fn identifier_frames_cover_one_integer_of_any_width() -> Result<(), Error> {
        for kind in [3, 7, 13] {
            for width in [1, 2, 4, 8] {
                let id = VarInt { value: 17, width };
                let payload = match kind {
                    3 => Payload::CancelPush(id),
                    7 => Payload::Goaway(id),
                    _ => Payload::MaxPushId(id),
                };
                let wire = check::<Frame>(&frame(kind, payload), &[])?;
                let found = read(Frame::parser(), &wire, 2)?.ok_or(Flaw::Short)?;
                assert_eq!(found.payload, payload);
                let mut two = drive::emit_in(VarInt::emitter(&id)?, 1);
                two.push(0);
                assert!(read(Frame::parser(), &raw_frame(kind, &two)?, 1).is_err());
            }
        }
        for kind in [3, 5, 7, 13, 0x0f_0700, 0x0f_0701] {
            assert!(read(Frame::parser(), &raw_frame(kind, &[])?, 1).is_err());
        }
        Ok(())
    }
    #[test]
    fn settings_parser_requires_complete_unique_pairs_within_limit() -> Result<(), Error> {
        let mut bytes = Vec::new();
        for (id, value) in [(1, 128), (6, 65536), (7, 10), (8, 1), (33, 0)] {
            bytes.extend(drive::emit_in(
                Setting::emitter(&Setting {
                    id: integer(id),
                    value: integer(value),
                })?,
                1,
            ));
        }
        let value = Settings {
            entries: SettingList::new(span(&bytes), 5),
        };
        let wire = check::<Settings>(&value, &bytes)?;
        let found = read(Settings::parser(), &wire, 1)?.ok_or(Flaw::Short)?;
        assert_eq!(found.entries.count, value.entries.count);
        check::<Frame>(&frame(4, Payload::Settings(value)), &bytes)?;
        for width in [1, 2, 4, 8] {
            let mut duplicate = bytes.clone();
            duplicate.extend(drive::emit_in(
                Setting::emitter(&Setting {
                    id: VarInt { value: 1, width },
                    value: integer(99),
                })?,
                2,
            ));
            assert!(read(Settings::parser(), &duplicate, 1).is_err());
        }
        assert!(read(Settings::parser(), &[1], 0).is_err());
        let mut too_many = Vec::new();
        for id in 32..32usize.saturating_add(MAX_SETTINGS).saturating_add(1) {
            too_many.extend(drive::emit_in(
                Setting::emitter(&Setting {
                    id: integer(id as u64),
                    value: integer(0),
                })?,
                2,
            ));
        }
        assert!(read(Settings::parser(), &too_many, 3).is_err());
        Ok(())
    }
    #[test]
    fn setting_emitter_checks_http2_ids_and_extended_connect_values() {
        for id in 2..=5 {
            assert!(
                Setting::emitter(&Setting {
                    id: integer(id),
                    value: integer(0)
                },)
                .is_err()
            );
        }
        for value in 0..=2 {
            assert_eq!(
                Setting::emitter(&Setting {
                    id: integer(8),
                    value: integer(value)
                },)
                .is_ok(),
                (value <= 1)
            );
        }
    }
    #[test]
    fn stream_prefixes_leave_the_following_bytes_unread() -> Result<(), Flaw> {
        for kind in [0, 1, 2, 3, 33, MAX_VARINT] {
            let value = StreamHeader {
                kind: integer(kind),
                push_id: if kind == 1 { Some(integer(17)) } else { None },
            };
            let wire = check::<StreamHeader>(&value, &[])?;
            assert_eq!(read(StreamHeader::parser(), &wire, 3)?, Some(value));
            let mut joined = wire.clone();
            joined.extend_from_slice(b"stream");
            let mut piece = Piece::new(joined);
            let mut reader = StreamHeader::parser();
            reader.step(Time(1), &mut piece);
            assert_eq!(reader.next().transpose()?.map(Fed::found), Some(value));
            assert_eq!(piece.as_ref(), b"stream");
        }
        Ok(())
    }
    #[test]
    fn push_promises_and_priority_updates_separate_identifiers_and_text() -> Result<(), Error> {
        let bytes = b"u=3, i";
        for kind in [5, 0x0f_0700, 0x0f_0701] {
            let id = integer(4);
            let payload = match kind {
                5 => Payload::PushPromise(PushPromise {
                    push_id: id,
                    field_section: span(bytes),
                }),
                0x0f_0700 => Payload::PriorityUpdateRequest(PriorityUpdate {
                    element: id,
                    value: span(bytes),
                }),
                _ => Payload::PriorityUpdatePush(PriorityUpdate {
                    element: id,
                    value: span(bytes),
                }),
            };
            let wire = check::<Frame>(&frame(kind, payload), bytes)?;
            let found = read(Frame::parser(), &wire, 1)?.ok_or(Flaw::Short)?;
            let (found_id, body) = match found.payload {
                Payload::PushPromise(p) => (p.push_id, p.field_section),
                Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                    (p.element, p.value)
                }
                _ => return Err(Error::Kind),
            };
            assert!(found_id == id && body.of(&wire) == Some(&bytes[..]));
        }
        for id in [1, 2, 3, 5] {
            let value = frame(
                0x0f_0700,
                Payload::PriorityUpdateRequest(PriorityUpdate {
                    element: integer(id),
                    value: Span::EMPTY,
                }),
            );
            assert!(Frame::emitter(&value, &[]).is_err());
        }
        for bytes in [&[0x7f][..], &[0x80][..], &b"\n"[..]] {
            let mut body = drive::emit_in(VarInt::emitter(&integer(0))?, 1);
            body.extend_from_slice(bytes);
            assert!(read(Frame::parser(), &raw_frame(0x0f_0701, &body)?, 1).is_err());
        }
        Ok(())
    }
    #[test]
    fn frame_kinds_sizes_variants_and_truncation_are_checked() -> Result<(), Error> {
        for kind in [2, 6, 8, 9] {
            assert!(
                FrameHeader::emitter(&FrameHeader {
                    kind: integer(kind),
                    length: integer(0)
                },)
                .is_err()
            );
        }
        // RFC 9114 7.1: the length is any variable-length integer; only a
        // payload of one integer is one to eight octets.
        for kind in [0, 1, 5, 33, 4, 0x0f_0700, 0x0f_0701] {
            for length in [0, (1 << 20) + 1, MAX_VARINT] {
                let header = FrameHeader {
                    kind: integer(kind),
                    length: integer(length),
                };
                let wire = drive::emit_in(FrameHeader::emitter(&header)?, 3);
                assert_eq!(
                    read(FrameHeader::parser(), &wire, 1)?,
                    Some(header),
                    "{kind} {length}"
                );
            }
        }
        for kind in [3, 7, 0x0d] {
            for length in [0, 9, MAX_VARINT] {
                let header = FrameHeader {
                    kind: integer(kind),
                    length: integer(length),
                };
                assert!(FrameHeader::emitter(&header).is_err());
            }
        }
        let value = frame(0, Payload::Headers(Span::EMPTY));
        assert!(Frame::emitter(&value, &[]).is_err());
        let value = Frame {
            header: FrameHeader {
                kind: integer(0),
                length: integer(1),
            },
            payload: Payload::Data(Span::EMPTY),
        };
        assert!(Frame::emitter(&value, &[]).is_err());
        let wire = raw_frame(0, b"body")?;
        for end in 1..wire.len() {
            assert!(read(Frame::parser(), wire.get(..end).ok_or(Flaw::Span)?, 0).is_err());
        }
        for bad in [
            Span { start: 1, end: 0 },
            Span {
                start: 0,
                end: usize::MAX,
            },
        ] {
            assert!(Frame::emitter(&frame(0, Payload::Data(bad)), &[]).is_err());
            assert!(
                Settings::emitter(
                    &Settings {
                        entries: SettingList::new(bad, 0)
                    },
                    &[]
                )
                .is_err()
            );
        }
        Ok(())
    }
    #[test]
    fn priority_members_preserve_semantics_and_agree_with_independent_decoding() -> Result<(), Error>
    {
        for urgency in [None, Some(0), Some(3), Some(7)] {
            for incremental in [None, Some(false), Some(true)] {
                let value = Priority {
                    urgency,
                    incremental,
                };
                let wire = check::<Priority>(&value, &[])?;
                assert_eq!(priority(&wire)?, value);
                let other =
                    quiche::h3::Priority::try_from(wire.as_slice()).map_err(|_| Error::Priority)?;
                let default_urgency = urgency.unwrap_or(3);
                let default_incremental = matches!(incremental, Some(true));
                assert_eq!(
                    other,
                    quiche::h3::Priority::new(default_urgency, default_incremental)
                );
            }
        }
        assert!(
            Priority::emitter(&Priority {
                urgency: Some(8),
                incremental: None
            },)
            .is_err()
        );
        for source in [
            &b"x=123"[..],
            b"u=8",
            b"u=-1",
            b"u=1.0",
            b"u=?1",
            b"u=()",
            b"i=0",
            b"i=token",
            b"i=\"text\"",
            b"u=3, u=8",
            b"i, i=7",
        ] {
            let found = priority(source)?;
            assert!(found.urgency.is_none() && found.incremental.is_none());
        }
        let first = Priority {
            urgency: Some(1),
            incremental: Some(true),
        };
        for source in [
            &b"u=7, i=?0, u=1, i"[..],
            b"u=1;x=99;i=?0, i;u=7",
            b"x=(1;a=?1 \"a\\\"b\";b=token 2.5 :YQ:);p, u=1, i",
        ] {
            for cut in 0..=source.len() {
                assert_eq!(read(Priority::parser(), source, cut)?, Some(first));
            }
        }
        Ok(())
    }
    #[test]
    fn http3_priority_dictionary_keys_separators_and_parameters_follow_the_grammar() {
        for source in [
            &b"U=1"[..],
            b"1x=1",
            b"u =1",
            b"u= 1",
            b",u=1",
            b"u=1,",
            b"u=1 i",
            b"i ;p",
            b"i;",
            b"i; p=",
            b"x=(1,2)",
            b"x=(1\t2)",
            b"x=((1))",
            b"\ti",
        ] {
            assert!(priority(source).is_err(), "accepted {source:?}");
        }
        for source in [
            &b" *a_b.c-1=token"[..],
            b"i; p=?1",
            b"i\t,\tu=1\t",
            b"x=( 1;p=3 2; i )",
            b"x=( )",
        ] {
            assert!(priority(source).is_ok(), "refused {source:?}");
        }
    }

    /// The written-out `PartialEq`s of `Priority` and `StreamHeader` agree
    /// with field-by-field equality, read from the derived `Debug`, which
    /// prints every field; `Priority::default` is the empty dictionary.
    #[test]
    fn http3_written_out_equality_compares_every_field() {
        let mut priorities = Vec::new();
        for urgency in [None, Some(0), Some(7)] {
            for incremental in [None, Some(false), Some(true)] {
                priorities.push(Priority {
                    urgency,
                    incremental,
                });
            }
        }
        let mut headers = Vec::new();
        for kind in [0, 1, 0x21] {
            for push_id in [None, Some(0), Some(63)] {
                headers.push(StreamHeader {
                    kind: VarInt {
                        value: kind,
                        width: 1,
                    },
                    push_id: push_id.map(|value| VarInt { value, width: 1 }),
                });
            }
        }
        headers.push(StreamHeader {
            kind: VarInt { value: 1, width: 2 },
            push_id: Some(VarInt { value: 0, width: 2 }),
        });
        for a in &priorities {
            for b in &priorities {
                assert_eq!(a == b, format!("{a:?}") == format!("{b:?}"));
            }
        }
        for a in &headers {
            for b in &headers {
                assert_eq!(a == b, format!("{a:?}") == format!("{b:?}"));
            }
        }
        assert_eq!(Priority::default(), Priority::EMPTY);
        assert_eq!(
            format!("{:?}", Priority::default()),
            format!("{:?}", Priority::EMPTY)
        );
    }

    #[test]
    fn http3_priority_numbers_have_bounded_digits_and_nonempty_fractions() {
        for source in [
            &b"x=999999999999999"[..],
            b"x=-999999999999999",
            b"x=999999999999.999",
            b"u=-0",
        ] {
            assert!(priority(source).is_ok());
        }
        for source in [
            &b"x=1000000000000000"[..],
            b"x=-1000000000000000",
            b"x=1000000000000.1",
            b"x=1.",
            b"x=1.0000",
            b"x=-",
            b"x=+1",
        ] {
            assert!(priority(source).is_err());
        }
    }

    #[test]
    fn http3_priority_strings_tokens_booleans_and_binary_values_follow_the_grammar() {
        for source in [
            &b"x=\"escaped \\\\ and \\\"\""[..],
            b"x=*token:/",
            b"x=?0",
            b"x=:YQ==:",
            b"x=:YQ:",
            b"x=:YWI=:",
            b"x=::",
        ] {
            assert!(priority(source).is_ok(), "refused {source:?}");
        }
        for source in [
            &b"x=\"unterminated"[..],
            b"x=\"bad\\x\"",
            b"x=\"\x7f\"",
            b"x=/token",
            b"x=?2",
            b"x=?01",
            b"x=:Y:",
            b"x=:YQ===:",
            b"x=:Y=Q:",
            b"x=:YWJj=:",
            b"x=:YQ",
        ] {
            assert!(priority(source).is_err(), "accepted {source:?}");
        }
    }

    #[test]
    fn http3_priority_resource_limits_apply_to_bytes_members_and_items() {
        let source = vec![b' '; MAX_PRIORITY_BYTES];
        assert!(priority(&source).is_ok());
        let source = vec![b' '; MAX_PRIORITY_BYTES + 1];
        assert!(priority(&source).is_err());
        let source = vec!["x"; MAX_PRIORITY_MEMBERS].join(",");
        assert!(priority(source.as_bytes()).is_ok());
        assert!(priority(format!("{source},x").as_bytes()).is_err());
        let source = format!("x=({})", vec!["1"; MAX_PRIORITY_ITEMS].join(" "));
        assert!(priority(source.as_bytes()).is_ok());
        let source = format!("x=({})", vec!["1"; MAX_PRIORITY_ITEMS + 1].join(" "));
        assert!(priority(source.as_bytes()).is_err());
    }

    /// RFC 9114 7.1 and 9: DATA and unknown frames longer than any local
    /// limit are read, in bounded pieces, to the exact payload length; the
    /// reader keeps no payload, only counts. `SETTINGS` and `PRIORITY_UPDATE`,
    /// which it reads into values, stop at its limits, refused at the
    /// header.
    #[test]
    fn long_frames_are_read_in_pieces_and_local_limits_are_the_reader_s() -> Result<(), Error> {
        let length = (1 << 20) + 5;
        let body: Vec<u8> = (0..length).map(|i| (i % 251) as u8).collect();
        for kind in [0, 33] {
            let mut wire = raw_frame(kind, &body)?;
            let frame_end = wire.len();
            wire.extend_from_slice(b"next frame");
            let mut parser = Frame::parser();
            let mut pieces = 0;
            let mut consumed = 0;
            let mut found = None;
            for chunk in wire.chunks(4096) {
                let mut piece = Piece::new(chunk);
                parser.step(Time(0), &mut piece);
                pieces += 1;
                consumed += chunk.len() - piece.len();
                if let Some(output) = parser.next() {
                    found = Some(output?.found());
                    break;
                }
            }
            // The frame ends at its length: the octets after it stay.
            assert_eq!(consumed, frame_end);
            let frame = found.ok_or(Flaw::Short)?;
            assert_eq!(frame.header.length.value, length as u64);
            let span = match frame.payload {
                Payload::Data(span) if kind == 0 => span,
                Payload::Unknown(span) if kind == 33 => span,
                _ => return Err(Error::Kind),
            };
            assert_eq!(span.of(&wire), Some(&body[..]));
            assert!(pieces > 256, "read in {pieces} pieces");
        }
        let over = |kind: u64, length: usize| -> Result<Result<Option<Frame>, Error>, Error> {
            let mut wire = drive::emit_in(VarInt::emitter(&integer(kind))?, 3);
            wire.extend(drive::emit_in(VarInt::emitter(&integer(length as u64))?, 3));
            Ok(read(Frame::parser(), &wire, 1))
        };
        assert_eq!(over(4, MAX_SETTINGS_BYTES + 1)?, Err(Error::Limit));
        for kind in [0x0f_0700, 0x0f_0701] {
            assert_eq!(over(kind, MAX_PRIORITY_BYTES + 9)?, Err(Error::Limit));
        }
        Ok(())
    }

    /// `value` as a variable-length integer of `width` octets, if it fits.
    fn wide(value: u64, width: usize) -> Option<Vec<u8>> {
        if width < 8 && value >> (8 * width - 2) != 0 {
            return None;
        }
        let tag = match width {
            1 => 0x00,
            2 => 0x40,
            4 => 0x80,
            _ => 0xc0,
        };
        let mut octets = value.to_be_bytes()[8 - width..].to_vec();
        octets[0] |= tag;
        Some(octets)
    }

    /// What one reader does with `wire`: the outcome and the octets taken,
    /// given the whole slice (`run` reads what it can from it) or one octet
    /// at a time (`byte` only).
    fn outcome(
        parser: &mut ReadFrame,
        wire: &[u8],
        whole: bool,
    ) -> (Option<Result<Fed<Frame>, Error>>, usize) {
        if whole {
            let mut piece = Piece::new(wire);
            parser.step(Time(0), &mut piece);
            return (parser.next(), wire.len() - piece.len());
        }
        let mut taken = 0;
        for &octet in wire {
            if parser.full() {
                break;
            }
            parser.byte(octet);
            taken += 1;
        }
        (parser.next(), taken)
    }

    /// The slice path (the header read from the slice, then the payload
    /// spanned in one go) ends where the octet path ends, with the same
    /// frame or refusal: for every frame type, every width of either
    /// integer, refused headers and payloads, cut frames, and a reader
    /// reused after `reset` (whose settings' identifiers are left).
    #[test]
    fn the_slice_path_reads_what_the_octet_path_reads() {
        let payloads: [(u64, &[u8]); 17] = [
            (0, b"data"),
            (1, b"fields"),
            (3, &[7]),
            (3, &[]),
            (3, &[0x40, 1, 2]),
            (7, &[0x40, 9]),
            (0x0d, &[1]),
            (4, &[6, 0x44, 0, 1, 0x21, 0]),
            (4, &[6, 1, 6, 2]),
            (4, &[2, 0]),
            (4, &[8, 2]),
            (5, &[2, 1, 2]),
            (0x0f_0700, b"\x04u=1"),
            (0x0f_0700, b"\x03u=1"),
            (0x0f_0701, b"\x01u=\x02"),
            (33, b""),
            (2, b"x"),
        ];
        let mut reused = Frame::parser();
        let mut cases = 0;
        for (kind, payload) in payloads {
            for kind_width in [1, 2, 4, 8] {
                for length_width in [1, 2, 4, 8] {
                    let (Some(mut wire), Some(length)) = (
                        wide(kind, kind_width),
                        wide(payload.len() as u64, length_width),
                    ) else {
                        continue;
                    };
                    wire.extend(length);
                    wire.extend_from_slice(payload);
                    wire.extend_from_slice(b"next");
                    for end in 0..=wire.len() {
                        let part = &wire[..end];
                        let octets = outcome(&mut Frame::parser(), part, false);
                        assert_eq!(outcome(&mut Frame::parser(), part, true), octets);
                        reused.reset();
                        assert_eq!(outcome(&mut reused, part, true), octets);
                        cases += 1;
                    }
                }
            }
        }
        assert!(cases > 1000, "{cases} cases");
    }
}

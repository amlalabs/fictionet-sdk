//! EDNS options and Extended DNS Errors, under RFC 6891 and RFC 8914.
//! Option data is borrowed from the caller's bytes; extended error text is a
//! position in them.

use core::fmt;
use fictionet_codec::emit::{PutBytes, PutUint};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Be, Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;
use fictionet_pz::network_endian::U16;

/// EDNS option code for Extended DNS Errors.
pub const EDE: u16 = 15;
/// EDNS option code for Padding.
pub const PADDING: u16 = 12;
/// EDNS option code for the Name Server Identifier.
pub const NSID: u16 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// EDNS option wire parsing or emission error.
pub enum Error {
    /// The option exceeds its allowed wire length.
    Length,
    /// The extended error text is invalid UTF-8.
    Text,
    /// A layout error in the option wire fields.
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        Self::Shape(error)
    }
}

/// One option of an OPT record's RDATA, unknown codes included (RFC 6891
/// 6.1.2): `OPTION-CODE`, then `OPTION-DATA` counted by `OPTION-LENGTH`,
/// left in the caller's octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdnsOption<'a> {
    /// EDNS option code.
    pub code: u16,
    /// The option's data.
    pub data: &'a [u8],
}

impl<'a> fictionet_pz::Read<'a> for EdnsOption<'a> {
    type Error = Error;
    /// [`Error::Length`] when the code, the length or the data run past the
    /// octets there are.
    #[inline]
    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), Error> {
        let Some((code, rest)) = fictionet_pz::split::<2>(source) else {
            return Err(Error::Length);
        };
        match fictionet_pz::take_prefixed::<2, U16>(rest) {
            Some((data, after)) => Ok((
                Self {
                    code: U16(*code).get(),
                    data,
                },
                after,
            )),
            None => Err(Error::Length),
        }
    }
}

impl EdnsOption<'_> {
    /// The four octets before the data: send them, then the data.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] for data over 65535 octets.
    #[inline]
    pub const fn header(&self) -> Result<[u8; 4], Error> {
        let length = self.data.len();
        if length > 0xffff {
            return Err(Error::Length);
        }
        let code = U16::new(self.code).0;
        let n = U16::new(length as u16).0;
        Ok([code[0], code[1], n[0], n[1]])
    }
}

/// The options of an OPT record's RDATA, in wire order, read one at a
/// time in place. An option that runs past the RDATA is
/// [`Error::Length`], and ends the list.
#[inline]
#[must_use]
pub const fn options(rdata: &[u8]) -> fictionet_pz::Items<'_, EdnsOption<'_>> {
    fictionet_pz::Items::new(rdata)
}

// Option data that fits the two-octet length.
const fn opaque(data: &[u8]) -> Result<&[u8], Error> {
    if data.len() > u16::MAX as usize {
        return Err(Error::Length);
    }
    Ok(data)
}

/// Opaque server identifier data, under RFC 5001.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Nsid<'a> {
    /// The opaque server identifier.
    pub data: &'a [u8],
}

impl<'a> Nsid<'a> {
    /// The identifier that is all of an option's `data`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `data` is longer than 65535 octets.
    #[inline]
    pub const fn parse(data: &'a [u8]) -> Result<Self, Error> {
        match opaque(data) {
            Ok(data) => Ok(Self { data }),
            Err(error) => Err(error),
        }
    }

    /// The option that carries the identifier.
    #[inline]
    #[must_use]
    pub const fn option(&self) -> EdnsOption<'a> {
        EdnsOption {
            code: NSID,
            data: self.data,
        }
    }
}

/// Padding, under RFC 7830. Receivers allow nonzero octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Padding<'a> {
    /// The padding octets.
    pub data: &'a [u8],
}

impl<'a> Padding<'a> {
    /// The padding that is all of an option's `data`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `data` is longer than 65535 octets.
    #[inline]
    pub const fn parse(data: &'a [u8]) -> Result<Self, Error> {
        match opaque(data) {
            Ok(data) => Ok(Self { data }),
            Err(error) => Err(error),
        }
    }

    /// The option that carries the padding.
    #[inline]
    #[must_use]
    pub const fn option(&self) -> EdnsOption<'a> {
        EdnsOption {
            code: PADDING,
            data: self.data,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Extended DNS Error code and its optional text span.
pub struct Ede {
    /// The extended error information code.
    pub code: EdeCode,
    /// Span of the text in the caller's option bytes. It can be empty.
    pub text: Span,
}

impl Ede {
    /// Creates an incremental parser for Extended DNS Error option data.
    #[must_use]
    pub const fn parser() -> ReadEde {
        ReadEde {
            code: 0,
            have: 0,
            text: 0,
            left: 0,
            low: 0x80,
            high: 0xbf,
            done: false,
            out: None,
        }
    }

    /// Prepares the extended error code and text for emission.
    ///
    /// # Errors
    ///
    /// Returns an error if the text span is outside the input, exceeds the option
    /// length limit, or contains invalid UTF-8.
    pub fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<impl Emit + 'a, Error> {
        let text = value.text.of(bytes).ok_or(Flaw::Span)?;
        if text.len() > usize::from(u16::MAX).saturating_sub(2) {
            return Err(Error::Length);
        }
        check_utf8(text)?;
        Ok(Seq::new(
            PutUint::<2, Be>::new(u64::from(value.code.0)),
            PutBytes::new(text),
        ))
    }
}

struct Utf8Check {
    left: u8,
    low: u8,
    high: u8,
}

impl Utf8Check {
    const fn new() -> Self {
        Self {
            left: 0,
            low: 0x80,
            high: 0xbf,
        }
    }

    const fn byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.left != 0 {
            if byte < self.low || byte > self.high {
                return Err(Error::Text);
            }
            self.left = self.left.saturating_sub(1);
            self.low = 0x80;
            self.high = 0xbf;
        } else {
            match byte {
                0..=0x7f => {}
                0xc2..=0xdf => self.left = 1,
                0xe0 => {
                    self.left = 2;
                    self.low = 0xa0;
                }
                0xe1..=0xec | 0xee..=0xef => self.left = 2,
                0xed => {
                    self.left = 2;
                    self.high = 0x9f;
                }
                0xf0 => {
                    self.left = 3;
                    self.low = 0x90;
                }
                0xf1..=0xf3 => self.left = 3,
                0xf4 => {
                    self.left = 3;
                    self.high = 0x8f;
                }
                _ => return Err(Error::Text),
            }
        }
        Ok(())
    }
}

fn check_utf8(bytes: &[u8]) -> Result<(), Error> {
    let mut state = Utf8Check::new();
    let mut at = 0;
    while at < bytes.len() {
        state.byte(bytes[at])?;
        at += 1;
    }
    if state.left != 0 {
        return Err(Error::Text);
    }
    Ok(())
}

/// Only the numeric code, text length and UTF eight continuation bounds wait.
pub struct ReadEde {
    code: u16,
    have: u8,
    text: usize,
    left: u8,
    low: u8,
    high: u8,
    done: bool,
    out: Option<Result<Fed<Ede>, Error>>,
}

impl ReadEde {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.have < 2 {
            self.code = self.code << 8 | u16::from(byte);
            self.have = self.have.saturating_add(1);
            return Ok(());
        }
        self.text = self.text.checked_add(1).ok_or(Error::Length)?;
        if self.text > usize::from(u16::MAX).saturating_sub(2) {
            return Err(Error::Length);
        }
        if self.left != 0 {
            if byte < self.low || byte > self.high {
                return Err(Error::Text);
            }
            self.left = self.left.saturating_sub(1);
            self.low = 0x80;
            self.high = 0xbf;
        } else {
            match byte {
                0..=0x7f => {}
                0xc2..=0xdf => self.left = 1,
                0xe0 => {
                    self.left = 2;
                    self.low = 0xa0;
                }
                0xe1..=0xec | 0xee..=0xef => self.left = 2,
                0xed => {
                    self.left = 2;
                    self.high = 0x9f;
                }
                0xf0 => {
                    self.left = 3;
                    self.low = 0x90;
                }
                0xf1..=0xf3 => self.left = 3,
                0xf4 => {
                    self.left = 3;
                    self.high = 0x8f;
                }
                _ => return Err(Error::Text),
            }
        }
        Ok(())
    }
}

impl Bytewise for ReadEde {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        if let Err(error) = self.advance_byte(byte) {
            self.out = Some(Err(error));
            self.done = true;
        }
    }
}
impl SM<u8> for ReadEde {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Ede>, Error>> for ReadEde {
    fn next(&mut self) -> Option<Result<Fed<Ede>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadEde {
    type Out = Ede;
    type Error = Error;

    fn end(&mut self) -> Result<(), Error> {
        if self.done {
            return Ok(());
        }
        self.done = true;
        if self.have < 2 {
            return Err(Flaw::Cut.into());
        }
        if self.left != 0 {
            return Err(Error::Text);
        }
        let end = self.text.checked_add(2).ok_or(Error::Length)?;
        self.out = Some(Ok(Fed::Last(Ede {
            code: EdeCode(self.code),
            text: Span { start: 2, end },
        })));
        Ok(())
    }

    fn reset(&mut self) {
        *self = Ede::parser();
    }

    fn show<V: View>(&self, found: &Ede, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("extended_dns_error"), place.at);
        view.field(
            Name::Is("code"),
            Span {
                start: place.at.start,
                end: place.at.start.saturating_add(2),
            },
            Value::Number(u128::from(found.code.0)),
        );
        let span = place.span(found.text);
        view.field(Name::Is("text"), span, place.bytes(span));
        view.close();
    }
}

/// Assigned and private extended error codes share the same wire form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct EdeCode(pub u16);

macro_rules! ede_codes {
    ($($name:ident = $code:literal, $purpose:literal;)*) => {
        impl EdeCode {
            $(
                #[doc = concat!("Extended DNS Error code for `", $purpose, "`.")]
                pub const $name: EdeCode = EdeCode($code);
            )*

            /// Description of a registered code, if this crate recognizes it.
            #[must_use]
            pub const fn purpose(self) -> Option<&'static str> {
                match self.0 { $($code => Some($purpose),)* _ => None }
            }
        }
    };
}

ede_codes! {
    OTHER = 0, "Other Error";
    UNSUPPORTED_DNSKEY_ALGORITHM = 1, "Unsupported DNSKEY Algorithm";
    UNSUPPORTED_DS_DIGEST_TYPE = 2, "Unsupported DS Digest Type";
    STALE_ANSWER = 3, "Stale Answer";
    FORGED_ANSWER = 4, "Forged Answer";
    DNSSEC_INDETERMINATE = 5, "DNSSEC Indeterminate";
    DNSSEC_BOGUS = 6, "DNSSEC Bogus";
    SIGNATURE_EXPIRED = 7, "Signature Expired";
    SIGNATURE_NOT_YET_VALID = 8, "Signature Not Yet Valid";
    DNSKEY_MISSING = 9, "DNSKEY Missing";
    RRSIGS_MISSING = 10, "RRSIGs Missing";
    NO_ZONE_KEY_BIT_SET = 11, "No Zone Key Bit Set";
    NSEC_MISSING = 12, "NSEC Missing";
    CACHED_ERROR = 13, "Cached Error";
    NOT_READY = 14, "Not Ready";
    BLOCKED = 15, "Blocked";
    CENSORED = 16, "Censored";
    FILTERED = 17, "Filtered";
    PROHIBITED = 18, "Prohibited";
    STALE_NXDOMAIN_ANSWER = 19, "Stale NXDomain Answer";
    NOT_AUTHORITATIVE = 20, "Not Authoritative";
    NOT_SUPPORTED = 21, "Not Supported";
    NO_REACHABLE_AUTHORITY = 22, "No Reachable Authority";
    NETWORK_ERROR = 23, "Network Error";
    INVALID_DATA = 24, "Invalid Data";
    SIGNATURE_EXPIRED_BEFORE_VALID = 25, "Signature Expired before Valid";
    TOO_EARLY = 26, "Too Early";
    UNSUPPORTED_NSEC3_ITERATIONS = 27, "Unsupported NSEC3 Iterations Value";
    UNABLE_TO_CONFORM_TO_POLICY = 28, "Unable to conform to policy";
    SYNTHESIZED = 29, "Synthesized";
    INVALID_QUERY_TYPE = 30, "Invalid Query Type";
    RATE_LIMITED = 31, "Rate Limited";
    OVER_QUOTA = 32, "Over Quota";
    NEGATIVE_TRUST_ANCHOR = 33, "Negative Trust Anchor";
    NEW_DELEGATION_ONLY = 34, "New Delegation Only";
    BLOCKED_BY_UPSTREAM = 35, "Blocked by Upstream DNS Server";
}

impl fmt::Display for EdeCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.purpose() {
            Some(purpose) => write!(f, "{} ({purpose})", self.0),
            None => write!(f, "{}", self.0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, run, same_however_cut};
    use fictionet_core::Piece;

    #[test]
    fn an_error_code_requires_both_octets() {
        for input in [&[][..], &[0][..]] {
            assert!(run(Ede::parser(), &[input]).is_err());
        }
    }

    #[test]
    fn extended_errors_roundtrip_any_code_and_valid_text_at_every_cut() -> Result<(), Error> {
        for code in [0, 24, u16::MAX] {
            for text in ["", "a\0z", "é水🦀"] {
                let value = Ede {
                    code: EdeCode(code),
                    text: Span {
                        start: 0,
                        end: text.len(),
                    },
                };
                let wire = emit_in(Ede::emitter(&value, text.as_bytes())?, 7);
                for room in [1, 2, 3] {
                    assert_eq!(emit_in(Ede::emitter(&value, text.as_bytes())?, room), wire);
                }
                let events = same_however_cut(Ede::parser, &wire)?;
                let parsed = events.first().ok_or(Flaw::Cut)?.found();
                assert_eq!(parsed.code, value.code);
                assert_eq!(parsed.text.of(&wire), Some(text.as_bytes()));
                let option = EdnsOption {
                    code: EDE,
                    data: &wire,
                };
                let mut encoded = option.header()?.to_vec();
                encoded.extend(&wire);
                let mut found = options(&encoded);
                assert_eq!(found.next(), Some(Ok(option)));
                assert_eq!(found.next(), None);
                for cut in 0..encoded.len() {
                    assert_eq!(
                        <EdnsOption<'_> as fictionet_pz::Read>::read(&encoded[..cut]),
                        Err(Error::Length)
                    );
                }
            }
        }
        Ok(())
    }

    fn written(option: EdnsOption<'_>) -> Result<std::vec::Vec<u8>, Error> {
        let mut out = option.header()?.to_vec();
        out.extend(option.data);
        Ok(out)
    }

    fn read(source: &[u8]) -> Result<(EdnsOption<'_>, &[u8]), Error> {
        <EdnsOption<'_> as fictionet_pz::Read>::read(source)
    }

    #[test]
    fn options_stop_where_their_length_says_and_wait_for_their_data() -> Result<(), Error> {
        for data in [&b""[..], &[1][..], &[7; 300][..]] {
            let option = EdnsOption { code: 0xfffe, data };
            let mut wire = written(option)?;
            assert_eq!(u16::from_be_bytes([wire[2], wire[3]]), data.len() as u16);
            for cut in 0..wire.len() {
                assert_eq!(read(&wire[..cut]), Err(Error::Length));
            }
            wire.extend([9, 9]);
            assert_eq!(read(&wire), Ok((option, &[9, 9][..])));
        }
        let long = vec![0; usize::from(u16::MAX).saturating_add(1)];
        let option = EdnsOption {
            code: 0,
            data: &long,
        };
        assert_eq!(option.header(), Err(Error::Length));
        assert_eq!(Nsid::parse(&long), Err(Error::Length));
        assert_eq!(Padding::parse(&long), Err(Error::Length));
        Ok(())
    }

    #[test]
    fn utf_eight_validation_agrees_with_the_language_validator() -> Result<(), Error> {
        for first in 0..=u8::MAX {
            for second in [0, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xff] {
                for tail in [&b""[..], &[0x80][..], &[0x80, 0x80][..]] {
                    let mut bytes = vec![0, 0, first, second];
                    bytes.extend(tail);
                    let valid = core::str::from_utf8(bytes.get(2..).ok_or(Flaw::Span)?).is_ok();
                    assert_eq!(run(Ede::parser(), &[&bytes]).is_ok(), valid);
                }
            }
        }
        assert!(run(Ede::parser(), &[&[0]]).is_err());
        Ok(())
    }

    #[test]
    fn lengths_are_bounded_and_errors_stop_pulling() -> Result<(), Error> {
        let text = vec![0; usize::from(u16::MAX).saturating_sub(2)];
        let value = Ede {
            code: EdeCode(0),
            text: Span {
                start: 0,
                end: text.len(),
            },
        };
        let mut wire = emit_in(Ede::emitter(&value, &text)?, 4096);
        assert!(run(Ede::parser(), &[&wire]).is_ok());
        wire.push(0);
        assert!(run(Ede::parser(), &[&wire]).is_err());
        let mut parser = Ede::parser();
        let mut piece = Piece::new([0, 0, 0xff, 0, 0]);
        parser.step(Time(0), &mut piece);
        assert!(parser.next().ok_or(Flaw::Cut)?.is_err());
        let left = piece.len();
        assert!(parser.step(Time(0), &mut piece).is_none());
        assert_eq!(piece.len(), left);
        Ok(())
    }

    #[test]
    fn opaque_options_preserve_nonzero_data_and_empty_values() -> Result<(), Error> {
        for bytes in [&b""[..], &[0, 255, 128][..]] {
            let nsid = Nsid::parse(bytes)?;
            let wire = written(nsid.option())?;
            let (option, _) = read(&wire)?;
            assert_eq!(option.code, NSID);
            assert_eq!(Nsid::parse(option.data)?.data, bytes);
            let padding = Padding::parse(bytes)?;
            let wire = written(padding.option())?;
            let (option, _) = read(&wire)?;
            assert_eq!(option.code, PADDING);
            assert_eq!(Padding::parse(option.data)?.data, bytes);
        }
        Ok(())
    }
}

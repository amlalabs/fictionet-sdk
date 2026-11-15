//! Messages: an EDNS option (RFC 6891 section 6.1.2), Extended DNS Error
//! data (RFC 8914 section 2), name server identifier data (RFC 5001
//! section 2.3), and Padding data (RFC 7830 section 3).
//! An option's data is read with the parser for its code, ending input at
//! its length. Text and opaque data remain spans of caller held bytes.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use core::fmt;

use fictionet_codec::emit::{PutBytes, PutUint};
use fictionet_codec::parse::{Be, Seq, Span, Uint, rest};
use fictionet_codec::{Emit, Fed, Flaw, Parse, Scratch, layout};

/// The EDNS option code of an Extended DNS Error.
pub const EDE: u16 = 15;
/// The EDNS option code of Padding.
pub const PADDING: u16 = 12;
/// The EDNS option code of NSID.
pub const NSID: u16 = 3;

/// Why an option or its data cannot be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Option data does not fit the two octet length.
    Length,
    /// Extended error text is not UTF eight.
    Text,
    /// The bytes do not have the shape of the message.
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        Self::Shape(error)
    }
}

layout! {
    /// One option in an OPT record, including unknown option codes.
    pub struct EdnsOption {
        code: u16 be,
        data: bytes(u16 be),
    }
}

layout! {
    /// Opaque NSID data. Empty data requests a server identifier.
    pub struct Nsid else Error {
        data: bytes where { data.len() <= usize::from(u16::MAX), else Error::Length },
    }
}

layout! {
    /// Padding data. Zero octets are recommended; every value is allowed.
    pub struct Padding else Error {
        data: bytes where { data.len() <= usize::from(u16::MAX), else Error::Length },
    }
}

/// An extended error's INFO CODE and EXTRA TEXT. The text may be empty
/// or contain NUL; the option length alone ends it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ede {
    /// An assigned, unassigned or private use extended error code.
    pub code: EdeCode,
    /// UTF eight text, counted from the start of this option's data.
    pub text: Span,
}

impl Ede {
    /// A parser for option data, ending at the enclosing option's length.
    pub const fn parser() -> ReadEde {
        ReadEde {
            code: Uint::new(),
            value: None,
            text: 0,
            character: Scratch::new(),
            done: false,
        }
    }

    /// Writes option data, refusing text that cannot be read back.
    pub fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<impl Emit + 'a, Error> {
        let text = value.text.of(bytes).ok_or(Flaw::Span)?;
        if text.len() > usize::from(u16::MAX).saturating_sub(2) {
            return Err(Error::Length);
        }
        core::str::from_utf8(text).map_err(|_| Error::Text)?;
        Ok(Seq::new(
            PutUint::<2, Be>::new(u64::from(value.code.0)),
            PutBytes::new(text),
        ))
    }
}

/// Reads extended error data without keeping its text. At most one
/// character is kept while validating text cut across inputs.
pub struct ReadEde {
    code: Uint<2, Be, u16>,
    value: Option<u16>,
    text: usize,
    character: Scratch<4>,
    done: bool,
}

impl Parse for ReadEde {
    type Out<'a> = Ede;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Ede>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0;
        if self.value.is_none() {
            let (count, fed) = self.code.feed(input).map_err(Flaw::from)?;
            used = count;
            let Fed::Last(code) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.value = Some(code);
        }
        let text = rest(input, used);
        self.text = self.text.checked_add(text.len()).ok_or(Error::Length)?;
        if self.text > usize::from(u16::MAX).saturating_sub(2) {
            return Err(Error::Length);
        }
        for &byte in text {
            self.character.push(byte).map_err(|_| Error::Text)?;
            match core::str::from_utf8(self.character.bytes()) {
                Ok(_) => self.character.clear(),
                Err(error) if error.error_len().is_some() => return Err(Error::Text),
                Err(_) => {}
            }
        }
        Ok((input.len(), Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Ede>, Error> {
        if self.done {
            return Ok(None);
        }
        let Some(code) = self.value else {
            self.code.end().map_err(Flaw::from)?;
            return Ok(None);
        };
        if !self.character.is_empty() {
            return Err(Error::Text);
        }
        let end = self.text.checked_add(2).ok_or(Error::Length)?;
        self.done = true;
        Ok(Some(Ede {
            code: EdeCode(code),
            text: Span { start: 2, end },
        }))
    }

    fn reset(&mut self) {
        *self = Ede::parser();
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("extended_dns_error"), place.at);
        view.field(
            Name::Is("code"),
            place.at,
            ViewValue::Number(u128::from(found.code.0)),
        );
        let span = place.span(found.text);
        view.field(Name::Is("text"), span, place.bytes(span));
        view.close();
    }
}

/// An Extended DNS Error code. The constants retain the assigned codes
/// and names of the existing table. Other values are carried unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EdeCode(pub u16);

macro_rules! ede_codes {
    ($($(#[$doc:meta])* $name:ident = $code:literal, $purpose:literal;)*) => {
        impl EdeCode {
            $(
                $(#[$doc])*
                pub const $name: EdeCode = EdeCode($code);
            )*

            /// The assigned name, or no name for an unassigned code.
            pub fn purpose(self) -> Option<&'static str> {
                match self.0 {
                    $($code => Some($purpose),)*
                    _ => None,
                }
            }
        }
    };
}

ede_codes! {
    /// RFC 8914 section 4.1.
    OTHER = 0, "Other Error";
    /// RFC 8914 section 4.2.
    UNSUPPORTED_DNSKEY_ALGORITHM = 1, "Unsupported DNSKEY Algorithm";
    /// RFC 8914 section 4.3.
    UNSUPPORTED_DS_DIGEST_TYPE = 2, "Unsupported DS Digest Type";
    /// RFC 8914 section 4.4 and RFC 8767.
    STALE_ANSWER = 3, "Stale Answer";
    /// RFC 8914 section 4.5.
    FORGED_ANSWER = 4, "Forged Answer";
    /// RFC 8914 section 4.6.
    DNSSEC_INDETERMINATE = 5, "DNSSEC Indeterminate";
    /// RFC 8914 section 4.7.
    DNSSEC_BOGUS = 6, "DNSSEC Bogus";
    /// RFC 8914 section 4.8.
    SIGNATURE_EXPIRED = 7, "Signature Expired";
    /// RFC 8914 section 4.9.
    SIGNATURE_NOT_YET_VALID = 8, "Signature Not Yet Valid";
    /// RFC 8914 section 4.10.
    DNSKEY_MISSING = 9, "DNSKEY Missing";
    /// RFC 8914 section 4.11.
    RRSIGS_MISSING = 10, "RRSIGs Missing";
    /// RFC 8914 section 4.12.
    NO_ZONE_KEY_BIT_SET = 11, "No Zone Key Bit Set";
    /// RFC 8914 section 4.13.
    NSEC_MISSING = 12, "NSEC Missing";
    /// RFC 8914 section 4.14.
    CACHED_ERROR = 13, "Cached Error";
    /// RFC 8914 section 4.15.
    NOT_READY = 14, "Not Ready";
    /// RFC 8914 section 4.16.
    BLOCKED = 15, "Blocked";
    /// RFC 8914 section 4.17.
    CENSORED = 16, "Censored";
    /// RFC 8914 section 4.18.
    FILTERED = 17, "Filtered";
    /// RFC 8914 section 4.19.
    PROHIBITED = 18, "Prohibited";
    /// RFC 8914 section 4.20.
    STALE_NXDOMAIN_ANSWER = 19, "Stale NXDomain Answer";
    /// RFC 8914 section 4.21.
    NOT_AUTHORITATIVE = 20, "Not Authoritative";
    /// RFC 8914 section 4.22.
    NOT_SUPPORTED = 21, "Not Supported";
    /// RFC 8914 section 4.23.
    NO_REACHABLE_AUTHORITY = 22, "No Reachable Authority";
    /// RFC 8914 section 4.24.
    NETWORK_ERROR = 23, "Network Error";
    /// RFC 8914 section 4.25.
    INVALID_DATA = 24, "Invalid Data";
    /// Registered for Unbound.
    SIGNATURE_EXPIRED_BEFORE_VALID = 25, "Signature Expired before Valid";
    /// RFC 9250.
    TOO_EARLY = 26, "Too Early";
    /// RFC 9276.
    UNSUPPORTED_NSEC3_ITERATIONS = 27, "Unsupported NSEC3 Iterations Value";
    /// draft homburg dnsop codcp.
    UNABLE_TO_CONFORM_TO_POLICY = 28, "Unable to conform to policy";
    /// Registered for PowerDNS.
    SYNTHESIZED = 29, "Synthesized";
    /// RFC 9824.
    INVALID_QUERY_TYPE = 30, "Invalid Query Type";
    /// draft muks dns ede rate limited section 2.
    RATE_LIMITED = 31, "Rate Limited";
    /// draft muks dns ede rate limited section 3.
    OVER_QUOTA = 32, "Over Quota";
    /// draft farrokhi dnsop ede nta.
    NEGATIVE_TRUST_ANCHOR = 33, "Negative Trust Anchor";
    /// draft ietf deleg.
    NEW_DELEGATION_ONLY = 34, "New Delegation Only";
    /// The structured DNS error RFC of the dnsop working group.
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
    use core::fmt::Debug;
    use std::vec::Vec;

    use fictionet_codec::Layout;
    use hickory_proto::rr::rdata::opt::{EdnsCode, EdnsOption as HickoryOption};
    use hickory_proto::serialize::binary::{BinDecoder, BinEncodable, BinEncoder};

    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};

    fn written<E: Emit>(make: impl Fn() -> Result<E, Error>) -> Result<Vec<u8>, Error> {
        let whole = emit_in(make()?, 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(make()?, room), whole);
        }
        Ok(whole)
    }

    fn layout_roundtrip<L>(value: L::Value, backing: &[u8]) -> Result<Vec<u8>, Error>
    where
        L: Layout,
        L::Error: Into<Error>,
        L::Value: Debug + PartialEq,
        <L::Parser as Parse>::Error: Debug + PartialEq,
    {
        let wire = written(|| L::emitter(&value, backing).map_err(Into::into))?;
        let mut parser = L::parser();
        let (used, fed) = parser
            .feed(&wire)
            .map_err(|error| Into::<L::Error>::into(error).into())?;
        assert_eq!(used, wire.len());
        let parsed = match fed {
            Fed::Last(parsed) => parsed,
            _ => parser
                .end()
                .map_err(|error| Into::<L::Error>::into(error).into())?
                .ok_or(Flaw::Cut)?,
        };
        assert_eq!(parsed, value);
        let outputs = same_however_cut(L::parser, &wire, |_, _, value, last, out| {
            assert!(last);
            out.push(Token::Mark(format!("{value:?}")));
        })
        .map_err(|error| Into::<L::Error>::into(error).into())?;
        assert!(!outputs.is_empty());
        Ok(wire)
    }

    fn data_option(code: u16, data: &[u8]) -> Result<Vec<u8>, Error> {
        let mut backing = vec![0; 4];
        backing.extend_from_slice(data);
        layout_roundtrip::<EdnsOption>(
            EdnsOption {
                code,
                data: Span {
                    start: 4,
                    end: backing.len(),
                },
            },
            &backing,
        )
    }

    fn independent(code: u16, data: &[u8], wire: &[u8]) -> Result<(), Error> {
        let mut decoder = BinDecoder::new(wire);
        let read_code = decoder.read_u16().map_err(|_| Flaw::Cut)?.unverified();
        let length = decoder.read_u16().map_err(|_| Flaw::Cut)?.unverified();
        let read_data = decoder
            .read_slice(usize::from(length))
            .map_err(|_| Flaw::Cut)?
            .unverified();
        assert_eq!(read_code, code);
        assert_eq!(usize::from(length), data.len());
        assert!(decoder.is_empty());
        let theirs =
            HickoryOption::try_from((EdnsCode::from(code), read_data)).map_err(|_| Flaw::Tag)?;
        assert_eq!(u16::from(EdnsCode::from(&theirs)), code);
        assert_eq!(usize::from(theirs.len()), data.len());
        let mut emitted = Vec::new();
        theirs
            .emit(&mut BinEncoder::new(&mut emitted))
            .map_err(|_| Flaw::Size)?;
        assert_eq!(emitted, data);
        Ok(())
    }

    #[test]
    fn edns_options_roundtrip_and_agree_with_hickory() -> Result<(), Error> {
        for code in [NSID, PADDING, EDE, u16::MAX] {
            for data in [&b""[..], &b"\0\xffopaque"[..], &b"seven77"[..]] {
                let wire = data_option(code, data)?;
                independent(code, data, &wire)?;
            }
        }
        Ok(())
    }

    #[test]
    fn nsid_and_padding_are_opaque_even_when_empty_or_not_zero() -> Result<(), Error> {
        for data in [&b""[..], &b"\0"[..], &b"\xff\0\x80abc"[..]] {
            let span = Span {
                start: 0,
                end: data.len(),
            };
            assert_eq!(layout_roundtrip::<Nsid>(Nsid { data: span }, data)?, data);
            assert_eq!(
                layout_roundtrip::<Padding>(Padding { data: span }, data)?,
                data
            );
            independent(NSID, data, &data_option(NSID, data)?)?;
            independent(PADDING, data, &data_option(PADDING, data)?)?;
        }
        Ok(())
    }

    #[test]
    fn ede_roundtrips_utf_eight_empty_text_and_nuls_with_any_code() -> Result<(), Error> {
        for code in [EdeCode::OTHER, EdeCode::DNSSEC_BOGUS, EdeCode(u16::MAX)] {
            for text in ["", "no answer", "é中🦀", "a\0b", "end\0"] {
                let mut backing = vec![0; 2];
                backing.extend_from_slice(text.as_bytes());
                let value = Ede {
                    code,
                    text: Span {
                        start: 2,
                        end: backing.len(),
                    },
                };
                let wire = written(|| Ede::emitter(&value, &backing))?;
                let mut parser = Ede::parser();
                let (used, fed) = parser.feed(&wire)?;
                assert_eq!(used, wire.len());
                assert!(!fed.is_last());
                assert_eq!(parser.end()?, Some(value));
                assert!(parser.end()?.is_none());
                assert!(matches!(parser.feed(&wire)?, (0, Fed::Nothing)));
                parser.reset();
                parser.feed(&wire)?;
                assert_eq!(parser.end()?, Some(value));
                let outputs = same_however_cut(Ede::parser, &wire, |_, _, value, last, out| {
                    assert!(last);
                    out.push(Token::Mark(format!("{value:?}")));
                })?;
                assert!(!outputs.is_empty());
                let mut decoder = BinDecoder::new(&wire);
                assert_eq!(
                    decoder.read_u16().map_err(|_| Flaw::Cut)?.unverified(),
                    code.0
                );
                assert_eq!(value.text.of(&wire), Some(text.as_bytes()));
                independent(EDE, &wire, &data_option(EDE, &wire)?)?;
            }
        }
        Ok(())
    }

    #[test]
    fn ede_requires_a_whole_info_code_and_valid_utf_eight() -> Result<(), Error> {
        assert!(Ede::parser().end()?.is_none());
        let mut short = Ede::parser();
        short.feed(&[0])?;
        assert!(short.end().is_err());
        for text in [
            &b"\x80"[..],
            &b"\xc0\x80"[..],
            &b"\xed\xa0\x80"[..],
            &b"\xf4\x90\x80\x80"[..],
            &b"\xe2\x82"[..],
        ] {
            let mut wire = vec![0; 2];
            wire.extend_from_slice(text);
            let value = Ede {
                code: EdeCode::OTHER,
                text: Span {
                    start: 2,
                    end: wire.len(),
                },
            };
            assert!(Ede::emitter(&value, &wire).is_err());
            for cut in 0..=wire.len() {
                let (first, second) = wire.split_at(cut);
                let mut parser = Ede::parser();
                let result = parser
                    .feed(first)
                    .and_then(|_| parser.feed(second))
                    .and_then(|_| parser.end());
                assert!(result.is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn option_lengths_include_all_data_but_not_the_option_header() -> Result<(), Error> {
        for length in [0, 1, 255, 256, usize::from(u16::MAX)] {
            let data = vec![0; length];
            let wire = data_option(PADDING, &data)?;
            independent(PADDING, &data, &wire)?;
            for cut in [1, 2, 3, wire.len().saturating_sub(1)] {
                let mut parser = EdnsOption::parser();
                parser.feed(wire.get(..cut).ok_or(Flaw::Span)?)?;
                assert!(parser.end().is_err());
            }
        }
        let too_long = vec![0; usize::from(u16::MAX) + 1];
        let span = Span {
            start: 0,
            end: too_long.len(),
        };
        assert!(
            EdnsOption::emitter(
                &EdnsOption {
                    code: PADDING,
                    data: span
                },
                &too_long
            )
            .is_err()
        );
        assert!(Nsid::emitter(&Nsid { data: span }, &too_long).is_err());
        assert!(Padding::emitter(&Padding { data: span }, &too_long).is_err());
        let ede = Ede {
            code: EdeCode::OTHER,
            text: span,
        };
        assert!(Ede::emitter(&ede, &too_long).is_err());
        let mut parser = Ede::parser();
        assert!(parser.feed(&too_long).is_err());
        Ok(())
    }

    #[test]
    fn ede_text_leaves_room_for_its_info_code() -> Result<(), Error> {
        for length in [usize::from(u16::MAX) - 2, usize::from(u16::MAX) - 1] {
            let text = vec![b'a'; length];
            let value = Ede {
                code: EdeCode::OTHER,
                text: Span {
                    start: 0,
                    end: text.len(),
                },
            };
            let allowed = text
                .len()
                .checked_add(2)
                .is_some_and(|n| u16::try_from(n).is_ok());
            let emitted = Ede::emitter(&value, &text);
            assert_eq!(emitted.is_ok(), allowed);
            let mut parser = Ede::parser();
            parser.feed(&value.code.0.to_be_bytes())?;
            let parsed = parser.feed(&text).and_then(|_| parser.end());
            assert_eq!(parsed.is_ok(), allowed);
            if let Ok(Some(parsed)) = parsed {
                assert_eq!(parsed.code, value.code);
                assert_eq!(parsed.text.len(), text.len());
            }
        }
        Ok(())
    }

    #[test]
    fn multiple_extended_errors_are_independently_length_delimited() -> Result<(), Error> {
        let mut stream = Vec::new();
        for code in [EdeCode::DNSSEC_BOGUS, EdeCode::NETWORK_ERROR] {
            let value = Ede {
                code,
                text: Span { start: 0, end: 0 },
            };
            let data = written(|| Ede::emitter(&value, &[]))?;
            stream.extend(data_option(EDE, &data)?);
        }
        let outputs = same_however_cut(EdnsOption::parser, &stream, |_, _, value, last, out| {
            assert!(last);
            out.push(Token::Mark(format!("{value:?}")));
        })?;
        assert_eq!(outputs.len(), 2);
        Ok(())
    }
}

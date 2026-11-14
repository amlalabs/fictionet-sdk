//! SPNEGO: reading and writing the GSS-API negotiation tokens that HTTP
//! Negotiate, SMB and LDAP carry, with no I/O.
//!
//! `NegotiationToken` implements `Wire`, and `codec::Frames<Frame>` decodes successive
//! tokens. There is no negotiation session or server layer, mechanism
//! authentication, cryptography, or live transport. Inner tokens remain bytes.
//!
//! SPNEGO lets a client and a server agree on how to authenticate, usually
//! Kerberos or NTLM, and carries the chosen mechanism's own tokens while
//! they do. The client opens with a NegTokenInit that lists the mechanisms
//! it supports, often with a first token for the one it likes best. The
//! server answers with NegTokenResp messages until the exchange is done.
//! The first token travels inside the GSS-API initial context token
//! wrapper, which names the mechanism (SPNEGO) by its object identifier.
//! Only negTokenInit goes in this wrapper. Wrapped negTokenResp values
//! are refused on both read and write (RFC 4178 section 4.1).
//! Windows servers also send a NegTokenInit2 first, with hints, in the SMB
//! negotiate response. This module follows RFC 4178, the wrapper of
//! RFC 2743 section 3.1, and NegTokenInit2 from Microsoft's \[MS-SPNG\]
//! section 2.2.1.
//!
//! Nothing here reads a socket or decodes base64. A world that plays a web
//! server takes the bytes of an `Authorization: Negotiate` header, reads
//! them with [`NegotiationToken::parse`], looks at the mechanisms offered,
//! and writes its answer with [`NegotiationToken::write`]. The inner
//! mechanism tokens (a Kerberos AP-REQ, an NTLM message) are kept as bytes.
//! What they mean, and whether to accept them, is up to world code. HTTP,
//! SMB and LDAP each give a token's length, so most worlds never need the
//! [`Stream<Frames<Frame>>`](fictionet::stdlib::codec::Stream), which splits tokens sent back to back.
//!
//! Every reader checks lengths and nesting, because the agent can send any
//! bytes it likes. Tokens are read as BER and written as DER. A token is at
//! most [`MAX_TOKEN`] bytes and offers at most [`MAX_MECHS`] mechanisms.
//! [`Wire::parse`] refuses a received hintAddress with [`Error::HintAddress`].
//! A world playing an HTTP or SMB server cannot read such a negotiation token.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::spnego::{InitialContextToken, Mech, NegState, NegTokenInit, NegTokenResp, NegotiationToken};
//!
//! // What a client sends first: NTLM offered, with its NEGOTIATE message.
//! let negotiate = b"NTLMSSP\0\x01\0\0\0".to_vec();
//! let offer = NegotiationToken::Init(NegTokenInit {
//!     mech_types: vec![Mech::Ntlm],
//!     mech_token: Some(negotiate.clone()),
//!     ..NegTokenInit::default()
//! });
//! let wire = InitialContextToken::spnego(&offer).unwrap().to_bytes().unwrap();
//! assert_eq!(wire[0], 0x60);
//!
//! // The world's server reads it and picks NTLM.
//! let NegotiationToken::Init(init) = NegotiationToken::parse(&wire).unwrap() else { panic!() };
//! assert_eq!(init.mech_types, [Mech::Ntlm]);
//! assert_eq!(init.mech_token.as_deref(), Some(&negotiate[..]));
//!
//! let reply = NegotiationToken::Resp(NegTokenResp {
//!     neg_state: Some(NegState::AcceptIncomplete),
//!     supported_mech: Some(Mech::Ntlm),
//!     response_token: Some(b"NTLMSSP\0\x02\0\0\0".to_vec()),
//!     mech_list_mic: None,
//! });
//! let bytes = reply.to_bytes().unwrap();
//! assert_eq!(bytes[..9], [0xa1, 0x25, 0x30, 0x23, 0xa0, 0x03, 0x0a, 0x01, 0x01]);
//! assert_eq!(NegotiationToken::parse(&bytes).unwrap(), reply);
//! ```

use fictionet::stdlib::codec::{Prefixed, Wire};
use fictionet::stdlib::protocols::asn1::{
    self, Class, Element, Header, Length, Oid, Reader, Rules, StringKind, Tag, Writer,
};
use std::fmt;

/// The longest token, wrapper included, a reader accepts and a writer
/// writes. Windows caps its own tokens at 65,535 bytes (MaxTokenSize).
pub const MAX_TOKEN: usize = 64 * 1024;
/// The most mechanisms one NegTokenInit may offer.
pub const MAX_MECHS: usize = 32;

/// The first byte of a GSS-API initial context token: `[APPLICATION 0]`,
/// constructed.
pub const GSS_TAG: u8 = 0x60;
/// The first byte of a negTokenInit (or NegTokenInit2): `[0]`,
/// constructed.
pub const INIT_TAG: u8 = 0xa0;
/// The first byte of a negTokenResp: `[1]`, constructed.
pub const RESP_TAG: u8 = 0xa1;

/// Why bytes are not a SPNEGO token, or why a writer could not write one.
///
/// [`Error::Asn1`] returns the underlying error from
/// [`source()`](std::error::Error::source). Its display is `malformed ASN.1`;
/// [`fictionet::ErrorChain`] includes the underlying diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Encoding would change the value when parsed.
    Unwritable,
    /// The bytes are not well-formed ASN.1, or a field has the wrong type.
    Asn1(asn1::Error),
    /// The token, or a value a writer was given, is longer than
    /// [`MAX_TOKEN`].
    TooLong,
    /// A NegTokenInit offers more than [`MAX_MECHS`] mechanisms.
    TooManyMechs,
    /// The first element is not a GSS-API wrapper, a negTokenInit or a
    /// negTokenResp.
    NotToken,
    /// A GSS-API wrapper, or a token given to the [`Stream<Frames<Frame>>`](fictionet::stdlib::codec::Stream), has an
    /// indefinite length. RFC 2743 requires a definite one.
    Indefinite,
    /// A GSS-API wrapper names a mechanism other than SPNEGO.
    WrongMech,
    /// A field of a NegTokenInit or NegTokenResp is not context-specific,
    /// or comes out of order or twice.
    Field,
    /// A negTokenResp inside a GSS-API wrapper. RFC 4178 section 4.1 wraps
    /// only the first token, and a negTokenResp never comes first.
    WrappedResp,
    /// A NegTokenInit, not a NegTokenInit2, offers no mechanism: it has no
    /// mechTypes, or an empty list.
    MissingMechTypes,
    /// A negState outside the four RFC 4178 defines.
    NegState(i64),
    /// A received or written token has a hintAddress. \[MS-SPNG\] 2.2.1
    /// says a sender must leave it out, even an empty one.
    HintAddress,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::Asn1(_) => f.write_str("malformed ASN.1"),
            Error::TooLong => write!(f, "token longer than {MAX_TOKEN} bytes"),
            Error::TooManyMechs => write!(f, "more than {MAX_MECHS} mechanisms"),
            Error::NotToken => f.write_str("not a GSS-API or SPNEGO token"),
            Error::Indefinite => f.write_str("indefinite length on a token"),
            Error::WrongMech => f.write_str("GSS-API wrapper for a mechanism other than SPNEGO"),
            Error::Field => f.write_str("field out of order, repeated or not context-specific"),
            Error::WrappedResp => f.write_str("negTokenResp inside a GSS-API wrapper"),
            Error::MissingMechTypes => f.write_str("NegTokenInit without mechTypes"),
            Error::NegState(v) => write!(f, "negState {v}, outside 0..=3"),
            Error::HintAddress => f.write_str("hintAddress, which a sender must leave out"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Asn1(e) => Some(e),
            _ => None,
        }
    }
}

impl From<asn1::Error> for Error {
    fn from(e: asn1::Error) -> Error {
        Error::Asn1(e)
    }
}

/// A GSS-API mechanism, named when this module knows its object
/// identifier. Two mechanisms are equal, and hash the same, when their
/// object identifiers are, so `Mech::Other` holding NTLM's identifier
/// equals `Mech::Ntlm`.
#[derive(Clone, Debug)]
pub enum Mech {
    /// SPNEGO itself, 1.3.6.1.5.5.2.
    Spnego,
    /// Kerberos 5, 1.2.840.113554.1.2.2 (RFC 1964).
    Kerberos,
    /// Kerberos 5 under the identifier early Windows wrote by mistake,
    /// 1.2.840.48018.1.2.2. Windows still lists it first.
    MsKerberos,
    /// Kerberos 5 user-to-user, 1.2.840.113554.1.2.2.3.
    KerberosUser2User,
    /// IAKERB, Kerberos through the server, 1.3.6.1.5.2.5 (RFC 9762).
    Iakerb,
    /// NTLM, 1.3.6.1.4.1.311.2.2.10.
    Ntlm,
    /// NEGOEX, the extended negotiation of \[MS-NEGOEX\],
    /// 1.3.6.1.4.1.311.2.2.30.
    NegoEx,
    /// Any other mechanism. A reader never gives this for an identifier
    /// named above: `Other` holding one is written as given and read back
    /// as the named variant, which equals it.
    Other(Oid),
}

impl PartialEq for Mech {
    fn eq(&self, other: &Mech) -> bool {
        self.contents() == other.contents()
    }
}

impl Eq for Mech {}

impl std::hash::Hash for Mech {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.contents().hash(state);
    }
}

/// Each named mechanism, its object identifier's contents, and its dotted
/// form.
static NAMED: [(Mech, &[u8], &str); 7] = [
    (
        Mech::Spnego,
        &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x02],
        "1.3.6.1.5.5.2",
    ),
    (
        Mech::Kerberos,
        &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x12, 0x01, 0x02, 0x02],
        "1.2.840.113554.1.2.2",
    ),
    (
        Mech::MsKerberos,
        &[0x2a, 0x86, 0x48, 0x82, 0xf7, 0x12, 0x01, 0x02, 0x02],
        "1.2.840.48018.1.2.2",
    ),
    (
        Mech::KerberosUser2User,
        &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x12, 0x01, 0x02, 0x02, 0x03],
        "1.2.840.113554.1.2.2.3",
    ),
    (
        Mech::Iakerb,
        &[0x2b, 0x06, 0x01, 0x05, 0x02, 0x05],
        "1.3.6.1.5.2.5",
    ),
    (
        Mech::Ntlm,
        &[0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x02, 0x02, 0x0a],
        "1.3.6.1.4.1.311.2.2.10",
    ),
    (
        Mech::NegoEx,
        &[0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x02, 0x02, 0x1e],
        "1.3.6.1.4.1.311.2.2.30",
    ),
];

impl Mech {
    /// Where a named mechanism is in [`NAMED`].
    fn named(&self) -> Option<usize> {
        Some(match self {
            Mech::Spnego => 0,
            Mech::Kerberos => 1,
            Mech::MsKerberos => 2,
            Mech::KerberosUser2User => 3,
            Mech::Iakerb => 4,
            Mech::Ntlm => 5,
            Mech::NegoEx => 6,
            Mech::Other(_) => return None,
        })
    }

    /// The mechanism an object identifier names.
    pub fn from_oid(oid: &Oid) -> Mech {
        match NAMED.iter().find(|(_, c, _)| *c == oid.as_bytes()) {
            Some((m, _, _)) => m.clone(),
            None => Mech::Other(oid.clone()),
        }
    }

    /// The mechanism whose object identifier has these contents bytes.
    pub fn from_contents(b: &[u8]) -> Result<Mech, Error> {
        Ok(Mech::from_oid(&Oid::from_contents(b)?))
    }

    /// The object identifier's contents bytes, as X.690 encodes them.
    pub fn contents(&self) -> &[u8] {
        match self {
            Mech::Other(oid) => oid.as_bytes(),
            named => named
                .named()
                .and_then(|i| NAMED.get(i))
                .map_or(&[][..], |(_, c, _)| *c),
        }
    }

    /// The whole OBJECT IDENTIFIER element: tag, length and contents.
    fn element(&self) -> Vec<u8> {
        let c = self.contents();
        let mut out = Vec::with_capacity(c.len() + 3);
        out.push(0x06);
        asn1::encode_length(c.len(), &mut out);
        out.extend_from_slice(c);
        out
    }
}

impl fmt::Display for Mech {
    /// Writes the dotted form, such as `1.3.6.1.4.1.311.2.2.10`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Mech::Other(oid) => write!(f, "{oid}"),
            named => f.write_str(
                named
                    .named()
                    .and_then(|i| NAMED.get(i))
                    .map_or("", |(_, _, s)| *s),
            ),
        }
    }
}

/// The GSS-API initial context token of RFC 2743 section 3.1: a
/// mechanism's object identifier, then that mechanism's own token. For
/// SPNEGO the inner token is a [`NegotiationToken::Init`]; for Kerberos it
/// is a two-byte token ID and an AP-REQ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitialContextToken {
    /// The mechanism the token is for.
    pub mech: Mech,
    /// The mechanism's token, as bytes.
    pub inner: Vec<u8>,
}

impl InitialContextToken {
    /// Wraps an initial SPNEGO token for GSS-API. RFC 4178 section 4.1
    /// permits only negTokenInit here; negTokenResp is [`Error::WrappedResp`].
    /// Refuses tokens the writer cannot represent within [`MAX_TOKEN`].
    pub fn spnego(token: &NegotiationToken) -> Result<Self, Error> {
        if matches!(token, NegotiationToken::Resp(_)) {
            return Err(Error::WrappedResp);
        }
        let wrapper = Self {
            mech: Mech::Spnego,
            inner: token.to_bytes()?,
        };
        wrapper.encode()?;
        Ok(wrapper)
    }

    fn decode(b: &[u8]) -> Result<InitialContextToken, Error> {
        if b.len() > MAX_TOKEN {
            return Err(Error::TooLong);
        }
        let h = Header::parse(b, Rules::Ber)?;
        if h.tag != Tag::application(0).as_constructed() {
            return Err(Error::NotToken);
        }
        let Length::Definite(n) = h.length else {
            return Err(Error::Indefinite);
        };
        let end = h.len.checked_add(n).ok_or(Error::TooLong)?;
        if end > b.len() {
            return Err(Error::Asn1(asn1::Error::Truncated));
        }
        if end < b.len() {
            return Err(Error::Asn1(asn1::Error::Trailing));
        }
        let mut r = Reader::new(&b[h.len..end], Rules::Ber);
        let oid = r.read_oid()?;
        Ok(InitialContextToken {
            mech: Mech::from_oid(&oid),
            inner: r.remaining().to_vec(),
        })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let oid = self.mech.element();
        let body = oid
            .len()
            .checked_add(self.inner.len())
            .ok_or(Error::TooLong)?;
        if body > MAX_TOKEN {
            return Err(Error::TooLong);
        }
        let mut out = Vec::with_capacity(body + 4);
        out.push(GSS_TAG);
        asn1::encode_length(body, &mut out);
        out.extend_from_slice(&oid);
        out.extend_from_slice(&self.inner);
        if out.len() > MAX_TOKEN {
            return Err(Error::TooLong);
        }
        if self.mech == Mech::Spnego && self.inner.first() == Some(&RESP_TAG) {
            return Err(Error::WrappedResp);
        }
        Ok(out)
    }
}

/// The ContextFlags bit string of a NegTokenInit: the services the client
/// asks for. It is held as the 32 bits RFC 4178 gives it, first bit
/// highest, so named bit 0 (delegFlag) is `0x8000_0000`. Bits past the
/// 32nd are dropped when read. It is written in DER, with its trailing
/// zero bits left out (X.690 11.2.2), so no flags at all is `03 01 00`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ContextFlags(
    /// Flags in the high bits, as ordered on the wire.
    pub u32,
);

impl ContextFlags {
    /// delegFlag: the server may act as the client.
    pub const DELEG: ContextFlags = ContextFlags(1 << 31);
    /// mutualFlag: the server proves who it is too.
    pub const MUTUAL: ContextFlags = ContextFlags(1 << 30);
    /// replayFlag: replayed messages are detected.
    pub const REPLAY: ContextFlags = ContextFlags(1 << 29);
    /// sequenceFlag: messages out of order are detected.
    pub const SEQUENCE: ContextFlags = ContextFlags(1 << 28);
    /// anonFlag: the client stays anonymous.
    pub const ANON: ContextFlags = ContextFlags(1 << 27);
    /// confFlag: messages can be encrypted.
    pub const CONF: ContextFlags = ContextFlags(1 << 26);
    /// integFlag: messages can be signed.
    pub const INTEG: ContextFlags = ContextFlags(1 << 25);

    /// Whether every flag set in `other` is set here.
    pub fn contains(self, other: ContextFlags) -> bool {
        self.0 & other.0 == other.0
    }

    /// The flags from a bit string's bytes and unused-bit count.
    fn from_bits(bytes: &[u8], unused: u8) -> ContextFlags {
        let mut b = [0u8; 4];
        let n = bytes.len().min(4);
        b[..n].copy_from_slice(&bytes[..n]);
        // BER lets unused bits hold anything; they are not flags.
        if (1..=4).contains(&bytes.len()) && unused <= 7 {
            b[bytes.len() - 1] &= 0xffu8 << unused;
        }
        ContextFlags(u32::from_be_bytes(b))
    }

    /// The bit string's bytes and unused-bit count in DER: up to the last
    /// set bit, and no bytes when no bit is set.
    fn der_bits(self) -> ([u8; 4], usize, u8) {
        let bits = 32 - self.0.trailing_zeros() as usize;
        let len = bits.div_ceil(8);
        (self.0.to_be_bytes(), len, (len * 8 - bits) as u8)
    }
}

impl std::ops::BitOr for ContextFlags {
    type Output = ContextFlags;

    fn bitor(self, rhs: ContextFlags) -> ContextFlags {
        ContextFlags(self.0 | rhs.0)
    }
}

/// The hints of a NegTokenInit2 (\[MS-SPNG\] 2.2.1). Windows sends the
/// name `not_defined_in_RFC4178@please_ignore` and no address.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NegHints {
    /// hintName: a GeneralString, as bytes.
    pub hint_name: Option<Vec<u8>>,
    /// hintAddress, as bytes. \[MS-SPNG\] says a sender must leave it out.
    /// Received and written hint addresses are refused with [`Error::HintAddress`].
    pub hint_address: Option<Vec<u8>>,
}

/// A NegTokenInit (RFC 4178 4.2.1), or a NegTokenInit2 (\[MS-SPNG\]
/// 2.2.1) when `neg_hints` is set. The two share the `[0]` choice and
/// their first three fields. Field `[3]` is the mechListMIC in one and the
/// hints in the other, and the NegTokenInit2 mechListMIC is `[4]`.
///
/// A NegTokenInit must offer at least one mechanism. A NegTokenInit2 may
/// offer none, and then has no mechTypes field: an empty `mech_types` is
/// written as no field. A reader tells the two apart by field `[3]`'s type,
/// or by a mechListMIC at `[4]`. A NegTokenInit2 read with a mechListMIC
/// but no hints gets empty hints, so it is written back as a NegTokenInit2,
/// with an empty `[3]`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NegTokenInit {
    /// mechTypes: the mechanisms offered, most preferred first. At least
    /// one in a NegTokenInit.
    pub mech_types: Vec<Mech>,
    /// reqFlags. RFC 4178 says to send none and ignore any received.
    pub req_flags: Option<ContextFlags>,
    /// mechToken: the first token of the first mechanism offered.
    pub mech_token: Option<Vec<u8>>,
    /// negHints: present only in a NegTokenInit2.
    pub neg_hints: Option<NegHints>,
    /// mechListMIC: the first mechanism's MIC over the encoded mechTypes.
    pub mech_list_mic: Option<Vec<u8>>,
}

/// The state of the negotiation, as the server says in a NegTokenResp.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NegState {
    /// accept-completed: authentication is done and succeeded.
    AcceptCompleted = 0,
    /// accept-incomplete: more tokens are needed.
    AcceptIncomplete = 1,
    /// reject: authentication failed.
    Reject = 2,
    /// request-mic: the client must send a mechListMIC.
    RequestMic = 3,
}

impl NegState {
    /// The state with this ENUMERATED value.
    pub fn from_value(v: i64) -> Result<NegState, Error> {
        Ok(match v {
            0 => NegState::AcceptCompleted,
            1 => NegState::AcceptIncomplete,
            2 => NegState::Reject,
            3 => NegState::RequestMic,
            _ => return Err(Error::NegState(v)),
        })
    }
}

/// A NegTokenResp (RFC 4178 4.2.2). Every field is optional.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NegTokenResp {
    /// negState.
    pub neg_state: Option<NegState>,
    /// supportedMech: the mechanism the server chose, in its first reply.
    pub supported_mech: Option<Mech>,
    /// responseToken: the chosen mechanism's token.
    pub response_token: Option<Vec<u8>>,
    /// mechListMIC.
    pub mech_list_mic: Option<Vec<u8>>,
}

/// A SPNEGO token: the NegotiationToken choice of RFC 4178 4.2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NegotiationToken {
    /// negTokenInit, `[0]`: what a client sends first, or the hints a
    /// Windows server sends before that.
    Init(NegTokenInit),
    /// negTokenResp, `[1]`: every later token.
    Resp(NegTokenResp),
}

impl NegotiationToken {
    fn decode(b: &[u8]) -> Result<NegotiationToken, Error> {
        if b.len() > MAX_TOKEN {
            return Err(Error::TooLong);
        }
        if b.first() == Some(&GSS_TAG) {
            let t = InitialContextToken::parse(b)?;
            if t.mech != Mech::Spnego {
                return Err(Error::WrongMech);
            }
            return match parse_bare(&t.inner)? {
                NegotiationToken::Resp(_) => Err(Error::WrappedResp),
                init => Ok(init),
            };
        }
        parse_bare(b)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let mut total: usize = 0;
        let mut add = |v: &Option<Vec<u8>>| {
            total = total.saturating_add(v.as_ref().map_or(0, Vec::len));
        };
        match self {
            NegotiationToken::Init(t) => {
                if t.mech_types.len() > MAX_MECHS {
                    return Err(Error::TooManyMechs);
                }
                if t.mech_types.is_empty() && t.neg_hints.is_none() {
                    return Err(Error::MissingMechTypes);
                }
                if t.neg_hints
                    .as_ref()
                    .is_some_and(|h| h.hint_address.is_some())
                {
                    return Err(Error::HintAddress);
                }
                add(&t.mech_token);
                add(&t.mech_list_mic);
                if let Some(h) = &t.neg_hints {
                    add(&h.hint_name);
                }
            }
            NegotiationToken::Resp(t) => {
                add(&t.response_token);
                add(&t.mech_list_mic);
            }
        }
        if total > MAX_TOKEN {
            return Err(Error::TooLong);
        }
        let mut w = Writer::new();
        match self {
            NegotiationToken::Init(t) => w.explicit(0, |w| write_init(w, t)),
            NegotiationToken::Resp(t) => w.explicit(1, |w| write_resp(w, t)),
        }
        let out = w.finish()?;
        if out.len() > MAX_TOKEN {
            return Err(Error::TooLong);
        }
        Ok(out)
    }
}

/// Reads a NegotiationToken with no wrapper.
fn parse_bare(b: &[u8]) -> Result<NegotiationToken, Error> {
    if b.len() > MAX_TOKEN {
        return Err(Error::TooLong);
    }
    let mut r = Reader::new(b, Rules::Ber);
    let e = r.read()?;
    r.finish()?;
    let t = e.tag();
    if t.class != Class::ContextSpecific || t.number > 1 {
        return Err(Error::NotToken);
    }
    let mut outer = e.reader()?;
    let seq = outer.read_sequence()?;
    outer.finish()?;
    if t.number == 0 {
        Ok(NegotiationToken::Init(parse_init(seq)?))
    } else {
        Ok(NegotiationToken::Resp(parse_resp(seq)?))
    }
}

/// The one element inside an explicit tag.
fn explicit_one<'a, T>(
    e: &Element<'a>,
    f: impl FnOnce(&mut Reader<'a>) -> Result<T, asn1::Error>,
) -> Result<T, Error> {
    let mut r = e.reader()?;
    let v = f(&mut r)?;
    r.finish()?;
    Ok(v)
}

/// The fields of a sequence whose known fields have context-specific tags
/// `[0]` to `[last]`, in ascending order. Each known field is checked and
/// handed to `f`. Any other element is an addition after the extension
/// marker, which RFC 4178 4.2 says to ignore, whatever its tag; it comes
/// after every known field, so a known field after one is out of order.
fn fields<'a>(
    seq: Reader<'a>,
    last: u32,
    mut f: impl FnMut(u32, &Element<'a>) -> Result<(), Error>,
) -> Result<(), Error> {
    let mut prev: Option<u32> = None;
    let mut extended = false;
    for e in seq {
        let e = e?;
        let t = e.tag();
        if t.class != Class::ContextSpecific || t.number > last {
            extended = true;
            continue;
        }
        if extended || prev.is_some_and(|p| t.number <= p) {
            return Err(Error::Field);
        }
        prev = Some(t.number);
        f(t.number, &e)?;
    }
    Ok(())
}

fn parse_init(seq: Reader<'_>) -> Result<NegTokenInit, Error> {
    let mut t = NegTokenInit::default();
    fields(seq, 4, |n, e| {
        match n {
            0 => {
                let mut list = explicit_one(e, |r| r.read_sequence())?;
                while !list.is_empty() {
                    if t.mech_types.len() >= MAX_MECHS {
                        return Err(Error::TooManyMechs);
                    }
                    t.mech_types.push(Mech::from_oid(&list.read_oid()?));
                }
            }
            1 => {
                let bits = explicit_one(e, |r| r.read_bit_string())?;
                t.req_flags = Some(ContextFlags::from_bits(bits.bytes(), bits.unused()));
            }
            2 => t.mech_token = Some(explicit_one(e, |r| r.read_octet_string())?.into_owned()),
            3 => {
                let mut r = e.reader()?;
                if r.peek()?.tag().same_type(Tag::SEQUENCE) {
                    t.neg_hints = Some(parse_hints(r.read_sequence()?)?);
                } else {
                    t.mech_list_mic = Some(r.read_octet_string()?.into_owned());
                }
                r.finish()?;
            }
            // After hints, [4] is the NegTokenInit2 mechListMIC. After a
            // mechListMIC at [3], it is an unknown field, and RFC 4178 4.2
            // says to ignore it. With no [3] it may be either, so it is the
            // mechListMIC only if it holds an OCTET STRING.
            4 if t.neg_hints.is_some() || (t.mech_list_mic.is_none() && holds_octet_string(e)) => {
                t.mech_list_mic = Some(explicit_one(e, |r| r.read_octet_string())?.into_owned());
                // A NegTokenInit2 without hints: given empty ones, so it
                // is written back as a NegTokenInit2, MIC at [4].
                t.neg_hints.get_or_insert_with(NegHints::default);
            }
            // A [4] that is not a mechListMIC is an addition, skipped.
            _ => {}
        }
        Ok(())
    })?;
    // RFC 4178 3.2 and 4.2.1: a NegTokenInit offers one or more
    // mechanisms. A NegTokenInit2 may leave the list out.
    if t.mech_types.is_empty() && t.neg_hints.is_none() {
        return Err(Error::MissingMechTypes);
    }
    Ok(t)
}

/// Whether an explicit tag holds an OCTET STRING, in either form, first.
fn holds_octet_string(e: &Element<'_>) -> bool {
    e.reader()
        .and_then(|r| r.peek())
        .is_ok_and(|x| x.tag().same_type(Tag::OCTET_STRING))
}

fn parse_hints(mut s: Reader<'_>) -> Result<NegHints, Error> {
    let mut h = NegHints::default();
    if let Some(e) = s.read_optional(Tag::context(0))? {
        h.hint_name =
            Some(explicit_one(&e, |r| r.read_string_bytes(StringKind::General))?.into_owned());
    }
    if let Some(e) = s.read_optional(Tag::context(1))? {
        h.hint_address = Some(explicit_one(&e, |r| r.read_octet_string())?.into_owned());
    }
    s.finish()?;
    Ok(h)
}

fn parse_resp(seq: Reader<'_>) -> Result<NegTokenResp, Error> {
    let mut t = NegTokenResp::default();
    fields(seq, 3, |n, e| {
        match n {
            0 => {
                let v = explicit_one(e, |r| r.read_enumerated())?;
                let v = v.to_i64().ok_or(Error::Asn1(asn1::Error::Integer))?;
                t.neg_state = Some(NegState::from_value(v)?);
            }
            1 => t.supported_mech = Some(Mech::from_oid(&explicit_one(e, |r| r.read_oid())?)),
            2 => t.response_token = Some(explicit_one(e, |r| r.read_octet_string())?.into_owned()),
            3 => t.mech_list_mic = Some(explicit_one(e, |r| r.read_octet_string())?.into_owned()),
            // `fields` hands over only [0] to [3].
            _ => {}
        }
        Ok(())
    })?;
    Ok(t)
}

fn write_init(w: &mut Writer, t: &NegTokenInit) {
    w.sequence(|w| {
        if !t.mech_types.is_empty() {
            w.explicit(0, |w| {
                w.sequence(|w| {
                    for m in &t.mech_types {
                        w.encoded(&m.element());
                    }
                })
            });
        }
        if let Some(f) = t.req_flags {
            let (bytes, len, unused) = f.der_bits();
            w.explicit(1, |w| w.bit_string(&bytes[..len], unused));
        }
        if let Some(tok) = &t.mech_token {
            w.explicit(2, |w| w.octet_string(tok));
        }
        match &t.neg_hints {
            Some(h) => {
                w.explicit(3, |w| {
                    w.sequence(|w| {
                        if let Some(name) = &h.hint_name {
                            w.explicit(0, |w| w.string_bytes(StringKind::General, name));
                        }
                    })
                });
                if let Some(mic) = &t.mech_list_mic {
                    w.explicit(4, |w| w.octet_string(mic));
                }
            }
            None => {
                if let Some(mic) = &t.mech_list_mic {
                    w.explicit(3, |w| w.octet_string(mic));
                }
            }
        }
    });
}

fn write_resp(w: &mut Writer, t: &NegTokenResp) {
    w.sequence(|w| {
        if let Some(s) = t.neg_state {
            w.explicit(0, |w| w.enumerated(s as i64));
        }
        if let Some(m) = &t.supported_mech {
            w.explicit(1, |w| w.encoded(&m.element()));
        }
        if let Some(tok) = &t.response_token {
            w.explicit(2, |w| w.octet_string(tok));
        }
        if let Some(mic) = &t.mech_list_mic {
            w.explicit(3, |w| w.octet_string(mic));
        }
    });
}

/// How long the token at the start of `b` is. It returns `Ok(None)` if `b`
/// holds only part of one. The token must start with a GSS-API wrapper, a
/// negTokenInit or a negTokenResp, with a definite length; only its outer
/// header is checked.
pub fn token_len(b: &[u8]) -> Result<Option<usize>, Error> {
    token_len_limited(b, MAX_TOKEN)
}

fn token_len_limited(b: &[u8], limit: usize) -> Result<Option<usize>, Error> {
    let Some(&first) = b.first() else {
        return Ok(None);
    };
    if !matches!(first, GSS_TAG | INIT_TAG | RESP_TAG) {
        return Err(Error::NotToken);
    }
    let Some(prefix) = asn1::Prefix::parse(b, Rules::Ber)? else {
        return Ok(None);
    };
    prefix.header()?;
    prefix.frame_len(b.len(), limit).map_err(|e| match e {
        asn1::Error::Indefinite => Error::Indefinite,
        asn1::Error::TooLong => Error::TooLong,
        e => e.into(),
    })
}

impl Wire for InitialContextToken {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole wrapper from `bytes`, which must hold nothing else.
    /// Reads BER. Refuses indefinite wrappers, wrapped negTokenResp, and
    /// input or DER output over [`MAX_TOKEN`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let value = Self::decode(bytes)?;
        value.encode()?;
        Ok(value)
    }

    /// Appends the wrapper as DER. It fails with [`Error::TooLong`] if
    /// the result would be longer than [`MAX_TOKEN`].
    /// Refuses a SPNEGO wrapper containing negTokenResp.
    /// Refuses values that change when encoded. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.encode()?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
    fn to_bytes(&self) -> Result<Vec<u8>, Self::WriteError> {
        self.encode()
    }
}

impl Wire for NegotiationToken {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole token from `bytes`, which must hold nothing else. A
    /// negTokenInit may be inside a GSS-API wrapper, as a first token is,
    /// or not. A negTokenResp must not be wrapped (RFC 4178 section 4.1),
    /// and gives [`Error::WrappedResp`] if it is. A wrapper must name
    /// SPNEGO.
    /// Reads BER. Refuses invalid fields, exceeded mechanism lists, hintAddress,
    /// and input or DER output over [`MAX_TOKEN`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let value = Self::decode(bytes)?;
        value.encode()?;
        Ok(value)
    }

    /// Appends the token as DER, without a GSS-API wrapper, as every token
    /// after the first is sent. It fails if the result would be longer than
    /// [`MAX_TOKEN`], if a NegTokenInit offers more than [`MAX_MECHS`]
    /// mechanisms or, without hints, none, if hints hold a hintAddress, or
    /// if a value cannot be written.
    /// Refuses values that change when encoded. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.encode()?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
    fn to_bytes(&self) -> Result<Vec<u8>, Self::WriteError> {
        self.encode()
    }
}

/// One bounded message's bytes, with only its framing checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(pub Vec<u8>);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Self::parse_prefix(bytes, &Self::default_limit())? {
            Some((data, used)) if used == bytes.len() => Ok(Self(data)),
            Some(_) => Err(asn1::Error::Trailing.into()),
            None => Err(asn1::Error::Truncated.into()),
        }
    }
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        match token_len_limited(&self.0, MAX_TOKEN)? {
            Some(n) if n == self.0.len() => {}
            Some(_) => return Err(asn1::Error::Trailing.into()),
            None => return Err(asn1::Error::Truncated.into()),
        }
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Frames one SPNEGO message and yields its uninterpreted bytes.
    /// Partial input needs more bytes, including at EOF. The stream reports truncation.
    Frame => (Vec<u8>, Error, usize);
    name = "SPNEGO";
    default { MAX_TOKEN }
    normalize(limit) { limit.min(MAX_TOKEN) }
    capacity(limit) { (*limit).max(asn1::HEADER_ROOM) }
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Error> {
        Ok(token_len_limited(input, *limit)?.map(|n| (input[..n].to_vec(), n)))
    }
}


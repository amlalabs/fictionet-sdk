//! Fixed option fields from RFC 4861 section 4.6 and RFC 2464 section 6.

use super::{Error, NdOption, PrefixInformation};
use fictionet_codec::emit::PutArray;
use fictionet_pz::network_endian::{U16, U32};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// Source and Target Link-Layer Address bodies on Ethernet (RFC 2464
/// section 8).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct LinkBody {
    pub address: [u8; 6],
}

/// The Prefix Information body (RFC 4861 section 4.6.2).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct PrefixBody {
    pub prefix_len: u8,
    pub flags: u8,
    pub valid_lifetime: U32,
    pub preferred_lifetime: U32,
    pub reserved: U32,
    pub prefix: [u8; 16],
}

/// The MTU body (RFC 4861 section 4.6.4).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct MtuBody {
    pub reserved: U16,
    pub mtu: U32,
}

/// The Redirected Header body before the packet (RFC 4861 section 4.6.3).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct RedirectBody {
    pub reserved: U16,
    pub reserved_more: U32,
}

/// The longest fixed part of an option body: Prefix Information's 30
/// octets after the type and length.
pub(super) const FIXED_MAX: usize = 30;

/// The octets of an option's fixed fields after its type and length
/// (RFC 4861 section 4.6, RFC 2464 section 6): the rest of a body is data.
#[inline]
pub(super) fn fixed_len(option: NdOption) -> usize {
    match option {
        NdOption::SourceLinkLayer(_)
        | NdOption::TargetLinkLayer(_)
        | NdOption::Mtu(_)
        | NdOption::RedirectedHeader(_) => 6,
        NdOption::PrefixInformation(_) => FIXED_MAX,
        NdOption::Unknown { .. } => 0,
    }
}

/// Where the byte path is inside an option: after its type, or gathering
/// its fixed fields, which `whole` then reads as the slice path does.
pub(super) enum Fields {
    Ignore,
    Kind(u8),
    Body { have: usize, bytes: [u8; FIXED_MAX] },
}

impl Fields {
    pub(super) fn start(byte: u8) -> Self {
        Self::Kind(byte)
    }

    /// The option's type and length, at its second octet.
    pub(super) fn header(&self, byte: u8) -> Result<(u8, u8), Error> {
        match self {
            Self::Kind(kind) => Ok((*kind, byte)),
            _ => Err(Error::Cut),
        }
    }

    pub(super) fn body(option: NdOption) -> Self {
        if fixed_len(option) == 0 {
            Self::Ignore
        } else {
            Self::Body {
                have: 0,
                bytes: [0; FIXED_MAX],
            }
        }
    }

    /// One octet of the body of `option`: the option its fixed fields give
    /// once they are all in.
    pub(super) fn byte(
        &mut self,
        option: NdOption,
        byte: u8,
        sending: bool,
    ) -> Result<Option<NdOption>, Error> {
        match self {
            Self::Ignore => Ok(None),
            Self::Kind(_) => Err(Error::Cut),
            Self::Body { have, bytes } => {
                let at = *have;
                if at >= FIXED_MAX {
                    return Err(Error::Cut);
                }
                bytes[at] = byte;
                let count = at + 1;
                *have = count;
                if count < fixed_len(option) {
                    return Ok(None);
                }
                let found = whole(option, &bytes[..count], sending);
                *self = Self::Ignore;
                match found {
                    Some(Ok(option)) => Ok(Some(option)),
                    Some(Err(error)) => Err(error),
                    None => Err(Error::Cut),
                }
            }
        }
    }
}

#[inline]
fn link(source: bool, wire: &LinkBody) -> NdOption {
    if source {
        NdOption::SourceLinkLayer(wire.address)
    } else {
        NdOption::TargetLinkLayer(wire.address)
    }
}

#[inline]
fn prefix(wire: &PrefixBody, sending: bool) -> Result<NdOption, Error> {
    if sending {
        sent_prefix(wire)?;
    }
    Ok(NdOption::PrefixInformation(PrefixInformation {
        prefix_len: wire.prefix_len,
        on_link: wire.flags & 0x80 != 0,
        autonomous: wire.flags & 0x40 != 0,
        valid_lifetime: wire.valid_lifetime.get(),
        preferred_lifetime: wire.preferred_lifetime.get(),
        prefix: u128::from_be_bytes(wire.prefix),
    }))
}

#[inline]
fn mtu(wire: &MtuBody, sending: bool) -> Result<NdOption, Error> {
    if sending && wire.reserved.get() != 0 {
        return Err(Error::Reserved);
    }
    Ok(NdOption::Mtu(wire.mtu.get()))
}

#[inline]
fn redirect(wire: &RedirectBody, sending: bool) -> Result<(), Error> {
    if sending && ((wire.reserved.get() != 0) || wire.reserved_more.get() != 0) {
        return Err(Error::Reserved);
    }
    Ok(())
}

/// The option after its whole body, read straight from `body` (the bytes
/// after the type and length): what `Fields::body(option)` gives, byte by
/// byte, at the option's last byte. `None` when `body` stops inside the
/// fixed fields.
#[inline]
pub(super) fn whole(
    option: NdOption,
    body: &[u8],
    sending: bool,
) -> Option<Result<NdOption, Error>> {
    match option {
        NdOption::SourceLinkLayer(_) | NdOption::TargetLinkLayer(_) => {
            match LinkBody::read_from_prefix(body) {
                Ok((wire, _)) => Some(Ok(link(
                    matches!(option, NdOption::SourceLinkLayer(_)),
                    &wire,
                ))),
                Err(_) => None,
            }
        }
        NdOption::PrefixInformation(_) => match PrefixBody::read_from_prefix(body) {
            Ok((wire, _)) => Some(prefix(&wire, sending)),
            Err(_) => None,
        },
        NdOption::Mtu(_) => match MtuBody::read_from_prefix(body) {
            Ok((wire, _)) => Some(mtu(&wire, sending)),
            Err(_) => None,
        },
        NdOption::RedirectedHeader(_) => match RedirectBody::read_from_prefix(body) {
            Ok((wire, _)) => Some(match redirect(&wire, sending) {
                Ok(()) => Ok(option),
                Err(error) => Err(error),
            }),
            Err(_) => None,
        },
        NdOption::Unknown { .. } => Some(Ok(option)),
    }
}

/// What RFC 4861 section 4.6.2 asks of a sender's Prefix Information:
/// Reserved1 and Reserved2 zero, a Prefix Length of at most 128, every
/// prefix bit after the Prefix Length zero, and a Preferred Lifetime no
/// greater than the Valid Lifetime (section 6.2.1 AdvPreferredLifetime).
pub(super) fn sent_prefix(wire: &PrefixBody) -> Result<(), Error> {
    if (wire.flags & 0x3f != 0) || wire.reserved.get() != 0 {
        return Err(Error::Reserved);
    }
    if wire.prefix_len > 128 {
        return Err(Error::PrefixLength);
    }
    if wire.prefix_len < 128 {
        let prefix = u128::from_be_bytes(wire.prefix);
        if prefix & (u128::MAX >> u32::from(wire.prefix_len)) != 0 {
            return Err(Error::PrefixBits);
        }
    }
    if wire.preferred_lifetime.get() > wire.valid_lifetime.get() {
        return Err(Error::PreferredLifetime);
    }
    Ok(())
}

/// The type and length octets that start an option.
#[inline]
pub(super) const fn header(kind: u8, units: u8) -> PutArray<2> {
    PutArray::new([kind, units])
}

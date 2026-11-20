//! Fixed option fields from RFC 4861 section 4.6 and RFC 2464 section 6.

use super::{Error, NdOption, PrefixInformation, fixed};
use fictionet_codec::error::Flaw;
use fictionet_codec::{Layout, layout};

layout! {
    pub struct OptionHeader {
        kind: u8,
        units: u8,
    }
}

layout! {
    pub struct LinkBody {
        address: [u8; 6],
    }
}

layout! {
    pub struct PrefixBody {
        prefix_len: u8,
        flags: u8,
        valid_lifetime: u32 be,
        preferred_lifetime: u32 be,
        reserved: u32 be,
        prefix: [u8; 16],
    }
}

layout! {
    pub struct MtuBody {
        reserved: u16 be,
        mtu: u32 be,
    }
}

layout! {
    pub struct RedirectBody {
        reserved: u16 be,
        reserved_more: u32 be,
    }
}

pub(super) enum Fields {
    Ignore,
    Header(<OptionHeader as Layout<'static>>::Parser),
    Link {
        source: bool,
        parser: <LinkBody as Layout<'static>>::Parser,
    },
    Prefix(<PrefixBody as Layout<'static>>::Parser),
    Mtu(<MtuBody as Layout<'static>>::Parser),
    Redirect(<RedirectBody as Layout<'static>>::Parser),
}

impl Fields {
    pub(super) fn start(byte: u8) -> Result<Self, Error> {
        let mut parser = OptionHeader::parser();
        match fixed::read(&mut parser, byte)? {
            None => Ok(Self::Header(parser)),
            Some(_) => Err(Error::Cut),
        }
    }

    pub(super) fn header(&mut self, byte: u8) -> Result<OptionHeader, Error> {
        match self {
            Self::Header(parser) => match fixed::read(parser, byte)? {
                Some(header) => Ok(header),
                None => Err(Error::Cut),
            },
            _ => Err(Error::Cut),
        }
    }

    pub(super) fn body(value: NdOption) -> Self {
        match value {
            NdOption::SourceLinkLayer(_) => Self::Link {
                source: true,
                parser: LinkBody::parser(),
            },
            NdOption::TargetLinkLayer(_) => Self::Link {
                source: false,
                parser: LinkBody::parser(),
            },
            NdOption::PrefixInformation(_) => Self::Prefix(PrefixBody::parser()),
            NdOption::Mtu(_) => Self::Mtu(MtuBody::parser()),
            NdOption::RedirectedHeader(_) => Self::Redirect(RedirectBody::parser()),
            NdOption::Unknown { .. } => Self::Ignore,
        }
    }

    pub(super) fn byte(&mut self, byte: u8, sending: bool) -> Result<Option<NdOption>, Error> {
        match self {
            Self::Ignore => Ok(None),
            Self::Header(_) => Err(Error::Cut),
            Self::Link { source, parser } => match fixed::read(parser, byte)? {
                None => Ok(None),
                Some(wire) => Ok(Some(link(*source, &wire))),
            },
            Self::Prefix(parser) => match fixed::read(parser, byte)? {
                None => Ok(None),
                Some(wire) => Ok(Some(prefix(&wire, sending)?)),
            },
            Self::Mtu(parser) => match fixed::read(parser, byte)? {
                None => Ok(None),
                Some(wire) => Ok(Some(mtu(&wire, sending)?)),
            },
            Self::Redirect(parser) => {
                if let Some(wire) = fixed::read(parser, byte)? {
                    redirect(&wire, sending)?;
                    *self = Self::Ignore;
                }
                Ok(None)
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
        valid_lifetime: wire.valid_lifetime,
        preferred_lifetime: wire.preferred_lifetime,
        prefix: u128::from_be_bytes(wire.prefix),
    }))
}

#[inline]
fn mtu(wire: &MtuBody, sending: bool) -> Result<NdOption, Error> {
    if sending && wire.reserved != 0 {
        return Err(Error::Reserved);
    }
    Ok(NdOption::Mtu(wire.mtu))
}

#[inline]
fn redirect(wire: &RedirectBody, sending: bool) -> Result<(), Error> {
    if sending && ((wire.reserved != 0) || wire.reserved_more != 0) {
        return Err(Error::Reserved);
    }
    Ok(())
}

/// The option after its whole body, read straight from `body` (the bytes
/// after the type and length): what `Fields::body(option)` gives, byte by
/// byte, at the option's last byte. `None` when `body` stops inside the
/// fixed fields.
#[inline]
pub(super) fn whole(option: NdOption, body: &[u8], sending: bool) -> Option<Result<NdOption, Error>> {
    match option {
        NdOption::SourceLinkLayer(_) | NdOption::TargetLinkLayer(_) => match LinkBody::read(body) {
            Some((wire, _)) => Some(Ok(link(
                matches!(option, NdOption::SourceLinkLayer(_)),
                &wire,
            ))),
            None => None,
        },
        NdOption::PrefixInformation(_) => match PrefixBody::read(body) {
            Some((wire, _)) => Some(prefix(&wire, sending)),
            None => None,
        },
        NdOption::Mtu(_) => match MtuBody::read(body) {
            Some((wire, _)) => Some(mtu(&wire, sending)),
            None => None,
        },
        NdOption::RedirectedHeader(_) => match RedirectBody::read(body) {
            Some((wire, _)) => Some(match redirect(&wire, sending) {
                Ok(()) => Ok(option),
                Err(error) => Err(error),
            }),
            None => None,
        },
        NdOption::Unknown { .. } => Some(Ok(option)),
    }
}

/// What RFC 4861 section 4.6.2 asks of a sender's Prefix Information:
/// Reserved1 and Reserved2 zero, a Prefix Length of at most 128, every
/// prefix bit after the Prefix Length zero, and a Preferred Lifetime no
/// greater than the Valid Lifetime (section 6.2.1 AdvPreferredLifetime).
fn sent_prefix(wire: &PrefixBody) -> Result<(), Error> {
    if (wire.flags & 0x3f != 0) || wire.reserved != 0 {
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
    if wire.preferred_lifetime > wire.valid_lifetime {
        return Err(Error::PreferredLifetime);
    }
    Ok(())
}

pub(super) fn emitter<T: Layout<'static, Error = Flaw>>(
    value: &T::Value,
) -> Result<T::Emitter, Error> {
    match T::emitter(value, &[]) {
        Ok(emitter) => Ok(emitter),
        Err(_) => Err(Error::Length),
    }
}

pub(super) fn header(
    tag: u8,
    units: u8,
) -> Result<<OptionHeader as Layout<'static>>::Emitter, Error> {
    emitter::<OptionHeader>(&OptionHeader { kind: tag, units })
}

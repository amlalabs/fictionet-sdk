//! Fixed ND headers. Reserved fields are retained on receive and zero on send.

use super::{Error, Header, kind};
use fictionet_codec::error::Flaw;
use fictionet_codec::layout;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::{Emit, Fed, Layout, Parse};

layout! {
    pub struct Solicitation {
        kind: u8,
        code: u8,
        checksum: u16 be,
        reserved: u32 be,
    }
}

layout! {
    pub struct Advertisement {
        kind: u8,
        code: u8,
        checksum: u16 be,
        hop_limit: u8,
        flags: u8,
        lifetime: u16 be,
        reachable: u32 be,
        retrans: u32 be,
    }
}

layout! {
    pub struct Neighbor {
        kind: u8,
        code: u8,
        checksum: u16 be,
        flags: u32 be,
        target: [u8; 16],
    }
}

layout! {
    pub struct Redirect {
        kind: u8,
        code: u8,
        checksum: u16 be,
        reserved: u32 be,
        target: [u8; 16],
        destination: [u8; 16],
    }
}

pub(super) enum Fixed {
    Start,
    Solicitation(<Solicitation as Layout<'static>>::Parser),
    Advertisement(<Advertisement as Layout<'static>>::Parser),
    Neighbor(<Neighbor as Layout<'static>>::Parser),
    Redirect(<Redirect as Layout<'static>>::Parser),
}

pub(super) fn read<P: Parse<Error = Flaw> + Bytewise>(
    parser: &mut P,
    byte: u8,
) -> Result<Option<P::Out>, Error> {
    parser.byte(byte);
    match parser.next() {
        Some(Ok(Fed::Last(value))) => Ok(Some(value)),
        None => Ok(None),
        Some(Ok(Fed::More(_))) | Some(Err(_)) => Err(Error::Cut),
    }
}

#[inline]
fn finish(code: u8, header: Header) -> Result<Option<Header>, Error> {
    if code != 0 {
        return Err(Error::Code);
    }
    Ok(Some(header))
}

#[inline]
fn advertisement(wire: &Advertisement) -> Result<Option<Header>, Error> {
    finish(
        wire.code,
        Header::RouterAdvertisement {
            cur_hop_limit: wire.hop_limit,
            managed: wire.flags & 0x80 != 0,
            other: wire.flags & 0x40 != 0,
            router_lifetime: wire.lifetime,
            reachable_time: wire.reachable,
            retrans_timer: wire.retrans,
        },
    )
}

#[inline]
fn neighbor(wire: &Neighbor) -> Result<Option<Header>, Error> {
    let target = u128::from_be_bytes(wire.target);
    let header = if wire.kind == kind::NEIGHBOR_SOLICITATION {
        Header::NeighborSolicitation { target }
    } else {
        Header::NeighborAdvertisement {
            router: wire.flags & 0x8000_0000 != 0,
            solicited: wire.flags & 0x4000_0000 != 0,
            overrides: wire.flags & 0x2000_0000 != 0,
            target,
        }
    };
    finish(wire.code, header)
}

#[inline]
fn redirect(wire: &Redirect) -> Result<Option<Header>, Error> {
    finish(
        wire.code,
        Header::Redirect {
            target: u128::from_be_bytes(wire.target),
            destination: u128::from_be_bytes(wire.destination),
        },
    )
}

/// The whole fixed header at the start of `bytes`, read straight from the
/// slice, and its size: what `Fixed::byte` gives, from `Start`, on its last
/// byte. `None` when `bytes` stop inside the header or the kind is not one
/// of the five.
#[inline]
pub(super) fn whole(bytes: &[u8]) -> Option<(Result<Option<Header>, Error>, usize)> {
    if bytes.is_empty() {
        return None;
    }
    match bytes[0] {
        kind::ROUTER_SOLICITATION => match Solicitation::read(bytes) {
            Some((wire, size)) => Some((finish(wire.code, Header::RouterSolicitation), size)),
            None => None,
        },
        kind::ROUTER_ADVERTISEMENT => match Advertisement::read(bytes) {
            Some((wire, size)) => Some((advertisement(&wire), size)),
            None => None,
        },
        kind::NEIGHBOR_SOLICITATION | kind::NEIGHBOR_ADVERTISEMENT => match Neighbor::read(bytes) {
            Some((wire, size)) => Some((neighbor(&wire), size)),
            None => None,
        },
        kind::REDIRECT => match Redirect::read(bytes) {
            Some((wire, size)) => Some((redirect(&wire), size)),
            None => None,
        },
        _ => None,
    }
}

impl Fixed {
    /// No octet of the header has been taken.
    #[inline]
    pub(super) fn is_start(&self) -> bool {
        matches!(self, Self::Start)
    }

    pub(super) fn byte(&mut self, byte: u8) -> Result<Option<Header>, Error> {
        if matches!(self, Self::Start) {
            *self = match byte {
                kind::ROUTER_SOLICITATION => Self::Solicitation(Solicitation::parser()),
                kind::ROUTER_ADVERTISEMENT => Self::Advertisement(Advertisement::parser()),
                kind::NEIGHBOR_SOLICITATION | kind::NEIGHBOR_ADVERTISEMENT => {
                    Self::Neighbor(Neighbor::parser())
                }
                kind::REDIRECT => Self::Redirect(Redirect::parser()),
                _ => return Err(Error::Type),
            };
        }
        match self {
            Self::Start => Err(Error::Type),
            Self::Solicitation(parser) => match read(parser, byte)? {
                None => Ok(None),
                Some(wire) => finish(wire.code, Header::RouterSolicitation),
            },
            Self::Advertisement(parser) => match read(parser, byte)? {
                None => Ok(None),
                Some(wire) => advertisement(&wire),
            },
            Self::Neighbor(parser) => match read(parser, byte)? {
                None => Ok(None),
                Some(wire) => neighbor(&wire),
            },
            Self::Redirect(parser) => match read(parser, byte)? {
                None => Ok(None),
                Some(wire) => redirect(&wire),
            },
        }
    }
}

fn write<T: Layout<'static, Error = Flaw>>(
    value: &T::Value,
    room: &mut [u8],
) -> Result<(usize, bool), Error> {
    let mut emitter = match T::emitter(value, &[]) {
        Ok(emitter) => emitter,
        Err(_) => return Err(Error::Length),
    };
    Ok(emitter.emit(room))
}

pub(super) fn emit(header: Header, checksum: u16, room: &mut [u8]) -> Result<(usize, bool), Error> {
    match header {
        Header::RouterSolicitation => write::<Solicitation>(
            &Solicitation {
                kind: kind::ROUTER_SOLICITATION,
                code: 0,
                checksum,
                reserved: 0,
            },
            room,
        ),
        Header::RouterAdvertisement {
            cur_hop_limit,
            managed,
            other,
            router_lifetime,
            reachable_time,
            retrans_timer,
        } => write::<Advertisement>(
            &Advertisement {
                kind: kind::ROUTER_ADVERTISEMENT,
                code: 0,
                checksum,
                hop_limit: cur_hop_limit,
                flags: (u8::from(managed) << 7) | (u8::from(other) << 6),
                lifetime: router_lifetime,
                reachable: reachable_time,
                retrans: retrans_timer,
            },
            room,
        ),
        Header::NeighborSolicitation { target } => write::<Neighbor>(
            &Neighbor {
                kind: kind::NEIGHBOR_SOLICITATION,
                code: 0,
                checksum,
                flags: 0,
                target: target.to_be_bytes(),
            },
            room,
        ),
        Header::NeighborAdvertisement {
            router,
            solicited,
            overrides,
            target,
        } => write::<Neighbor>(
            &Neighbor {
                kind: kind::NEIGHBOR_ADVERTISEMENT,
                code: 0,
                checksum,
                flags: (u32::from(router) << 31)
                    | (u32::from(solicited) << 30)
                    | (u32::from(overrides) << 29),
                target: target.to_be_bytes(),
            },
            room,
        ),
        Header::Redirect {
            target,
            destination,
        } => write::<Redirect>(
            &Redirect {
                kind: kind::REDIRECT,
                code: 0,
                checksum,
                reserved: 0,
                target: target.to_be_bytes(),
                destination: destination.to_be_bytes(),
            },
            room,
        ),
    }
}

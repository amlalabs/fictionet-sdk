//! Fixed ND headers. Reserved fields are retained on receive and zero on send.

use super::{Error, Header, kind};
use fictionet_pz::network_endian::{U16, U32};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, SizeError, Unaligned};

/// Router Solicitation (RFC 4861 section 4.1).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Solicitation {
    pub kind: u8,
    pub code: u8,
    pub checksum: U16,
    pub reserved: U32,
}

/// Router Advertisement (RFC 4861 section 4.2).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Advertisement {
    pub kind: u8,
    pub code: u8,
    pub checksum: U16,
    pub hop_limit: u8,
    pub flags: u8,
    pub lifetime: U16,
    pub reachable: U32,
    pub retrans: U32,
}

/// Neighbor Solicitation and Advertisement (RFC 4861 sections 4.3, 4.4).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Neighbor {
    pub kind: u8,
    pub code: u8,
    pub checksum: U16,
    pub flags: U32,
    pub target: [u8; 16],
}

/// Redirect (RFC 4861 section 4.5).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Redirect {
    pub kind: u8,
    pub code: u8,
    pub checksum: U16,
    pub reserved: U32,
    pub target: [u8; 16],
    pub destination: [u8; 16],
}

/// The longest fixed header: a Redirect's 40 octets.
pub(super) const FIXED_MAX: usize = 40;

/// The octets of the fixed header a message of type `kind` starts with,
/// or 0 when the type is not one of the five.
#[inline]
pub(super) fn size(kind: u8) -> usize {
    match kind {
        kind::ROUTER_SOLICITATION => 8,
        kind::ROUTER_ADVERTISEMENT => 16,
        kind::NEIGHBOR_SOLICITATION | kind::NEIGHBOR_ADVERTISEMENT => 24,
        kind::REDIRECT => FIXED_MAX,
        _ => 0,
    }
}

/// Where the byte path is in the fixed header: before its first octet, or
/// gathering its octets, which `whole` then reads as the slice path does.
pub(super) enum Fixed {
    Start,
    Body { have: usize, bytes: [u8; FIXED_MAX] },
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
            router_lifetime: wire.lifetime.get(),
            reachable_time: wire.reachable.get(),
            retrans_timer: wire.retrans.get(),
        },
    )
}

#[inline]
fn neighbor(wire: &Neighbor) -> Result<Option<Header>, Error> {
    let target = u128::from_be_bytes(wire.target);
    let header = if wire.kind == kind::NEIGHBOR_SOLICITATION {
        Header::NeighborSolicitation { target }
    } else {
        let flags = wire.flags.get();
        Header::NeighborAdvertisement {
            router: flags & 0x8000_0000 != 0,
            solicited: flags & 0x4000_0000 != 0,
            overrides: flags & 0x2000_0000 != 0,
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
        kind::ROUTER_SOLICITATION => match Solicitation::read_from_prefix(bytes) {
            Ok((wire, _)) => Some((finish(wire.code, Header::RouterSolicitation), 8)),
            Err(_) => None,
        },
        kind::ROUTER_ADVERTISEMENT => match Advertisement::read_from_prefix(bytes) {
            Ok((wire, _)) => Some((advertisement(&wire), 16)),
            Err(_) => None,
        },
        kind::NEIGHBOR_SOLICITATION | kind::NEIGHBOR_ADVERTISEMENT => {
            match Neighbor::read_from_prefix(bytes) {
                Ok((wire, _)) => Some((neighbor(&wire), 24)),
                Err(_) => None,
            }
        }
        kind::REDIRECT => match Redirect::read_from_prefix(bytes) {
            Ok((wire, _)) => Some((redirect(&wire), FIXED_MAX)),
            Err(_) => None,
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

    /// One octet of the header: the header once its last octet is in.
    pub(super) fn byte(&mut self, byte: u8) -> Result<Option<Header>, Error> {
        if matches!(self, Self::Start) {
            if size(byte) == 0 {
                return Err(Error::Type);
            }
            *self = Self::Body {
                have: 0,
                bytes: [0; FIXED_MAX],
            };
        }
        match self {
            Self::Start => Err(Error::Type),
            Self::Body { have, bytes } => {
                let at = *have;
                if at >= FIXED_MAX {
                    return Err(Error::Cut);
                }
                bytes[at] = byte;
                let count = at + 1;
                *have = count;
                if count < size(bytes[0]) {
                    return Ok(None);
                }
                match whole(&bytes[..count]) {
                    Some((found, _)) => found,
                    None => Err(Error::Cut),
                }
            }
        }
    }
}

/// The count of octets a fixed header of `size` took, or `Length` when
/// the room was shorter.
#[inline]
fn written(result: Result<(), SizeError>, size: usize) -> Result<usize, Error> {
    match result {
        Ok(()) => Ok(size),
        Err(_) => Err(Error::Length),
    }
}

/// Writes the fixed header of `header`, with `checksum` and zero reserved
/// fields, at the start of `room`; its size, or `Length` when `room` is
/// shorter, with `room` unchanged.
pub(super) fn emit(header: Header, checksum: u16, room: &mut [u8]) -> Result<usize, Error> {
    let checksum = U16::new(checksum);
    match header {
        Header::RouterSolicitation => written(
            Solicitation {
                kind: kind::ROUTER_SOLICITATION,
                code: 0,
                checksum,
                reserved: U32::new(0),
            }
            .write_to_prefix(room),
            8,
        ),
        Header::RouterAdvertisement {
            cur_hop_limit,
            managed,
            other,
            router_lifetime,
            reachable_time,
            retrans_timer,
        } => written(
            Advertisement {
                kind: kind::ROUTER_ADVERTISEMENT,
                code: 0,
                checksum,
                hop_limit: cur_hop_limit,
                flags: (u8::from(managed) << 7) | (u8::from(other) << 6),
                lifetime: U16::new(router_lifetime),
                reachable: U32::new(reachable_time),
                retrans: U32::new(retrans_timer),
            }
            .write_to_prefix(room),
            16,
        ),
        Header::NeighborSolicitation { target } => written(
            Neighbor {
                kind: kind::NEIGHBOR_SOLICITATION,
                code: 0,
                checksum,
                flags: U32::new(0),
                target: target.to_be_bytes(),
            }
            .write_to_prefix(room),
            24,
        ),
        Header::NeighborAdvertisement {
            router,
            solicited,
            overrides,
            target,
        } => written(
            Neighbor {
                kind: kind::NEIGHBOR_ADVERTISEMENT,
                code: 0,
                checksum,
                flags: U32::new(
                    (u32::from(router) << 31)
                        | (u32::from(solicited) << 30)
                        | (u32::from(overrides) << 29),
                ),
                target: target.to_be_bytes(),
            }
            .write_to_prefix(room),
            24,
        ),
        Header::Redirect {
            target,
            destination,
        } => written(
            Redirect {
                kind: kind::REDIRECT,
                code: 0,
                checksum,
                reserved: U32::new(0),
                target: target.to_be_bytes(),
                destination: destination.to_be_bytes(),
            }
            .write_to_prefix(room),
            FIXED_MAX,
        ),
    }
}

//! [`Prefix`]: an address prefix, the unit of routes and subnets.
//!
//! Packets are forwarded by the elements of the network's
//! [`Fabric`](super::net::Fabric): a [`Router`](super::net::Router) sends
//! each packet out of the route whose prefix best matches its destination,
//! and a [`Lan`](super::net::Lan) joins the machines of one subnet.
//!
//! To build a whole network of websites, routes and all, use
//! [`web::Sites`](fictionet::stdlib::web::Sites) instead.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::str::FromStr;

use fictionet::Error;

/// An address prefix, such as `104.18.32.7/32` or `::/0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, fictionet_buf::Fork)]
pub struct Prefix {
    /// The network address.
    pub addr: IpAddr,
    /// How many leading bits must match.
    pub len: u8,
}

impl std::fmt::Display for Prefix {
    /// `10.0.0.0/8` or `::/0`, the form [`Prefix::from_str`] reads.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.addr, self.len)
    }
}

impl FromStr for Prefix {
    type Err = Error;

    /// Parses `"10.0.0.0/8"` or `"::/0"`.
    ///
    /// The length may be left out for a single address: `"1.1.1.1"` is
    /// `1.1.1.1/32`. Bits of the address past the length are cleared, so
    /// `"10.1.2.3/8"` is `10.0.0.0/8`. A length longer than the address
    /// (33 or more for IPv4, 129 or more for IPv6) is an error.
    fn from_str(s: &str) -> Result<Prefix, Error> {
        let (addr, len) = match s.split_once('/') {
            Some((a, l)) => (a, Some(l)),
            None => (s, None),
        };
        let addr: IpAddr = addr
            .parse()
            .map_err(|_| fictionet::Error::msg(format!("{s:?} is not an address prefix")))?;
        let max = if addr.is_ipv4() { 32 } else { 128 };
        let len = match len {
            None => max,
            Some(l) => match l.parse::<u8>() {
                Ok(n) if n <= max && !l.starts_with('+') => n,
                _ => {
                    return Err(fictionet::Error::msg(format!(
                        "{s:?}: the length must be 0 to {max}"
                    )));
                }
            },
        };
        Ok(Prefix { addr, len }.canonical())
    }
}

impl Prefix {
    /// The same prefix with the bits past its length cleared. A length
    /// longer than the address, in a `Prefix` built by hand, counts as the
    /// whole address.
    pub fn canonical(self) -> Prefix {
        let len = self.len.min(if self.addr.is_ipv4() { 32 } else { 128 });
        Prefix {
            addr: self.network(),
            len,
        }
    }

    /// Whether `addr` is in this prefix. An address of the other family
    /// never is.
    pub fn contains(self, addr: IpAddr) -> bool {
        self.addr.is_ipv4() == addr.is_ipv4()
            && Prefix {
                addr,
                len: self.len,
            }
            .network()
                == self.network()
    }

    /// The network address, with every host bit cleared.
    /// Lengths past the address width count as the whole address.
    pub fn network(self) -> IpAddr {
        match (self.addr, self.mask()) {
            (IpAddr::V4(a), IpAddr::V4(m)) => Ipv4Addr::from(u32::from(a) & u32::from(m)).into(),
            (IpAddr::V6(a), IpAddr::V6(m)) => Ipv6Addr::from(u128::from(a) & u128::from(m)).into(),
            _ => unreachable!("the mask has the prefix's family"),
        }
    }

    /// The netmask, in this prefix's address family. A `/0` has a zero
    /// mask. Lengths past the address width count as the whole address.
    pub fn mask(self) -> IpAddr {
        match self.addr {
            IpAddr::V4(_) => Ipv4Addr::from(
                u32::MAX
                    .checked_shl(32 - u32::from(self.len.min(32)))
                    .unwrap_or(0),
            )
            .into(),
            IpAddr::V6(_) => Ipv6Addr::from(
                u128::MAX
                    .checked_shl(128 - u32::from(self.len.min(128)))
                    .unwrap_or(0),
            )
            .into(),
        }
    }

    /// The last address in this prefix, with every host bit set.
    /// This is an address bound, regardless of whether a caller may use it.
    pub fn last(self) -> IpAddr {
        match (self.addr, self.mask()) {
            (IpAddr::V4(a), IpAddr::V4(m)) => Ipv4Addr::from(u32::from(a) | !u32::from(m)).into(),
            (IpAddr::V6(a), IpAddr::V6(m)) => Ipv6Addr::from(u128::from(a) | !u128::from(m)).into(),
            _ => unreachable!("the mask has the prefix's family"),
        }
    }

    /// The IPv4 directed broadcast address. IPv4 `/31` and `/32` prefixes
    /// and all IPv6 prefixes have none.
    pub fn broadcast(self) -> Option<Ipv4Addr> {
        match self.last() {
            IpAddr::V4(a) if self.len < 31 => Some(a),
            _ => None,
        }
    }

    /// Whether this prefix and `other` share any address. Prefixes of
    /// different families never overlap. Host bits need not be cleared.
    pub fn overlaps(self, other: Prefix) -> bool {
        self.contains(other.addr) || other.contains(self.addr)
    }

    /// The number of addresses, including the network and last addresses.
    /// IPv6 `/0` returns `None`: its size, 2^128, does not fit in `u128`.
    /// Lengths past the address width count as a single address.
    pub fn size(self) -> Option<u128> {
        let width = if self.addr.is_ipv4() { 32 } else { 128 };
        1u128.checked_shl(u32::from(width - self.len.min(width)))
    }

    /// The address at zero-based offset `n` from the network address.
    /// Returns `None` if the offset is outside this prefix. Host bits in
    /// `addr` are ignored, and arithmetic never wraps.
    /// This does not decide whether the address is usable by a caller.
    pub fn nth(self, n: u128) -> Option<IpAddr> {
        if self.size().is_some_and(|size| n >= size) {
            return None;
        }
        match self.network() {
            IpAddr::V4(a) => u32::from(a)
                .checked_add(n as u32)
                .map(|a| Ipv4Addr::from(a).into()),
            IpAddr::V6(a) => u128::from(a)
                .checked_add(n)
                .map(|a| Ipv6Addr::from(a).into()),
        }
    }
}

#[cfg(test)]
mod tests {
    #[cfg(kani)]
    use super::*;

    #[cfg(kani)]
    include!("../../../verification/world-net/kani/Prefix.rs");
}

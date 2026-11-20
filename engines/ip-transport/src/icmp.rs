//! The octets of an ICMP error IP passed up: the error TCP reads from the
//! message, and the addresses and ports of the datagram it quotes (the seam
//! spec's `icmpError` and `quotedPair`).

use fictionet_core::net::Address;
use fictionet_engine_tcp::IcmpError;
use fictionet_engine_tcp::host::{Socket, SocketPair};

use crate::octets::{be16, be32, byte_at};

/// RFC 9293 section 3.9.2.2 and RFC 1122 4.2.3.9: the type, code and
/// Next-Hop MTU of an ICMP error for TCP, read from its octets (RFC 792,
/// RFC 1191 4, RFC 4443 3; the seam spec's `icmpError` over IP's
/// `icmp4Message` and `icmp6Message`). A message that is not an error
/// gives none.
pub fn tcp_error(ipv6: bool, message: &[u8]) -> Option<IcmpError> {
    let kind = byte_at(message, 0);
    let code = byte_at(message, 1);
    if ipv6 {
        match kind {
            1 | 3 | 4 => Some(IcmpError {
                ipv6,
                kind,
                code,
                mtu: None,
            }),
            2 => Some(IcmpError {
                ipv6,
                kind,
                code: 0,
                mtu: Some(be32(message, 4)),
            }),
            _ => {
                if kind < 128 {
                    Some(IcmpError {
                        ipv6,
                        kind,
                        code,
                        mtu: None,
                    })
                } else {
                    None
                }
            }
        }
    } else {
        match kind {
            3 => {
                let mtu = if code == 4 {
                    Some(u32::from(be16(message, 6)))
                } else {
                    None
                };
                Some(IcmpError {
                    ipv6,
                    kind,
                    code,
                    mtu,
                })
            }
            4 | 5 | 11 | 12 => Some(IcmpError {
                ipv6,
                kind,
                code,
                mtu: None,
            }),
            _ => None,
        }
    }
}

/// The address of the family in `header` from `at` (4 or 16 octets), when
/// the header holds all of it (`IpProtoSpec.slice`).
fn address_at(ipv6: bool, header: &[u8], at: usize) -> Option<Address> {
    if ipv6 {
        if header.len() < at + 16 {
            return None;
        }
        let high = u128::from(be32(header, at)) << 96 | u128::from(be32(header, at + 4)) << 64;
        let low = u128::from(be32(header, at + 8)) << 32 | u128::from(be32(header, at + 12));
        Some(Address::V6(high | low))
    } else {
        if header.len() < at + 4 {
            return None;
        }
        Some(Address::V4(be32(header, at)))
    }
}

/// The local and remote addresses of a datagram this host sent, read from
/// its IP header `header` as an ICMP error quotes it: its source and its
/// destination (RFC 791 3.1, RFC 8200 3). None when the header is cut
/// before either ends.
pub fn quoted_addresses(ipv6: bool, header: &[u8]) -> Option<(Address, Address)> {
    let (from, to) = if ipv6 { (8, 24) } else { (12, 16) };
    let Some(local) = address_at(ipv6, header, from) else {
        return None;
    };
    let Some(remote) = address_at(ipv6, header, to) else {
        return None;
    };
    Some((local, remote))
}

/// RFC 9293 section 3.9.2.2 (the seam spec's `quotedPair`): the connection
/// an ICMP error is about. The quoted datagram is one this host sent, so
/// its source is the local socket and its destination the remote one, and
/// the first four quoted transport octets are the two ports (RFC 792: "64
/// bits of Original Data Datagram").
pub fn quoted_pair(ipv6: bool, header: &[u8], quoted: &[u8]) -> Option<SocketPair> {
    let Some((local, remote)) = quoted_addresses(ipv6, header) else {
        return None;
    };
    if quoted.len() < 4 {
        return None;
    }
    Some(SocketPair {
        local: Socket {
            address: local,
            port: be16(quoted, 0),
        },
        remote: Socket {
            address: remote,
            port: be16(quoted, 2),
        },
    })
}

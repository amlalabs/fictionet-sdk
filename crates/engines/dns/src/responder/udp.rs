//! Where a reply to a UDP query goes, and where it is sent from (RFC 2181
//! sections 4.1 and 4.2).
//!
//! The reply goes to the endpoint the query came from: "Replies to all
//! queries must be directed to the port from which they were sent". It is
//! sent from the address and port the query was sent to, which is one of
//! the server's own addresses: the server answers only queries sent to its
//! own addresses, as BIND does by listening on each of them (`listen-on`).
//! A query sent to any other address (the limited or a directed broadcast,
//! a multicast group, an address the server does not hold) or from a
//! broadcast or multicast address gets no reply, so that one spoofed query
//! cannot draw a reply from every host of a link or send one to a group.

use crate::{Address, Endpoint};

/// The endpoints of a reply datagram.
#[derive(Clone, Copy)]
pub struct UdpReply {
    /// The reply's source: the address and port the query was sent to.
    pub local: Endpoint,
    /// The reply's destination: the query's source.
    pub remote: Endpoint,
}

/// The reply to a query that came from `remote` to `local`, when the server
/// holds `addresses`. `None` when `local`'s address is not the server's, or
/// `remote`'s is a group address.
pub fn udp_reply(local: Endpoint, remote: Endpoint, addresses: &[Address]) -> Option<UdpReply> {
    if group(&remote) {
        return None;
    }
    if own(&local, addresses) {
        return Some(UdpReply { local, remote });
    }
    None
}

/// Whether `endpoint`'s address is a group address: IPv4 multicast
/// (224.0.0.0/4, RFC 5771) or the limited broadcast 255.255.255.255 (RFC
/// 919), or IPv6 multicast (ff00::/8, RFC 4291 section 2.7).
fn group(endpoint: &Endpoint) -> bool {
    let a = endpoint.addr;
    if endpoint.wide {
        return a[0] == 0xff;
    }
    let broadcast = (a[0] & a[1] & a[2] & a[3]) == 0xff;
    ((a[0] & 0xf0) == 0xe0) | broadcast
}

/// Whether `local`'s address is one of `addresses`.
fn own(local: &Endpoint, addresses: &[Address]) -> bool {
    let mut at = 0;
    while at < addresses.len() {
        if addresses[at].is_of(local) {
            return true;
        }
        at += 1;
    }
    false
}

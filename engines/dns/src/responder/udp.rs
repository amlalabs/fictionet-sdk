//! Where a reply to a UDP query goes, and where it is sent from (RFC 2181
//! sections 4.1 and 4.2).
//!
//! The reply goes to the endpoint the query came from: "Replies to all
//! queries must be directed to the port from which they were sent". It is
//! sent from the port the query was sent to, and from the address the query
//! was sent to when that is one of the server's own addresses. A query sent
//! to any other address (broadcast, multicast, an address the server does
//! not hold) is answered from the server's first own address of the same
//! family: "the response may be sent from any legal IP address allocated
//! to the server".

use crate::{Address, Endpoint};

/// The endpoints of a reply datagram.
#[derive(Clone, Copy)]
pub struct UdpReply {
    /// The reply's source: one of the server's addresses, and the port the
    /// query was sent to.
    pub local: Endpoint,
    /// The reply's destination: the query's source.
    pub remote: Endpoint,
}

/// The reply to a query that came from `remote` to `local`, when the server
/// holds `addresses`. `None` when `local`'s address is not the server's and
/// the server has no address of its family to answer from.
pub fn udp_reply(local: Endpoint, remote: Endpoint, addresses: &[Address]) -> Option<UdpReply> {
    if own(&local, addresses) {
        return Some(UdpReply { local, remote });
    }
    match same_family(&local, addresses) {
        Some(own) => Some(UdpReply {
            local: Endpoint {
                addr: own.addr,
                wide: own.wide,
                port: local.port,
            },
            remote,
        }),
        None => None,
    }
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

/// The first of `addresses` of `local`'s family.
fn same_family(local: &Endpoint, addresses: &[Address]) -> Option<Address> {
    let wide = local.wide;
    let mut at = 0;
    while at < addresses.len() {
        let own = addresses[at];
        if own.wide == wide {
            return Some(own);
        }
        at += 1;
    }
    None
}

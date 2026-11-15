//! The parts of a network of hosts that are plain data: address plans,
//! names, and the session a world's DNS answers for.

mod addresses;
pub mod dns;
mod names;

pub use addresses::Placed;
pub use names::normalize;

use std::net::{Ipv4Addr, Ipv6Addr};
use std::sync::Arc;

/// A sandbox attached to a network.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Sandbox {
    /// The attachment, numbered from 1 in the order sandboxes attached. A
    /// name and an address can be used again after a sandbox detaches; the
    /// id never is.
    pub id: u64,
    /// Its attachment's name.
    pub name: Arc<str>,
    /// Its IPv4 address, once bound.
    pub addr: Option<Ipv4Addr>,
    /// Its IPv6 address, once bound.
    pub addr_v6: Option<Ipv6Addr>,
}

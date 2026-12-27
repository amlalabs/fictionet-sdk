//! What a TCP socket's active OPEN reads of the interface: its addresses,
//! the device's IP MTU, and the keystream of the ephemeral ports.

use fictionet_core::Stream;

use super::Addressing;
use crate::{GivenAddrs, GivenRoutes};

/// What the sockets read of the interface.
#[derive(Clone)]
pub struct Context {
    /// The addresses and routes the interface holds or takes at its next
    /// poll.
    pub(crate) addressing: Addressing,
    /// The device's IP MTU, as the interface uses it.
    pub(crate) device_ip_mtu: u32,
    /// The `ChaCha20` keystream of ephemeral ports (RFC 6056).
    pub(crate) ports: Stream,
    /// The addresses the interface was given, as given.
    pub(crate) given_addrs: GivenAddrs,
    /// The routes the interface was given, as given.
    pub(crate) given_routes: GivenRoutes,
}

impl core::fmt::Debug for Context {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Context")
            .field("addressing", &self.addressing)
            .field("device_ip_mtu", &self.device_ip_mtu)
            .finish_non_exhaustive()
    }
}

/// The IPv4 network mask of a prefix of `prefix` bits.
const fn mask4(prefix: u8) -> u32 {
    if prefix >= 32 {
        u32::MAX
    } else if prefix == 0 {
        0
    } else {
        u32::MAX << (32 - prefix as u32)
    }
}

impl Context {
    /// Whether `remote` is the directed broadcast of one of the interface's
    /// IPv4 networks.
    #[must_use]
    pub const fn directed_broadcast(&self, remote: u32) -> bool {
        let a = &self.addressing;
        let n = if a.n4 < a.v4.len() { a.n4 } else { a.v4.len() };
        let mut i = 0;
        while i < n {
            let c = a.v4[i];
            if (c.prefix < 31) && (remote == (c.address | !mask4(c.prefix))) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// An ephemeral port for an active OPEN that names none (RFC 6056
    /// section 3.3.1).
    pub fn draw_port(&mut self) -> u16 {
        crate::ephemeral_port(&mut self.ports)
    }

    /// The device's IP MTU, as the interface uses it.
    #[must_use]
    pub const fn device_ip_mtu(&self) -> u32 {
        self.device_ip_mtu
    }
}

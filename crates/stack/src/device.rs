//! The device under an interface.
//!
//! A [`Device`] lends the interface its own frame storage: [`Device::receive`]
//! borrows the next received frame in place until [`Device::release`], and
//! [`Device::transmit`] lends `len` octets to fill, which [`Device::send`]
//! then sends. Neither copies a frame or takes a closure.

use crate::time::Instant;

/// What the medium carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Medium {
    /// Ethernet frames.
    #[default]
    Ethernet,
    /// IP packets with no link header (a TUN device).
    Ip,
}

/// What a device can do.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DeviceCapabilities {
    /// What the medium carries.
    pub medium: Medium,
    /// The largest packet, link header included, the device sends or
    /// receives.
    pub max_transmission_unit: usize,
    /// Whether the device carries this host's own transmissions back to it.
    pub loopback: bool,
}

impl DeviceCapabilities {
    /// The largest IP packet the device carries.
    #[must_use]
    pub const fn ip_mtu(&self) -> usize {
        match self.medium {
            Medium::Ethernet => self.max_transmission_unit.saturating_sub(14),
            Medium::Ip => self.max_transmission_unit,
        }
    }
}

/// A device: lends the bytes of each frame received and of each frame to
/// send, from its own storage.
///
/// Receiving: [`receive`](Device::receive) gives the oldest received frame,
/// borrowed in place; the interface reads it, then calls
/// [`release`](Device::release) once, which frees it. `None` means nothing
/// was received, and no `release` follows.
///
/// Sending: [`transmit`](Device::transmit) gives exactly `len` octets of
/// storage to fill, or `None` when the device cannot take a frame now
/// (backpressure). A device returns `Some` only once it can certainly send
/// the frame. The interface fills every octet, then calls
/// [`send`](Device::send) once, which sends it. A `transmit` not followed by
/// `send` sends nothing: the interface sends nothing when the storage lent
/// is shorter than `len`. The octets lent may hold any earlier contents.
pub trait Device {
    /// What the device can do. The interface reads this once, when it is
    /// made, and the device keeps to that answer from then on: it takes every
    /// frame up to that size and changes neither its medium nor its MTU under
    /// the interface. A device with another MTU gets a new interface, made
    /// over the same sockets.
    fn capabilities(&self) -> DeviceCapabilities;

    /// The oldest received frame, borrowed until [`release`](Device::release),
    /// or `None`.
    fn receive(&mut self, timestamp: Instant) -> Option<&[u8]>;

    /// Frees the frame the last [`receive`](Device::receive) gave.
    fn release(&mut self);

    /// `len` octets to fill with a frame to send, or `None` when the device
    /// cannot take one now.
    fn transmit(&mut self, timestamp: Instant, len: usize) -> Option<&mut [u8]>;

    /// Sends the frame the last [`transmit`](Device::transmit) gave.
    fn send(&mut self);
}

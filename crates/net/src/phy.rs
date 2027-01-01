//! Devices: what carries a network's packets to the outside.
//!
//! Write a [`Device`] for your network card, or use [`Loopback`] or
//! [`FixedLoopback`] to try a program without one.
//! [The guide](crate::guide::devices) says which kind of device to choose.

use fictionet_core::Time;

pub use fictionet_stack::device::{Device, DeviceCapabilities, Medium};

#[cfg(feature = "alloc")]
mod loopback;
#[cfg(feature = "alloc")]
pub use loopback::Loopback;

/// A device that hands back every packet it is given, without a heap: a
/// `FixedLoopback<4, 1500>` has room for 4 packets of up to 1500 bytes.
///
/// While it is full it takes no more, and the network keeps what it has to send
/// for a later poll. See [`Loopback`] for the same device on the heap.
///
/// ```
/// use fictionet_net::phy::{FixedLoopback, Medium};
///
/// let device = FixedLoopback::<4, 1500>::new(Medium::Ip);
/// assert_eq!(device.queued(), 0);
/// ```
#[derive(Clone, Debug)]
pub struct FixedLoopback<const PACKETS: usize, const MTU: usize> {
    medium: Medium,
    slots: [[u8; MTU]; PACKETS],
    lens: [usize; PACKETS],
    head: usize,
    len: usize,
}

impl<const PACKETS: usize, const MTU: usize> FixedLoopback<PACKETS, MTU> {
    /// An empty device for packets of the kind `medium`.
    ///
    /// # Panics
    ///
    /// Panics if `PACKETS == 0` or `MTU == 0`.
    #[must_use]
    pub const fn new(medium: Medium) -> Self {
        assert!(PACKETS > 0);
        assert!(MTU > 0);
        Self {
            medium,
            slots: [[0; MTU]; PACKETS],
            lens: [0; PACKETS],
            head: 0,
            len: 0,
        }
    }

    /// How many packets wait to be received by the next poll.
    #[must_use]
    pub const fn queued(&self) -> usize {
        self.len
    }
}

#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`head` is below `PACKETS`, `len` is at most `PACKETS`, and no entry of `lens` is above `MTU`"
)]
impl<const PACKETS: usize, const MTU: usize> Device for FixedLoopback<PACKETS, MTU> {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: MTU,
            loopback: true,
        }
    }

    fn receive(&mut self, _timestamp: Time) -> Option<&[u8]> {
        if self.len == 0 {
            return None;
        }
        Some(&self.slots[self.head][..self.lens[self.head]])
    }

    fn release(&mut self) {
        if self.len > 0 {
            self.head = (self.head + 1) % PACKETS;
            self.len -= 1;
        }
    }

    /// Room for a packet of `len` bytes, or `None` when the device is full.
    ///
    /// # Panics
    ///
    /// Panics if `len > MTU`.
    fn transmit(&mut self, _timestamp: Time, len: usize) -> Option<&mut [u8]> {
        if self.len >= PACKETS {
            return None;
        }
        assert!(len <= MTU, "frame length exceeds FixedLoopback MTU");
        let tail = (self.head + self.len) % PACKETS;
        self.lens[tail] = len;
        Some(&mut self.slots[tail][..len])
    }

    fn send(&mut self) {
        if self.len < PACKETS {
            self.len += 1;
        }
    }
}

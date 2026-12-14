//! The device under an interface.
//!
//! A [`Device`] lends the interface its own frame storage: [`Device::receive`]
//! borrows the next received frame in place until [`Device::release`], and
//! [`Device::transmit`] lends `len` octets to fill, which [`Device::send`]
//! then sends. Neither copies a frame or takes a closure.

#[cfg(feature = "alloc")]
use alloc::collections::VecDeque;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::time::Instant;

pub use fictionet_stack::device::{Device, DeviceCapabilities, Medium};

/// A device that hands back every packet sent through it, as smoltcp's
/// `Loopback`.
///
/// Packet storage given back is kept and used again, and each frame's
/// length is kept apart from its storage, so a warm loopback neither
/// allocates nor clears storage.
#[cfg(feature = "alloc")]
#[derive(Debug)]
pub struct Loopback {
    mtu: usize,
    /// Frames sent and not yet released: storage and length.
    queue: VecDeque<(Vec<u8>, usize)>,
    spare: Vec<Vec<u8>>,
    /// The storage [`Device::transmit`] lends, and the length it gave.
    out: Vec<u8>,
    out_len: usize,
    medium: Medium,
}

#[cfg(feature = "alloc")]
impl Loopback {
    /// A loopback device for `medium`.
    #[must_use]
    pub fn new(medium: Medium) -> Self {
        Self {
            mtu: 65535,
            queue: VecDeque::with_capacity(1024),
            spare: Vec::with_capacity(1024),
            out: Vec::new(),
            out_len: 0,
            medium,
        }
    }

    /// The same device with an MTU of `mtu` octets.
    #[must_use]
    pub const fn with_mtu(mut self, mtu: usize) -> Self {
        self.mtu = mtu;
        self
    }
}

#[cfg(feature = "alloc")]
impl Device for Loopback {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu,
            loopback: true,
        }
    }

    fn receive(&mut self, _timestamp: Instant) -> Option<&[u8]> {
        let (bytes, len) = self.queue.front()?;
        bytes.get(..*len)
    }

    fn release(&mut self) {
        if let Some((bytes, _)) = self.queue.pop_front() {
            self.spare.push(bytes);
        }
    }

    fn transmit(&mut self, _timestamp: Instant, len: usize) -> Option<&mut [u8]> {
        if self.out.len() < len {
            self.out.resize(len, 0);
        }
        self.out_len = len;
        self.out.get_mut(..len)
    }

    fn send(&mut self) {
        let next = self.spare.pop().unwrap_or_default();
        let bytes = core::mem::replace(&mut self.out, next);
        self.queue.push_back((bytes, self.out_len));
    }
}

/// A fixed-capacity, `no_std`, heap-free loopback device holding up to
/// `PACKETS` frames of at most `MTU` octets each. A received frame is read
/// in its slot; a sent frame is written in its slot.
#[derive(Debug)]
pub struct FixedLoopback<const PACKETS: usize, const MTU: usize> {
    medium: Medium,
    slots: [[u8; MTU]; PACKETS],
    lens: [usize; PACKETS],
    head: usize,
    len: usize,
}

impl<const PACKETS: usize, const MTU: usize> FixedLoopback<PACKETS, MTU> {
    /// Creates an empty fixed-ring loopback device for `medium`.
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

    /// Number of queued frames waiting to be received.
    #[must_use]
    pub const fn queued(&self) -> usize {
        self.len
    }
}

impl<const PACKETS: usize, const MTU: usize> Device for FixedLoopback<PACKETS, MTU> {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: MTU,
            loopback: true,
        }
    }

    fn receive(&mut self, _timestamp: Instant) -> Option<&[u8]> {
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

    /// The next free slot's first `len` octets, or `None` when every slot
    /// holds a frame.
    ///
    /// # Panics
    ///
    /// Panics if `len > MTU`.
    fn transmit(&mut self, _timestamp: Instant, len: usize) -> Option<&mut [u8]> {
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

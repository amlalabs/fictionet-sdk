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
#[non_exhaustive]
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

/// Facts about a packet a device may carry. None are read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[non_exhaustive]
pub struct PacketMeta {}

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
/// `send` sends nothing. The octets lent may hold any earlier contents.
pub trait Device {
    /// What the device can do.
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

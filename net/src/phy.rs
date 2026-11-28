//! The device under an interface, with smoltcp's `phy` traits.
//!
//! A [`Device`] gives tokens, a [`RxToken`] reads one received packet and a
//! [`TxToken`] writes one packet to send. Any smoltcp device ports by
//! changing its imports.

#[cfg(feature = "alloc")]
use alloc::collections::VecDeque;
#[cfg(feature = "alloc")]
use alloc::rc::Rc;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
#[cfg(feature = "alloc")]
use core::cell::RefCell;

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

/// Which way a checksum is checked or written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Checksum {
    /// Written on transmit and checked on receive.
    #[default]
    Both,
    /// Written on transmit only.
    Tx,
    /// Checked on receive only.
    Rx,
    /// Neither.
    None,
}

/// What the device does with checksums itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[non_exhaustive]
pub struct ChecksumCapabilities {
    /// The IPv4 header checksum.
    pub ipv4: Checksum,
    /// The UDP checksum.
    pub udp: Checksum,
    /// The TCP checksum.
    pub tcp: Checksum,
    /// The `ICMPv4` checksum.
    pub icmpv4: Checksum,
}

impl ChecksumCapabilities {
    /// Checksums neither written nor checked.
    #[must_use]
    pub const fn ignored() -> Self {
        Self {
            ipv4: Checksum::None,
            udp: Checksum::None,
            tcp: Checksum::None,
            icmpv4: Checksum::None,
        }
    }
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
    /// The most packets the device sends or receives in one burst.
    pub max_burst_size: Option<usize>,
    /// Checksums. The stack underneath always writes and checks every
    /// checksum: the IP engine and the TCP and UDP layers are written that
    /// way, so this field is read by nothing.
    pub checksum: ChecksumCapabilities,
    /// Whether the device is a loopback: what it sends comes back to this
    /// host. Only there does a datagram from one of the interface's own
    /// addresses arrive; on any other device it is dropped, as Linux drops
    /// a martian source. smoltcp has no such field.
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

/// A device: gives a token for each packet received and for each packet
/// that may be sent.
pub trait Device {
    /// Reads one received packet.
    type RxToken<'a>: RxToken
    where
        Self: 'a;
    /// Writes one packet to send.
    type TxToken<'a>: TxToken
    where
        Self: 'a;

    /// A received packet, with a token to answer it, or `None`.
    fn receive(&mut self, timestamp: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)>;

    /// A token to send a packet, or `None` when the device cannot now.
    fn transmit(&mut self, timestamp: Instant) -> Option<Self::TxToken<'_>>;

    /// What the device can do.
    fn capabilities(&self) -> DeviceCapabilities;
}

/// Reads one received packet.
pub trait RxToken {
    /// Calls `f` with the packet.
    fn consume<R, F>(self, f: F) -> R
    where
        F: FnOnce(&[u8]) -> R;

    /// Facts about the packet.
    fn meta(&self) -> PacketMeta {
        PacketMeta::default()
    }
}

/// Writes one packet to send.
pub trait TxToken {
    /// Calls `f` with `len` octets to fill, then sends them.
    fn consume<R, F>(self, len: usize, f: F) -> R
    where
        F: FnOnce(&mut [u8]) -> R;

    /// Sets facts about the packet.
    fn set_meta(&mut self, meta: PacketMeta) {
        let _ = meta;
    }
}

/// A device that hands back every packet sent through it, as smoltcp's
/// `Loopback`. Packet storage given back is kept and used again, so a warm
/// loopback allocates nothing.
#[cfg(feature = "alloc")]
#[derive(Debug)]
pub struct Loopback {
    mtu: usize,
    queue: VecDeque<Vec<u8>>,
    spare: Rc<RefCell<Vec<Vec<u8>>>>,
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
            spare: Rc::new(RefCell::new(Vec::with_capacity(1024))),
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
    type RxToken<'a> = LoopbackRx<'a>;
    type TxToken<'a> = LoopbackTx<'a>;

    fn receive(&mut self, _timestamp: Instant) -> Option<(LoopbackRx<'_>, LoopbackTx<'_>)> {
        let packet = self.queue.pop_front()?;
        Some((
            LoopbackRx {
                packet,
                spare: Rc::clone(&self.spare),
                marker: core::marker::PhantomData,
            },
            LoopbackTx {
                queue: &mut self.queue,
                spare: Rc::clone(&self.spare),
            },
        ))
    }

    fn transmit(&mut self, _timestamp: Instant) -> Option<LoopbackTx<'_>> {
        Some(LoopbackTx {
            queue: &mut self.queue,
            spare: Rc::clone(&self.spare),
        })
    }

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu,
            max_burst_size: None,
            checksum: ChecksumCapabilities::default(),
            loopback: true,
        }
    }
}

/// A packet the loopback hands back.
#[cfg(feature = "alloc")]
#[derive(Debug)]
pub struct LoopbackRx<'a> {
    packet: Vec<u8>,
    spare: Rc<RefCell<Vec<Vec<u8>>>>,
    marker: core::marker::PhantomData<&'a ()>,
}

#[cfg(feature = "alloc")]
impl RxToken for LoopbackRx<'_> {
    fn consume<R, F>(self, f: F) -> R
    where
        F: FnOnce(&[u8]) -> R,
    {
        let result = f(&self.packet);
        self.spare.borrow_mut().push(self.packet);
        result
    }
}

/// A packet sent into the loopback.
#[cfg(feature = "alloc")]
#[derive(Debug)]
pub struct LoopbackTx<'a> {
    queue: &'a mut VecDeque<Vec<u8>>,
    spare: Rc<RefCell<Vec<Vec<u8>>>>,
}

#[cfg(feature = "alloc")]
impl TxToken for LoopbackTx<'_> {
    fn consume<R, F>(self, len: usize, f: F) -> R
    where
        F: FnOnce(&mut [u8]) -> R,
    {
        let mut packet = self.spare.borrow_mut().pop().unwrap_or_default();
        packet.clear();
        packet.resize(len, 0);
        let result = f(&mut packet);
        self.queue.push_back(packet);
        result
    }
}

/// A fixed-capacity, `no_std`, heap-free loopback device holding up to
/// `PACKETS` frames of at most `MTU` octets each.
#[derive(Debug)]
pub struct FixedLoopback<const PACKETS: usize, const MTU: usize> {
    medium: Medium,
    slots: [[u8; MTU]; PACKETS],
    lens: [usize; PACKETS],
    head: usize,
    len: usize,
    staging: [u8; MTU],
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
            staging: [0; MTU],
        }
    }

    /// Number of queued frames waiting to be received.
    #[must_use]
    pub const fn queued(&self) -> usize {
        self.len
    }
}

/// A received packet borrowed from a [`FixedLoopback`].
#[derive(Debug)]
pub struct FixedLoopbackRx<'a> {
    bytes: &'a [u8],
}

impl RxToken for FixedLoopbackRx<'_> {
    fn consume<R, F>(self, f: F) -> R
    where
        F: FnOnce(&[u8]) -> R,
    {
        f(self.bytes)
    }
}

/// A transmit token targeting a [`FixedLoopback`].
#[derive(Debug)]
pub struct FixedLoopbackTx<'a, const PACKETS: usize, const MTU: usize> {
    slots: &'a mut [[u8; MTU]; PACKETS],
    lens: &'a mut [usize; PACKETS],
    head: usize,
    len: &'a mut usize,
}

impl<const PACKETS: usize, const MTU: usize> TxToken for FixedLoopbackTx<'_, PACKETS, MTU> {
    fn consume<R, F>(self, len: usize, f: F) -> R
    where
        F: FnOnce(&mut [u8]) -> R,
    {
        assert!(len <= MTU, "frame length exceeds FixedLoopback MTU");
        let tail = (self.head + *self.len) % PACKETS;
        let result = f(&mut self.slots[tail][..len]);
        self.lens[tail] = len;
        *self.len += 1;
        result
    }
}

impl<const PACKETS: usize, const MTU: usize> Device for FixedLoopback<PACKETS, MTU> {
    type RxToken<'a> = FixedLoopbackRx<'a>;
    type TxToken<'a> = FixedLoopbackTx<'a, PACKETS, MTU>;

    fn receive(&mut self, _timestamp: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        if self.len == 0 {
            return None;
        }
        let idx = self.head;
        let pkt_len = self.lens[idx];
        self.staging[..pkt_len].copy_from_slice(&self.slots[idx][..pkt_len]);
        self.head = (self.head + 1) % PACKETS;
        self.len -= 1;
        Some((
            FixedLoopbackRx {
                bytes: &self.staging[..pkt_len],
            },
            FixedLoopbackTx {
                slots: &mut self.slots,
                lens: &mut self.lens,
                head: self.head,
                len: &mut self.len,
            },
        ))
    }

    fn transmit(&mut self, _timestamp: Instant) -> Option<Self::TxToken<'_>> {
        if self.len >= PACKETS {
            return None;
        }
        Some(FixedLoopbackTx {
            slots: &mut self.slots,
            lens: &mut self.lens,
            head: self.head,
            len: &mut self.len,
        })
    }

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: MTU,
            max_burst_size: Some(PACKETS),
            checksum: ChecksumCapabilities::default(),
            loopback: true,
        }
    }
}

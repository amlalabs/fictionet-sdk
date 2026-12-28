//! The loopback device on memory it owns. No translation has it: see
//! `left_out` in `tools/xtask/src/main.rs`.

use alloc::collections::VecDeque;
use alloc::vec::Vec;

use super::{Device, DeviceCapabilities, Medium};
use crate::time::Instant;

/// A device that hands back every packet sent through it, as smoltcp's
/// `Loopback`.
///
/// Packet storage given back is kept and used again, and each frame's
/// length is kept apart from its storage, so a warm loopback neither
/// allocates nor clears storage.
#[derive(Clone, Debug)]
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

    /// Number of queued frames waiting to be received.
    #[must_use]
    pub fn queued(&self) -> usize {
        self.queue.len()
    }
}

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

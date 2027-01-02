// The device of `host_ours.rs` for Fictionet's `phy`: frame bytes lent in
// place. Included in `ours`.

use std::collections::VecDeque;

use net::phy::{Device, DeviceCapabilities, Medium};

/// The device: frames in from the link, frames out to it, and the frame
/// lent to the interface (received, or to send).
struct Queue {
    rx: VecDeque<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    mtu: usize,
    /// The most frames it takes in a poll.
    room: usize,
    frame: Vec<u8>,
}

impl Queue {
    const fn new(mtu: usize) -> Self {
        Self {
            rx: VecDeque::new(),
            tx: Vec::new(),
            mtu,
            room: usize::MAX,
            frame: Vec::new(),
        }
    }
}

impl Device for Queue {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: self.mtu + 14,
            ..DeviceCapabilities::default()
        }
    }

    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        if self.tx.len() >= self.room {
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }

    fn send(&mut self) {
        let frame = std::mem::take(&mut self.frame);
        self.tx.push(frame);
    }
}

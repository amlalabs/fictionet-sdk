//! The echo program on each stack, and what a program without an operating
//! system needs around it. Both programs, `echo` and `stack`, call `app`.
#![no_std]

#[cfg(feature = "fictionet")]
mod fictionet;
pub mod host;
#[cfg(feature = "lwip")]
mod lwip;
#[cfg(feature = "smoltcp")]
mod smoltcp;

#[cfg(feature = "fictionet")]
pub use fictionet::{Echo, Memory};
#[cfg(feature = "lwip")]
pub use lwip::{Echo, Memory};
#[cfg(feature = "smoltcp")]
pub use smoltcp::{Echo, Memory};

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;

/// The address of the measured end's network card.
pub const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

/// Where frames come from.
pub trait Receive {
    /// The frame that waits.
    fn first(&self) -> Option<&[u8]>;
    /// Gives it up.
    fn release(&mut self);
}

/// Where frames go.
pub trait Transmit {
    /// Room for a frame of `len` octets.
    fn room(&mut self, len: usize) -> Option<&mut [u8]>;
    /// Sends what was written there.
    fn send(&mut self);
}

/// A network card.
pub struct Card<'a, R, T> {
    pub rx: &'a mut R,
    pub tx: &'a mut T,
}

/// As Fictionet takes a card: the measured end's, and the other end's in
/// `stack`.
impl<R: Receive, T: Transmit> Device for Card<'_, R, T> {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.rx.first()
    }
    fn release(&mut self) {
        self.rx.release();
    }
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.tx.room(len)
    }
    fn send(&mut self) {
        self.tx.send();
    }
}

/// The stack that two parts of the program took, at most: `new`, and `poll`
/// alone.
#[derive(Default)]
pub struct Peaks {
    pub new: usize,
    pub poll: usize,
}

/// How a program runs the stack's calls: `echo` as they are, `stack` measured.
pub trait Run {
    fn run<T>(&self, peak: &mut usize, f: impl FnOnce() -> T) -> T;
}

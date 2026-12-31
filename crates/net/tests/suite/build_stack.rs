//! How much call stack it takes to make a network.

use core::cell::Cell;
use core::hint::black_box;
use core::ptr::from_ref;

use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net};

use super::memory::octets_for;

/// About where the stack ends now.
#[inline(never)]
fn here() -> usize {
    let place = 0_u8;
    from_ref(black_box(&place)).addr()
}

/// A device that notes how deep in the stack it is asked what it can do.
struct Noting {
    device: Loopback,
    deepest: Cell<usize>,
}

impl Device for Noting {
    fn capabilities(&self) -> DeviceCapabilities {
        self.deepest.set(self.deepest.get().min(here()));
        self.device.capabilities()
    }
    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.device.receive(now)
    }
    fn release(&mut self) {
        self.device.release();
    }
    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        self.device.transmit(now, len)
    }
    fn send(&mut self) {
        self.device.send();
    }
}

/// The larger tables of a network are in the memory lent to it. They are not
/// moved about on the stack with it.
#[test]
fn a_network_in_lent_memory_takes_little_stack() {
    let limits = Limits::new();
    let mut memory = octets_for(&limits);
    let mut device = Noting {
        device: Loopback::new(Medium::Ip),
        deepest: Cell::new(usize::MAX),
    };
    let start = here();
    let net = Net::builder_in(HardwareAddress::Ip, super::secrets_of(1, 1), limits)
        .build_in(&mut memory, &mut device, Instant::ZERO)
        .unwrap();
    let taken = start - device.deepest.get();
    drop(net);
    assert!(taken < 64 * 1024, "{taken} octets of stack");
}

/// Its routes and addresses are kept as they were given and as IP looks them
/// up, and not a third time. TCP's table that finds a segment's connection
/// takes two octets for a place.
#[test]
#[cfg(target_pointer_width = "64")]
fn a_network_value_is_small() {
    let limits = Limits::new();
    let mut memory = octets_for(&limits);
    let mut device = Loopback::new(Medium::Ip);
    let net = Net::builder_in(HardwareAddress::Ip, super::secrets_of(1, 1), limits)
        .build_in(&mut memory, &mut device, Instant::ZERO)
        .unwrap();
    let octets = size_of_val(&net);
    assert!(octets <= 8_500, "{octets} octets");
}

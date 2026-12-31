//! The clock of initial sequence numbers never goes back, for a program whose times begin before zero as well
//! (RFC 9293 section 3.4.1: a number "that monotonically increases until it wraps").

use std::net::Ipv4Addr;

use fictionet_core::Cidr;
use fictionet_net::Net;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(1024).send_bytes(1024);

/// Keeps the last packet that was sent.
struct Sent(Vec<u8>);

impl Device for Sent {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.0 = vec![0; len];
        Some(&mut self.0)
    }

    fn send(&mut self) {}

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// The sequence number of the SYN that a new host sends at `micros`.
fn number_at(micros: i64) -> u32 {
    let mut device = Sent(Vec::new());
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .build(&mut device, Instant::from_micros(-10_000_000))
        .expect("a network");
    let own = Cidr::new(Ipv4Addr::new(10, 0, 0, 1).into(), 24).expect("a prefix");
    net.set_ip_addrs(&[own]).expect("an address");
    let _dial = net
        .connect(
            (Ipv4Addr::new(10, 0, 0, 2), 80),
            LocalPort::Number(4000),
            TCP,
            TcpOptions::new(),
        )
        .expect("a connection");
    net.poll(Instant::from_micros(micros), &mut device);
    let syn = &device.0;
    assert_eq!(syn[33], 0x02, "a SYN went");
    u32::from_be_bytes([syn[24], syn[25], syn[26], syn[27]])
}

#[test]
fn initial_sequence_numbers_never_go_back() {
    let times = [
        -5_000_000, -1_000, -999, -617, -616, -612, -4, -1, 0, 3, 4, 1_000, 5_000,
    ];
    let first = number_at(times[0]);
    let ahead: Vec<u32> = times
        .iter()
        .map(|&micros| number_at(micros).wrapping_sub(first))
        .collect();
    // The clock stands before zero, and then counts every 4 microseconds.
    assert_eq!(ahead, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 250, 1_250]);
}

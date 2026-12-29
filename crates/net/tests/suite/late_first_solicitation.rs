//! "To obtain Router Advertisements quickly, a host SHOULD transmit up to
//! `MAX_RTR_SOLICITATIONS` Router Solicitation messages", the first after "a random
//! amount of time between 0 and `MAX_RTR_SOLICITATION_DELAY`" (RFC 4861 section
//! 6.3.7). A host that is polled late solicits at that poll.

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net, OwnedNet};

/// `MAX_RTR_SOLICITATION_DELAY`, in milliseconds.
const MOST_DELAY: i64 = 1000;

/// An Ethernet link that takes every frame and brings none.
struct Port {
    frame: Vec<u8>,
    solicitations: usize,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let ipv6 = self.frame[12..14] == [0x86, 0xdd];
        self.solicitations += usize::from(ipv6 && self.frame[20] == 58 && self.frame[54] == 133);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

/// A host whose IPv6 address was set at time 0.
fn host(seed: u64) -> (OwnedNet, Port) {
    let mut port = Port {
        frame: Vec::new(),
        solicitations: 0,
    };
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(
        hardware,
        super::secrets_of(seed, 1),
        Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(512)
            .tcp_send_bytes(512),
    )
    .build(&mut port, Instant::ZERO)
    .unwrap();
    let ours = Address::from(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 1));
    net.set_ip_addrs(&[Cidr::new(ours, 64).unwrap()]).unwrap();
    (net, port)
}

#[test]
fn a_late_first_poll_solicits() {
    for late in [1001, 1002, 1500, 5000, 3_600_000] {
        let (mut net, mut port) = host(1);
        net.poll(Instant::from_millis(late), &mut port);
        assert_eq!(port.solicitations, 1, "first polled at {late} ms");
    }
}

#[test]
fn a_poll_before_the_delay_ends_names_the_solicitation_and_a_late_one_sends_it() {
    for seed in 1..=20 {
        for late in [1001, 5000, 3_600_000] {
            let (mut net, mut port) = host(seed);
            net.poll(Instant::ZERO, &mut port);
            assert_eq!(port.solicitations, 0, "the delay is at least 1 ms");
            let due = net.poll_at(Instant::ZERO).expect("a solicitation is to go");
            assert!(
                due <= Instant::from_millis(MOST_DELAY),
                "seed {seed}: {due}"
            );
            net.poll(Instant::from_millis(late), &mut port);
            assert_eq!(
                port.solicitations, 1,
                "seed {seed}, polled again at {late} ms"
            );
        }
    }
}

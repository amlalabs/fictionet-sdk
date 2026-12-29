//! "a host SHOULD send at least one solicitation in the case where an
//! advertisement is received prior to having sent a solicitation" (RFC 4861
//! section 6.3.7). As in Linux (`ndisc_router_discovery`), only an
//! advertisement that comes after a solicitation went ends them.

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net};

/// Long enough for `MAX_RTR_SOLICITATIONS`, one each `RTR_SOLICITATION_INTERVAL`.
const END: i64 = 35_000;
const ROUTER: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;
const NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

/// A Router Advertisement of the router at `ROUTER` to all nodes, with a
/// Router Lifetime of 1800 seconds.
fn advertisement() -> Vec<u8> {
    let mut message = vec![134, 0, 0, 0, 64, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut sum = 58 + 16;
    for part in [&ROUTER.to_be_bytes()[..], &NODES.to_be_bytes(), &message] {
        for pair in part.chunks(2) {
            sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
        }
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let check = !u16::try_from(sum).unwrap();
    message[2..4].copy_from_slice(&check.to_be_bytes());
    let mut frame = vec![0x33, 0x33, 0, 0, 0, 1, 2, 0, 0, 0, 0, 9, 0x86, 0xdd];
    frame.extend([0x60, 0, 0, 0, 0, 16, 58, 255]);
    frame.extend(ROUTER.to_be_bytes());
    frame.extend(NODES.to_be_bytes());
    frame.extend(message);
    frame
}

/// An Ethernet link that takes every frame, and brings `comes`.
#[derive(Default)]
struct Port {
    comes: Option<Vec<u8>>,
    read: Vec<u8>,
    frame: Vec<u8>,
    solicitations: usize,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.read = self.comes.take()?;
        Some(&self.read)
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

/// The times at which a Router Solicitation went from a host whose IPv6
/// address was set at time 0. It is polled at `polls` and then at the times it
/// names; the advertisement is there at the poll of `advertised`.
fn solicited(seed: u64, polls: &[i64], advertised: i64) -> Vec<i64> {
    let mut port = Port::default();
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
    let mut times = Vec::new();
    let mut polls = polls.iter().copied();
    let mut now = polls.next().unwrap();
    while now < END {
        if now == advertised {
            port.comes = Some(advertisement());
        }
        net.poll(Instant::from_millis(now), &mut port);
        assert!(port.comes.is_none(), "the frame was read");
        times.extend(std::iter::repeat_n(now, port.solicitations));
        port.solicitations = 0;
        let named = net
            .poll_at(Instant::from_millis(now))
            .map_or(END, |t| (t.total_micros() + 999) / 1000);
        now = polls.next().unwrap_or(named);
    }
    times
}

#[test]
fn an_advertisement_before_the_first_solicitation_ends_none() {
    for seed in 1..=20 {
        let quiet = solicited(seed, &[0, 1], END);
        assert_eq!(quiet.len(), 3, "seed {seed}: {quiet:?}");
        assert!(1 < quiet[0] && quiet[0] <= 1000, "seed {seed}: {quiet:?}");
        assert_eq!(solicited(seed, &[0, 1], 1), quiet, "seed {seed}");
    }
}

/// At a late first poll the advertisement waits and the first solicitation is
/// owed. It goes, and no other: by the time alone the advertisement may have
/// come after it, and then it ends them.
#[test]
fn an_advertisement_in_the_millisecond_of_the_first_solicitation_ends_the_others() {
    for late in [1001, 5000] {
        assert_eq!(solicited(1, &[late], late), [late]);
    }
}

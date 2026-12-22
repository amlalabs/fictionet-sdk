//! A UDP send the stack cannot carry out is refused at the call, never
//! taken and dropped at a later poll without a word (RFC 1122 section
//! 3.2.1.3: the source "MUST be one of its own IP addresses"; section
//! 3.3.4.2). A send naming a source the host does not hold now is refused
//! with `Unaddressable` and queues nothing, as Linux refuses it (EINVAL,
//! ENETUNREACH); the controls show held sources still go.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address};
use fictionet_net::{Error, Limits, Net, UdpMetadata};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Wire {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
    medium: Medium,
}

impl Wire {
    fn new() -> (Self, Shared, Shared) {
        let rx: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let tx: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let wire = Self {
            rx: rx.clone(),
            tx: tx.clone(),
            frame: Vec::new(),
            medium: Medium::Ip,
        };
        (wire, rx, tx)
    }

    /// The same over Ethernet, where an IPv6 address is tested before it
    /// is assigned (RFC 4862 section 5.4).
    fn ethernet() -> Self {
        let (mut wire, _, _) = Self::new();
        wire.medium = Medium::Ethernet;
        wire
    }
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

const LOCAL: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
const SECOND: Ipv4Address = Ipv4Address::new(192, 168, 1, 3);
const NEVER: Ipv4Address = Ipv4Address::new(192, 168, 1, 9);
const REMOTE: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
const PORT: u16 = 4000;
const REMOTE_PORT: u16 = 5000;
const DATA: &[u8] = b"silent-drop-probe";

/// Two UDP sockets of four datagrams and 4096 octets a queue, no TCP.
const LIMITS: Limits = Limits::new().udp(2, 4, 4096);

fn cidr(a: Ipv4Address) -> IpCidr {
    IpCidr::new(IpAddress::Ipv4(a), 24).unwrap()
}

fn to_remote() -> IpEndpoint {
    IpEndpoint::new(REMOTE.into(), REMOTE_PORT)
}

/// The UDP datagrams among the IPv4 packets that left: (source, data).
fn udp_sent(tx: &Shared) -> Vec<([u8; 4], Vec<u8>)> {
    tx.borrow_mut()
        .drain(..)
        .filter(|p| p.len() >= 28 && p[0] >> 4 == 4 && p[9] == 17)
        .map(|p| {
            let ihl = usize::from(p[0] & 0xf) * 4;
            let source = [p[12], p[13], p[14], p[15]];
            (source, p[ihl + 8..].to_vec())
        })
        .collect()
}

fn sum(octets: &[u8], mut acc: u32) -> u32 {
    let mut i = 0;
    while i + 1 < octets.len() {
        acc += u32::from(u16::from_be_bytes([octets[i], octets[i + 1]]));
        i += 2;
    }
    if i < octets.len() {
        acc += u32::from(octets[i]) << 8;
    }
    acc
}

fn fold(mut acc: u32) -> u16 {
    while acc > 0xffff {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

/// An IPv4 UDP datagram from `source`:`sport` to `destination`:`dport`
/// carrying `data`, with no UDP checksum (RFC 768).
fn udp4(source: [u8; 4], destination: [u8; 4], sport: u16, dport: u16, data: &[u8]) -> Vec<u8> {
    let total = 28 + data.len();
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(total as u16).to_be_bytes());
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&source);
    p[16..20].copy_from_slice(&destination);
    let c = fold(sum(&p, 0));
    p[10..12].copy_from_slice(&c.to_be_bytes());
    p.extend_from_slice(&sport.to_be_bytes());
    p.extend_from_slice(&dport.to_be_bytes());
    p.extend_from_slice(&((8 + data.len()) as u16).to_be_bytes());
    p.extend_from_slice(&[0, 0]);
    p.extend_from_slice(data);
    p
}

/// Control: a datagram from a second address the host holds goes from it.
#[test]
fn control_a_datagram_from_a_held_second_address_goes() {
    let (mut wire, _rx, tx) = Wire::new();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(LIMITS)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL), cidr(SECOND)]).unwrap();
    let s = net.bind_udp(PORT).unwrap();
    let from = UdpMetadata::new(to_remote(), Some(SECOND.into()));
    net.udp_mut(&s).send_to(DATA, from).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&tx), vec![(SECOND.octets(), DATA.to_vec())]);
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), None);
}

/// D1c: a send naming a source the host never held is refused at the
/// call, as Linux refuses it (EINVAL, ENETUNREACH), and nothing is queued.
#[test]
fn a_send_naming_a_source_the_host_never_held_is_refused_at_the_call() {
    let (mut wire, _rx, tx) = Wire::new();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(LIMITS)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(PORT).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let from = UdpMetadata::new(to_remote(), Some(NEVER.into()));
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, from),
        Err(Error::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&tx), vec![], "nothing went");
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), None);
}

/// D1c: a socket bound to an address the host no longer holds: its next
/// send is refused at the call, as Linux refuses it (ENETUNREACH).
#[test]
fn a_send_from_a_bound_address_already_removed_is_refused_at_the_call() {
    let (mut wire, _rx, tx) = Wire::new();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(LIMITS)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL), cidr(SECOND)]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let s = net.bind_udp((IpAddress::Ipv4(SECOND), PORT)).unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, to_remote()),
        Err(Error::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&tx), vec![], "nothing went");
}

/// D1d: a reply to a datagram that came to the limited broadcast address,
/// sent with the metadata the receive gave (whose local address is the
/// broadcast address), is refused at the call: no host sends from it.
#[test]
fn a_reply_with_the_metadata_of_a_received_broadcast_is_refused_at_the_call() {
    let (mut wire, rx, tx) = Wire::new();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(LIMITS)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(PORT).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    rx.borrow_mut().push_back(udp4(
        REMOTE.octets(),
        [255; 4],
        REMOTE_PORT,
        PORT,
        b"who is there",
    ));
    net.poll(Instant::ZERO, &mut wire);
    let mut buf = [0u8; 64];
    let (n, meta) = net.udp_mut(&s).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"who is there");
    assert_eq!(
        meta.local_address(),
        Some(IpAddress::v4(255, 255, 255, 255)),
        "control: it came to the broadcast address"
    );
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, meta),
        Err(Error::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&tx), vec![], "nothing went");
}

/// Control for D1b: a broadcast queued under the bootstrap permission goes
/// from 0.0.0.0 at the next poll.
#[test]
fn control_a_bootstrap_broadcast_goes_from_zero() {
    let (mut wire, _rx, tx) = Wire::new();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(LIMITS)
        .acquiring()
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    let s = net.bind_udp(68).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    net.send_broadcast(&s, 67, DATA).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&tx), vec![([0; 4], DATA.to_vec())]);
}

/// The IPv6 UDP datagrams among the packets that left: (source, data).
fn udp6_sent(tx: &Shared) -> Vec<([u8; 16], Vec<u8>)> {
    tx.borrow_mut()
        .drain(..)
        .filter(|p| p.len() >= 48 && p[0] >> 4 == 6 && p[6] == 17)
        .map(|p| {
            let mut source = [0u8; 16];
            source.copy_from_slice(&p[8..24]);
            (source, p[48..].to_vec())
        })
        .collect()
}

/// D1c control: an IPv6 address given by `set_ip_addrs` is the host's
/// from the next poll, when IP takes the link's report that it is unique
/// (RFC 4862 section 5.4; at once on a link with no test). Before that poll
/// a send naming it is refused at the call, as Linux refuses one naming an
/// address still tentative (EINVAL), even with no Duplicate Address
/// Detection; after it the send goes from it.
#[test]
fn a_send_naming_an_ipv6_address_given_since_the_last_poll_is_refused_until_the_poll() {
    let (mut wire, _rx, tx) = Wire::new();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(LIMITS)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(PORT).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let own = IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1);
    net.set_ip_addrs(&[cidr(LOCAL), IpCidr::new(own, 64).unwrap()])
        .unwrap();
    let remote = IpEndpoint::new(IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2), REMOTE_PORT);
    let from = UdpMetadata::new(remote, Some(own));
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, from),
        Err(Error::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::from_millis(1), &mut wire);
    assert_eq!(udp6_sent(&tx), vec![], "nothing went");
    assert_eq!(net.udp_mut(&s).send_to(DATA, from), Ok(()));
    net.poll(Instant::from_millis(2), &mut wire);
    let IpAddress::Ipv6(o) = own else {
        unreachable!()
    };
    assert_eq!(udp6_sent(&tx), vec![(o.octets(), DATA.to_vec())]);
}

/// D1c control over Ethernet: an IPv6 address under its uniqueness test is
/// not yet the host's (RFC 4862 section 5.4: "A tentative address is not
/// considered assigned to an interface"), so a send naming it is refused
/// at the call, as Linux refuses it (EINVAL); once the test ends it goes.
#[test]
fn a_send_naming_a_tentative_ipv6_address_is_refused_until_its_test_ends() {
    let mut wire = Wire::ethernet();
    let mut net = Net::builder(super::net_config_of(
        HardwareAddress::Ethernet(fictionet_net::wire::EthernetAddress([2, 0, 0, 0, 0, 1])),
        1,
        1,
    ))
    .limits(LIMITS)
    .build(&mut wire, Instant::ZERO)
    .unwrap();
    let s = net.bind_udp(PORT).unwrap();
    let own = IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(own, 64).unwrap()]).unwrap();
    let remote = IpEndpoint::new(IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2), REMOTE_PORT);
    let from = UdpMetadata::new(remote, Some(own));
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, from),
        Err(Error::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    let mut ms = 0;
    while ms <= 5_000 {
        net.poll(Instant::from_millis(ms), &mut wire);
        ms += 100;
    }
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, from),
        Ok(()),
        "assigned after its test"
    );
}

/// 127.0.0.1 and ::1 are not addresses of this host, so no socket is bound
/// to one and no send names one: each call is refused, where Linux refuses
/// the send to another host (net/ipv4/route.c,
/// `ip_route_output_key_hash_rcu`: EINVAL). Nothing goes on the link (RFC
/// 1122 3.2.1.3 (g)).
#[test]
fn a_loopback_source_is_refused_at_the_bind_and_at_the_send() {
    let own6 = IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1);
    let peer6 = IpEndpoint::new(IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2), REMOTE_PORT);
    let lo4 = IpAddress::v4(127, 0, 0, 1);
    let lo6 = IpAddress::v6(0, 0, 0, 0, 0, 0, 0, 1);
    for (lo, peer) in [(lo4, to_remote()), (lo6, peer6)] {
        let (mut wire, _rx, tx) = Wire::new();
        let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
            .limits(LIMITS)
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[cidr(LOCAL), IpCidr::new(own6, 64).unwrap()])
            .unwrap();
        net.poll(Instant::ZERO, &mut wire);
        tx.borrow_mut().clear();
        assert_eq!(
            net.bind_udp((lo, PORT)).err(),
            Some(Error::NotLocal),
            "a bind to {lo}"
        );
        let any = net.bind_udp(PORT).unwrap();
        let from = UdpMetadata::new(peer, Some(lo));
        assert_eq!(
            net.udp_mut(&any).send_to(DATA, from),
            Err(Error::Unaddressable),
            "a send naming {lo}"
        );
        net.poll(Instant::from_millis(1), &mut wire);
        assert!(tx.borrow().is_empty(), "nothing goes on the link");
        net.udp_mut(&any).send_to(DATA, peer).unwrap();
        net.poll(Instant::from_millis(2), &mut wire);
        assert_eq!(tx.borrow().len(), 1, "control: the peer can be reached");
    }
}

/// The UDP datagrams among the Ethernet IPv4 frames that left: (source, data).
fn udp_sent_on(medium: Medium, tx: &Shared) -> Vec<([u8; 4], Vec<u8>)> {
    if matches!(medium, Medium::Ip) {
        return udp_sent(tx);
    }
    tx.borrow_mut()
        .drain(..)
        .filter(|f| {
            f.len() >= 14 + 28
                && f[12] == 0x08
                && f[13] == 0x00
                && f[14] >> 4 == 4
                && f[14 + 9] == 17
        })
        .map(|f| {
            let p = &f[14..];
            let ihl = usize::from(p[0] & 0xf) * 4;
            let udp_len = usize::from(u16::from_be_bytes([p[ihl + 4], p[ihl + 5]]));
            let source = [p[12], p[13], p[14], p[15]];
            (source, p[ihl + 8..ihl + udp_len].to_vec())
        })
        .collect()
}

/// With no IPv4 address on the interface, a plain UDP socket's send to the
/// limited broadcast address or to a unicast IPv4 destination is refused at
/// the call (as Linux refuses it with ENETUNREACH), queues nothing, leaves
/// no deferred poll delay, and emits nothing when an IPv4 address is later
/// set. Once an IPv4 address is set, the broadcast leaves from it.
#[test]
fn an_ipv4_send_with_no_ipv4_address_is_refused_at_the_call() {
    let broadcast = IpEndpoint::new(IpAddress::v4(255, 255, 255, 255), 67);
    let unicast = IpEndpoint::new(REMOTE.into(), 67);
    let own = Ipv4Address::new(10, 0, 0, 1);
    for (medium, hw) in [
        (Medium::Ip, HardwareAddress::Ip),
        (
            Medium::Ethernet,
            HardwareAddress::Ethernet(fictionet_net::wire::EthernetAddress([2, 0, 0, 0, 0, 1])),
        ),
    ] {
        let (mut wire, _rx, tx) = Wire::new();
        wire.medium = medium;
        let mut net = Net::builder(super::net_config_of(hw, 1, 1))
            .limits(LIMITS)
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        let s = net.bind_udp(68).unwrap();

        assert_eq!(
            net.udp_mut(&s).send_to(b"DISCOVER", broadcast),
            Err(Error::Unaddressable),
            "{medium:?}: broadcast without IPv4 address"
        );
        assert_eq!(
            net.udp_mut(&s).send_to_with(8, broadcast, |room| {
                room.copy_from_slice(b"DISCOVER");
                Some(())
            }),
            Err(Error::Unaddressable),
            "{medium:?}: send_to_with broadcast without IPv4 address"
        );
        assert_eq!(
            net.udp_mut(&s).reserve(8, broadcast).map(|_| ()),
            Err(Error::Unaddressable),
            "{medium:?}: reserve broadcast without IPv4 address"
        );
        assert_eq!(
            net.udp_mut(&s).send_to(b"UNICAST", unicast),
            Err(Error::Unaddressable),
            "{medium:?}: unicast without IPv4 address"
        );
        assert_eq!(
            net.udp(&s).status().unwrap().send_queue,
            0,
            "{medium:?}: nothing queued"
        );
        assert_eq!(
            net.udp_mut(&s).take_error().unwrap(),
            None,
            "{medium:?}: no async error"
        );

        net.poll(Instant::ZERO, &mut wire);
        assert_eq!(
            net.poll_delay(Instant::ZERO),
            None,
            "{medium:?}: no deferred wake"
        );
        net.poll(Instant::from_millis(300_000), &mut wire);
        assert_eq!(
            net.poll_delay(Instant::from_millis(300_000)),
            None,
            "{medium:?}: still no deferred wake after 5 minutes"
        );
        assert_eq!(
            udp_sent_on(medium, &tx),
            vec![],
            "{medium:?}: nothing went during 5 minutes"
        );

        net.set_ip_addrs(&[cidr(own)]).unwrap();
        net.poll(Instant::from_millis(300_001), &mut wire);
        assert_eq!(
            udp_sent_on(medium, &tx),
            vec![],
            "{medium:?}: no stale datagram leaves after setting an IPv4 address"
        );

        assert_eq!(
            net.udp_mut(&s).send_to(b"DISCOVER", broadcast),
            Ok(()),
            "{medium:?}: control: broadcast succeeds once IPv4 address is set"
        );
        net.poll(Instant::from_millis(300_002), &mut wire);
        assert_eq!(
            udp_sent_on(medium, &tx),
            vec![(own.octets(), b"DISCOVER".to_vec())],
            "{medium:?}: control: broadcast leaves from the configured IPv4 address"
        );
    }
}

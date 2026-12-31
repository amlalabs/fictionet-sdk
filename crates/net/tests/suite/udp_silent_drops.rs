//! A UDP send the stack cannot carry out is refused at the call, never
//! taken and dropped at a later poll without a word (RFC 1122 section
//! 3.2.1.3: the source "MUST be one of its own IP addresses"; section
//! 3.3.4.2). A send naming a source the host does not hold now is refused
//! with `Unaddressable` and queues nothing, as Linux refuses it (EINVAL,
//! ENETUNREACH); the controls show held sources still go. A datagram taken
//! at the call that UDP can no longer send at the poll is dropped, and its
//! socket reads why at `take_error` (RFC 1122 section 4.1.4).

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::{BindError, UdpSendError};
use fictionet_net::phy::{Device, Medium};
use fictionet_net::socket::udp::{SendRefusal, UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, UdpMetadata};

use super::memory::{Link, links};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

const LOCAL: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
const SECOND: Ipv4Address = Ipv4Address::new(192, 168, 1, 3);
const NEVER: Ipv4Address = Ipv4Address::new(192, 168, 1, 9);
const REMOTE: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
const PORT: u16 = 4000;
const REMOTE_PORT: u16 = 5000;
const DATA: &[u8] = b"silent-drop-probe";

/// What a socket reads when the host gave up the source of a datagram it
/// queued.
const NOT_LOCAL: Option<UdpError> = Some(UdpError::Refused(SendRefusal::Arguments));

fn cidr(a: Ipv4Address) -> Cidr {
    Cidr::new(Address::from(a), 24).unwrap()
}

fn to_remote() -> Endpoint {
    Endpoint::new(REMOTE.into(), REMOTE_PORT)
}

/// The packets that came to `peer`.
fn packets(peer: &mut Link) -> impl Iterator<Item = Vec<u8>> {
    core::iter::from_fn(|| peer.receive(Instant::ZERO).map(<[u8]>::to_vec))
}

/// The UDP datagrams among the IPv4 packets that left: (source, data).
fn udp_sent(peer: &mut Link) -> Vec<([u8; 4], Vec<u8>)> {
    packets(peer)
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

const fn fold(mut acc: u32) -> u16 {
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
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL), cidr(SECOND)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let from = UdpMetadata::new(to_remote(), Some(SECOND.into()));
    net.udp_mut(&s).send_to(DATA, from).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![(SECOND.octets(), DATA.to_vec())]);
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), None);
}

/// D1c: a send naming a source the host never held is refused at the
/// call, as Linux refuses it (EINVAL, ENETUNREACH), and nothing is queued.
#[test]
fn a_send_naming_a_source_the_host_never_held_is_refused_at_the_call() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let from = UdpMetadata::new(to_remote(), Some(NEVER.into()));
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, from),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![], "nothing went");
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), None);
}

/// D1c: a socket bound to an address the host no longer holds: its next
/// send is refused at the call, as Linux refuses it (ENETUNREACH).
#[test]
fn a_send_from_a_bound_address_already_removed_is_refused_at_the_call() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL), cidr(SECOND)]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let s = net
        .bind_udp((Address::from(SECOND), PORT), UDP, UdpOptions::new())
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, to_remote()),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![], "nothing went");
}

/// D1d: a reply to a datagram that came to the limited broadcast address,
/// sent with the metadata the receive gave (whose local address is the
/// broadcast address), is refused at the call: no host sends from it.
#[test]
fn a_reply_with_the_metadata_of_a_received_broadcast_is_refused_at_the_call() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let packet = udp4(
        REMOTE.octets(),
        [255; 4],
        REMOTE_PORT,
        PORT,
        b"who is there",
    );
    let room = peer.transmit(Instant::ZERO, packet.len()).unwrap();
    room.copy_from_slice(&packet);
    peer.send();
    net.poll(Instant::ZERO, &mut wire);
    let mut buf = [0u8; 64];
    let (n, meta) = net.udp_mut(&s).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"who is there");
    assert_eq!(
        meta.local_address(),
        Some(Address::V4([255, 255, 255, 255])),
        "control: it came to the broadcast address"
    );
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, meta),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        0,
        "nothing queued"
    );
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![], "nothing went");
}

/// Control for D1b: a broadcast queued under the bootstrap permission goes
/// from 0.0.0.0 at the next poll.
#[test]
fn control_a_bootstrap_broadcast_goes_from_zero() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .acquiring()
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    net.send_broadcast(&s, 67, DATA).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![([0; 4], DATA.to_vec())]);
}

/// A broadcast queued under the bootstrap permission needs no address: it
/// goes from 0.0.0.0 when the host gives up its last one before the poll.
#[test]
fn a_bootstrap_broadcast_goes_from_zero_when_the_last_address_is_removed() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .acquiring()
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    net.send_broadcast(&s, 67, DATA).unwrap();
    net.set_ip_addrs(&[]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![([0; 4], DATA.to_vec())]);
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), None);
}

/// The IPv6 UDP datagrams among the packets that left: (source, data).
fn udp6_sent(peer: &mut Link) -> Vec<([u8; 16], Vec<u8>)> {
    packets(peer)
        .filter(|p| p.len() >= 48 && p[0] >> 4 == 6 && p[6] == 17)
        .map(|p| {
            let mut source = [0u8; 16];
            source.copy_from_slice(&p[8..24]);
            (source, p[48..].to_vec())
        })
        .collect()
}

/// An IPv6 address given by `set_ip_addrs` on a link with no address test
/// is the host's from the moment it is set, matching Linux (`IFF_NOARP`
/// clears `IFA_F_TENTATIVE` immediately in `addrconf_dad_begin`): a send
/// naming it as source queues at once and goes on the next poll.
#[test]
fn a_send_naming_an_untested_ipv6_address_goes_from_the_moment_it_is_set() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let own = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1));
    net.set_ip_addrs(&[cidr(LOCAL), Cidr::new(own, 64).unwrap()])
        .unwrap();
    let remote = Endpoint::new(
        Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2)),
        REMOTE_PORT,
    );
    let from = UdpMetadata::new(remote, Some(own));
    assert_eq!(net.udp_mut(&s).send_to(DATA, from), Ok(()));
    assert_eq!(
        net.udp(&s).status().unwrap().send_queue,
        DATA.len(),
        "datagram queued immediately"
    );
    net.poll(Instant::from_millis(1), &mut wire);
    let Address::V6(o) = own else { unreachable!() };
    assert_eq!(udp6_sent(&mut peer), vec![(o, DATA.to_vec())]);
}

/// D1c control over Ethernet: an IPv6 address under its uniqueness test is
/// not yet the host's (RFC 4862 section 5.4: "A tentative address is not
/// considered assigned to an interface"), so a send naming it is refused
/// at the call, as Linux refuses it (EINVAL); once the test ends it goes.
#[test]
fn a_send_naming_a_tentative_ipv6_address_is_refused_until_its_test_ends() {
    let (mut wire, _peer) = links();
    wire.medium = Medium::Ethernet;
    let mut net = Net::builder(
        HardwareAddress::Ethernet(fictionet_net::address::EthernetAddress([2, 0, 0, 0, 0, 1])),
        super::secrets_of(1, 1),
    )
    .udp_capacity(2)
    .build(&mut wire, Instant::ZERO)
    .unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let own = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1));
    net.set_ip_addrs(&[Cidr::new(own, 64).unwrap()]).unwrap();
    let remote = Endpoint::new(
        Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2)),
        REMOTE_PORT,
    );
    let from = UdpMetadata::new(remote, Some(own));
    assert_eq!(
        net.udp_mut(&s).send_to(DATA, from),
        Err(UdpSendError::Unaddressable)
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

/// `127.0.0.1` and `::1` are not addresses of this host, so no socket is bound
/// to one and no send names one: each call is refused, where Linux refuses
/// the send to another host (net/ipv4/route.c,
/// `ip_route_output_key_hash_rcu`: EINVAL). Nothing goes on the link (RFC
/// 1122 3.2.1.3 (g)).
#[test]
fn a_loopback_source_is_refused_at_the_bind_and_at_the_send() {
    let own6 = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1));
    let peer6 = Endpoint::new(
        Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2)),
        REMOTE_PORT,
    );
    let lo4 = Address::V4([127, 0, 0, 1]);
    let lo6 = Address::from(Ipv6Address::new(0, 0, 0, 0, 0, 0, 0, 1));
    for (lo, peer) in [(lo4, to_remote()), (lo6, peer6)] {
        let (mut wire, mut peer_link) = links();
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .udp_capacity(2)
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[cidr(LOCAL), Cidr::new(own6, 64).unwrap()])
            .unwrap();
        net.poll(Instant::ZERO, &mut wire);
        packets(&mut peer_link).for_each(drop);
        assert_eq!(
            net.bind_udp((lo, PORT), UDP, UdpOptions::new()).err(),
            Some(BindError::NotLocal),
            "a bind to {lo}"
        );
        let any = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
        let from = UdpMetadata::new(peer, Some(lo));
        assert_eq!(
            net.udp_mut(&any).send_to(DATA, from),
            Err(UdpSendError::Unaddressable),
            "a send naming {lo}"
        );
        net.poll(Instant::from_millis(1), &mut wire);
        assert_eq!(
            packets(&mut peer_link).count(),
            0,
            "nothing goes on the link"
        );
        net.udp_mut(&any).send_to(DATA, peer).unwrap();
        net.poll(Instant::from_millis(2), &mut wire);
        assert_eq!(
            packets(&mut peer_link).count(),
            1,
            "control: the peer can be reached"
        );
    }
}

/// RFC 4291 section 2.7: a group of interface-local scope "is useful only for
/// loopback transmission of multicast". A datagram to one is taken and goes
/// nowhere on another link, as Linux frees it (`ip6_finish_output2`); the next
/// one still goes.
#[test]
fn a_datagram_to_an_interface_local_group_goes_out_only_on_a_loopback_link() {
    let own = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1));
    let peer = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2));
    for loopback in [false, true] {
        for (scope, group) in [(0xff01, 1), (0xff01, 2), (0xff11, 0x101), (0xff02, 1)] {
            let (mut wire, mut other) = links();
            wire.loopback = loopback;
            let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
                .udp_capacity(2)
                .build(&mut wire, Instant::ZERO)
                .unwrap();
            net.set_ip_addrs(&[Cidr::new(own, 64).unwrap()]).unwrap();
            net.poll(Instant::ZERO, &mut wire);
            packets(&mut other).for_each(drop);
            let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
            let group = Address::from(Ipv6Address::new(scope, 0, 0, 0, 0, 0, 0, group));
            for (at, to, sent) in [
                (1, group, usize::from(loopback || scope == 0xff02)),
                (2, peer, 1),
            ] {
                let to = Endpoint::new(to, REMOTE_PORT);
                net.udp_mut(&s).send_to(DATA, to).unwrap();
                net.poll(Instant::from_millis(at), &mut wire);
                let left = packets(&mut other).count();
                assert_eq!(left, sent, "{to}, loopback {loopback}");
            }
        }
    }
}

/// D1a: a datagram queued from an address the host held at the send, the
/// address removed before the poll that would send it.
#[test]
fn a_datagram_whose_named_source_is_removed_before_the_poll_tells_its_socket() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL), cidr(SECOND)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let from = UdpMetadata::new(to_remote(), Some(SECOND.into()));
    assert_eq!(net.udp_mut(&s).send_to(DATA, from), Ok(()));
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![], "nothing went for it");
    assert_eq!(net.udp(&s).status().unwrap().send_queue, 0, "it is gone");
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), NOT_LOCAL);
}

/// D1b: a broadcast queued from 0.0.0.0 under the bootstrap permission,
/// the permission ended (`end_bootstrap`) before the poll that would send
/// it.
#[test]
fn a_bootstrap_broadcast_whose_permission_ends_before_the_poll_tells_its_socket() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .acquiring()
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    assert_eq!(net.send_broadcast(&s, 67, DATA), Ok(()));
    let s = net.end_bootstrap(s).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![], "nothing went for it");
    assert_eq!(net.udp(&s).status().unwrap().send_queue, 0, "it is gone");
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), NOT_LOCAL);
}

/// D1a through the split send: the place is reserved and committed from an
/// address the host holds, and the address is removed; the poll that would
/// send the datagram tells the socket. (Removed before the commit, the
/// commit is refused: `udp_reserve_change`.)
#[test]
fn a_split_send_whose_source_is_removed_after_the_commit_tells_its_socket() {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[cidr(LOCAL), cidr(SECOND)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    let from = UdpMetadata::new(to_remote(), Some(SECOND.into()));
    net.udp_mut(&s)
        .reserve(DATA.len(), from)
        .unwrap()
        .copy_from_slice(DATA);
    assert_eq!(net.udp_mut(&s).commit(), Ok(()));
    net.set_ip_addrs(&[cidr(LOCAL)]).unwrap();
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(udp_sent(&mut peer), vec![], "nothing went for it");
    assert_eq!(net.udp(&s).status().unwrap().send_queue, 0, "it is gone");
    assert_eq!(net.udp_mut(&s).take_error().unwrap(), NOT_LOCAL);
}

fn address(v6: bool, last: u8) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)))
    } else {
        Address::V4([10, 0, 0, last])
    }
}

fn hold(net: &mut OwnedNet, v6: bool, last: u8) {
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[Cidr::new(address(v6, last), prefix).unwrap()])
        .unwrap();
}

fn run(net: &mut OwnedNet, link: &mut Link, now: &mut i64, polls: usize) {
    for _ in 0..polls {
        net.poll(Instant::from_millis(*now), link);
        *now += 1;
    }
}

/// A socket bound to the host's only address of its family queues a
/// datagram and the host gives the address up: nothing leaves, and the
/// program reads why, over IPv4 and IPv6.
#[test]
fn a_datagram_whose_source_is_given_up_is_reported() {
    for v6 in [false, true] {
        let (mut link, mut peer) = links();
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        let mut now = 0;
        hold(&mut net, v6, 1);
        run(&mut net, &mut link, &mut now, 10);
        packets(&mut peer).for_each(drop);
        let s = net
            .bind_udp((address(v6, 1), 1000), UDP, UdpOptions::new())
            .unwrap();
        let to = Endpoint::new(address(v6, 2), 2000);
        let queued = net.udp_mut(&s).send_to_with(6, to, |room| {
            room.copy_from_slice(b"queued");
            Some(())
        });
        assert_eq!(queued, Ok(Some(())));
        hold(&mut net, v6, 9);
        run(&mut net, &mut link, &mut now, 50);
        let left = net.udp(&s).status().unwrap().send_queue;
        let sent = packets(&mut peer).count();
        let error = net.udp_mut(&s).take_error().unwrap();
        assert_eq!(
            (sent, left, error),
            (0, 0, NOT_LOCAL),
            "IPv6 {v6}: nothing leaves from the address given up, and the program reads why"
        );
    }
}

/// The UDP datagrams among the Ethernet IPv4 frames that left: (source, data).
fn udp_sent_on(medium: Medium, peer: &mut Link) -> Vec<([u8; 4], Vec<u8>)> {
    if matches!(medium, Medium::Ip) {
        return udp_sent(peer);
    }
    packets(peer)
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

/// Each way to send over IPv4 is refused at the call, queues nothing and
/// leaves no error to read.
fn refuses_each_ipv4_send(
    net: &mut OwnedNet,
    s: &fictionet_net::UdpSocket,
    medium: Medium,
    broadcast: Endpoint,
    unicast: Endpoint,
) {
    assert_eq!(
        net.udp_mut(s).send_to(b"DISCOVER", broadcast),
        Err(UdpSendError::Unaddressable),
        "{medium:?}: broadcast without IPv4 address"
    );
    assert_eq!(
        net.udp_mut(s).send_to_with(8, broadcast, |room| {
            room.copy_from_slice(b"DISCOVER");
            Some(())
        }),
        Err(UdpSendError::Unaddressable),
        "{medium:?}: send_to_with broadcast without IPv4 address"
    );
    assert_eq!(
        net.udp_mut(s).reserve(8, broadcast).map(|_| ()),
        Err(UdpSendError::Unaddressable),
        "{medium:?}: reserve broadcast without IPv4 address"
    );
    assert_eq!(
        net.udp_mut(s).send_to(b"UNICAST", unicast),
        Err(UdpSendError::Unaddressable),
        "{medium:?}: unicast without IPv4 address"
    );
    assert_eq!(
        net.udp(s).status().unwrap().send_queue,
        0,
        "{medium:?}: nothing queued"
    );
    assert_eq!(
        net.udp_mut(s).take_error().unwrap(),
        None,
        "{medium:?}: no async error"
    );
}

/// With no IPv4 address on the interface, a plain UDP socket's send to the
/// limited broadcast address or to a unicast IPv4 destination is refused at
/// the call (as Linux refuses it with ENETUNREACH), queues nothing, leaves
/// no deferred poll delay, and emits nothing when an IPv4 address is later
/// set. Once an IPv4 address is set, the broadcast leaves from it.
#[test]
fn an_ipv4_send_with_no_ipv4_address_is_refused_at_the_call() {
    let broadcast = Endpoint::new(Address::V4([255, 255, 255, 255]), 67);
    let unicast = Endpoint::new(REMOTE.into(), 67);
    let own = Ipv4Address::new(10, 0, 0, 1);
    for (medium, hw) in [
        (Medium::Ip, HardwareAddress::Ip),
        (
            Medium::Ethernet,
            HardwareAddress::Ethernet(fictionet_net::address::EthernetAddress([2, 0, 0, 0, 0, 1])),
        ),
    ] {
        let (mut link, mut peer) = links();
        link.medium = medium;
        let mut net = Net::builder(hw, super::secrets_of(1, 1))
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();

        refuses_each_ipv4_send(&mut net, &s, medium, broadcast, unicast);

        net.poll(Instant::ZERO, &mut link);
        assert_eq!(
            net.poll_delay(Instant::ZERO),
            None,
            "{medium:?}: no deferred wake"
        );
        net.poll(Instant::from_millis(300_000), &mut link);
        assert_eq!(
            net.poll_delay(Instant::from_millis(300_000)),
            None,
            "{medium:?}: still no deferred wake after 5 minutes"
        );
        assert_eq!(
            udp_sent_on(medium, &mut peer),
            vec![],
            "{medium:?}: nothing went during 5 minutes"
        );

        net.set_ip_addrs(&[cidr(own)]).unwrap();
        net.poll(Instant::from_millis(300_001), &mut link);
        assert_eq!(
            udp_sent_on(medium, &mut peer),
            vec![],
            "{medium:?}: no stale datagram leaves after setting an IPv4 address"
        );

        assert_eq!(
            net.udp_mut(&s).send_to(b"DISCOVER", broadcast),
            Ok(()),
            "{medium:?}: control: broadcast succeeds once IPv4 address is set"
        );
        net.poll(Instant::from_millis(300_002), &mut link);
        assert_eq!(
            udp_sent_on(medium, &mut peer),
            vec![(own.octets(), b"DISCOVER".to_vec())],
            "{medium:?}: control: broadcast leaves from the configured IPv4 address"
        );
    }
}

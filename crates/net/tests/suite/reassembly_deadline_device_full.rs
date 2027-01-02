//! A reassembly past its deadline ends in every poll that sends (RFC 1122
//! 3.3.2, RFC 8200 4.5), also when the device lends no room for the link's
//! own frame and the poll sends nothing. Through public calls alone.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions};
use fictionet_net::{Net, OwnedNet};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }
}

/// An Ethernet device that can be told to lend no room for a frame.
struct Wire {
    rx: VecDeque<Vec<u8>>,
    wrote: Vec<Vec<u8>>,
    /// The lengths it lent no room for.
    refused: Vec<usize>,
    /// The frames it still lends room for.
    room: usize,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        if self.room == 0 {
            self.refused.push(len);
            return None;
        }
        if self.room != usize::MAX {
            self.room -= 1;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.wrote.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

const OWN_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const OWN: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 2];
/// It answers no lookup.
const SILENT: [u8; 4] = [10, 0, 0, 9];
/// 2001:db8::1 and 2001:db8::2.
const OWN6: [u8; 16] = [0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
/// The solicited-node group of `OWN6`, and its Ethernet address.
const GROUP6: [u8; 16] = [0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, 0, 0, 1];
const GROUP_MAC: [u8; 6] = [0x33, 0x33, 0xff, 0, 0, 1];
const PORT: u16 = 9000;

#[derive(Clone, Copy, Debug)]
enum Family {
    V4,
    V6,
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

fn ethernet(to: [u8; 6], kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = to.to_vec();
    f.extend_from_slice(&PEER_MAC);
    f.extend_from_slice(&kind.to_be_bytes());
    f.extend_from_slice(payload);
    f.resize(f.len().max(60), 0);
    f
}

/// The peer's ARP request for the host's address.
fn arp_request() -> Vec<u8> {
    let mut a = vec![0, 1, 8, 0, 6, 4, 0, 1];
    a.extend_from_slice(&PEER_MAC);
    a.extend_from_slice(&PEER);
    a.extend_from_slice(&[0; 6]);
    a.extend_from_slice(&OWN);
    ethernet([0xff; 6], 0x0806, &a)
}

/// The checksum of `message` of protocol `next` between two IPv6 addresses.
fn checksum6(to: [u8; 16], next: u8, message: &[u8]) -> [u8; 2] {
    let mut pseudo = PEER6.to_vec();
    pseudo.extend_from_slice(&to);
    pseudo.extend_from_slice(&(message.len() as u32).to_be_bytes());
    pseudo.extend_from_slice(&[0, 0, 0, next]);
    fold(sum(message, sum(&pseudo, 0))).to_be_bytes()
}

/// The frame of the peer's IPv6 packet to `to`.
fn packet6(mac: [u8; 6], to: [u8; 16], next: u8, hops: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(payload.len() as u16).to_be_bytes());
    p.extend_from_slice(&[next, hops]);
    p.extend_from_slice(&PEER6);
    p.extend_from_slice(&to);
    p.extend_from_slice(payload);
    ethernet(mac, 0x86dd, &p)
}

/// The peer's Neighbor Solicitation for the host's address.
fn solicitation() -> Vec<u8> {
    let mut m = vec![135, 0, 0, 0, 0, 0, 0, 0];
    m.extend_from_slice(&OWN6);
    m.extend_from_slice(&[1, 1]);
    m.extend_from_slice(&PEER_MAC);
    let c = checksum6(GROUP6, 58, &m);
    m[2..4].copy_from_slice(&c);
    packet6(GROUP_MAC, GROUP6, 58, 255, &m)
}

/// The UDP datagram from the peer to the host's port carrying `data`.
fn udp(family: Family, data: &[u8]) -> Vec<u8> {
    let len = (8 + data.len()) as u16;
    let mut u = 5000u16.to_be_bytes().to_vec();
    u.extend_from_slice(&PORT.to_be_bytes());
    u.extend_from_slice(&len.to_be_bytes());
    u.extend_from_slice(&[0, 0]);
    u.extend_from_slice(data);
    let c = match family {
        Family::V4 => {
            let mut pseudo = PEER.to_vec();
            pseudo.extend_from_slice(&OWN);
            pseudo.extend_from_slice(&[0, 17]);
            pseudo.extend_from_slice(&len.to_be_bytes());
            fold(sum(&u, sum(&pseudo, 0))).to_be_bytes()
        }
        Family::V6 => checksum6(OWN6, 17, &u),
    };
    u[6..8].copy_from_slice(&c);
    u
}

/// The frame of the first fragment of the peer's datagram `id`, carrying `part`; another follows.
fn first_fragment(family: Family, id: u16, part: &[u8]) -> Vec<u8> {
    if matches!(family, Family::V6) {
        let mut f = vec![17, 0, 0, 1, 0, 0];
        f.extend_from_slice(&id.to_be_bytes());
        f.extend_from_slice(part);
        return packet6(OWN_MAC, OWN6, 44, 64, &f);
    }
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + part.len()) as u16).to_be_bytes());
    p[4..6].copy_from_slice(&id.to_be_bytes());
    p[6] = 0x20;
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&PEER);
    p[16..20].copy_from_slice(&OWN);
    let c = fold(sum(&p, 0));
    p[10..12].copy_from_slice(&c.to_be_bytes());
    p.extend_from_slice(part);
    ethernet(OWN_MAC, 0x0800, &p)
}

/// What a frame the host wrote is, for the printed run.
fn named(frame: &[u8]) -> String {
    let kind = u16::from_be_bytes([frame[12], frame[13]]);
    let p = &frame[14..];
    match kind {
        0x0806 => format!("ARP op {} for {:?}", p[7], &p[24..28]),
        0x0800 if p[9] == 1 => {
            let ihl = usize::from(p[0] & 0xf) * 4;
            format!(
                "ICMP type {} code {} to {:?}",
                p[ihl],
                p[ihl + 1],
                &p[16..20]
            )
        }
        0x0800 => format!("IPv4 protocol {} to {:?}", p[9], &p[16..20]),
        0x86dd if p[6] == 58 => format!("ICMPv6 type {} code {}", p[40], p[41]),
        other => format!("EtherType {other:#06x}"),
    }
}

fn names(frames: &[Vec<u8>]) -> Vec<String> {
    frames.iter().map(|f| named(f)).collect()
}

fn host(seed: u64) -> (Wire, OwnedNet) {
    host_with(seed, 16)
}

/// As `host`, with places for `messages` ICMP messages.
fn host_with(seed: u64, messages: usize) -> (Wire, OwnedNet) {
    let mut wire = Wire {
        rx: VecDeque::new(),
        wrote: Vec::new(),
        refused: Vec::new(),
        room: usize::MAX,
        frame: Vec::new(),
    };
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress(OWN_MAC)),
        super::secrets_of(seed, 1),
    )
    .tcp_capacity(1)
    .udp_capacity(1)
    .icmp_messages(messages)
    .build(&mut wire, Time::ZERO)
    .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
        Cidr::new(Address::from(Ipv6Address::from(OWN6)), 64).unwrap(),
    ])
    .unwrap();
    // Duplicate address detection and the router solicitations are over.
    for second in 0..FIRST / 1000 {
        net.poll(Time::from_millis(second * 1000), &mut wire);
    }
    wire.wrote.clear();
    (wire, net)
}

/// The peer's echo request to the host.
fn echo_request(family: Family) -> Vec<u8> {
    if matches!(family, Family::V6) {
        let mut m = vec![128, 0, 0, 0, 0, 7, 0, 1];
        m.extend_from_slice(b"reached!");
        let c = checksum6(OWN6, 58, &m);
        m[2..4].copy_from_slice(&c);
        return packet6(OWN_MAC, OWN6, 58, 64, &m);
    }
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&36u16.to_be_bytes());
    p[8] = 64;
    p[9] = 1;
    p[12..16].copy_from_slice(&PEER);
    p[16..20].copy_from_slice(&OWN);
    let c = fold(sum(&p, 0));
    p[10..12].copy_from_slice(&c.to_be_bytes());
    let mut m = vec![8, 0, 0, 0, 0, 7, 0, 1];
    m.extend_from_slice(b"reached!");
    let c = fold(sum(&m, 0));
    m[2..4].copy_from_slice(&c.to_be_bytes());
    p.extend_from_slice(&m);
    ethernet(OWN_MAC, 0x0800, &p)
}

/// When the first fragment comes, in milliseconds.
const FIRST: u64 = 20_000;

const fn time_exceeded(family: Family) -> &'static str {
    match family {
        Family::V4 => "ICMP type 11 code 1 to [10, 0, 0, 2]",
        Family::V6 => "ICMPv6 type 3 code 1",
    }
}

const fn echo_reply(family: Family) -> &'static str {
    match family {
        Family::V4 => "ICMP type 0 code 0 to [10, 0, 0, 2]",
        Family::V6 => "ICMPv6 type 129 code 0",
    }
}

/// How the sending poll at the late time is made.
#[derive(Clone, Copy, Debug)]
enum Sending {
    Poll,
    PollEgress,
}

/// What one life showed.
#[derive(Debug)]
struct Shown {
    family: Family,
    /// The lengths the device refused in the sending poll at the late time.
    refused: Vec<usize>,
    /// What that poll wrote.
    wrote: Vec<String>,
    /// What the `poll_egress` after it wrote, at the same time, with the device lending room.
    wrote_next: Vec<String>,
}

impl Shown {
    /// The reassembly was ended in the sending poll at the late time: that poll wrote Time
    /// Exceeded, or owed it before the echo request that came after the poll, so that it goes
    /// before the echo reply (IP sends the ICMP messages it owes in the order it came to owe them).
    fn ended_in_poll(&self) -> bool {
        let place = |what: &str| self.wrote_next.iter().position(|f| f == what);
        self.wrote.iter().any(|f| f == time_exceeded(self.family))
            || matches!(
                (place(time_exceeded(self.family)), place(echo_reply(self.family))),
                (Some(told), Some(echo)) if told < echo
            )
    }

    fn told(&self) -> bool {
        self.wrote
            .iter()
            .chain(&self.wrote_next)
            .any(|f| f == time_exceeded(self.family))
    }
}

/// One life. The first fragment of a datagram comes at `FIRST` and no other. The peer's ARP
/// request or Neighbor Solicitation is read by `poll_ingress_single` one millisecond before the time `at`, which is `late`
/// milliseconds after the reassembly's deadline (`late < 0`: before it), so the link owes the
/// reply. The sending poll runs at `at` with a device that lends room for `room` frames and
/// refuses the next. Then, at the same time, the peer's echo request is read by
/// `poll_ingress_single`, which sends nothing, and a `poll_egress` with room follows.
fn life(family: Family, seed: u64, late: i64, sending: Sending, room: usize) -> Shown {
    let (mut wire, mut net) = host(seed);
    let timeout = net.reassembly_timeout().as_millis() as u64;
    let data: Vec<u8> = (0..40u8).map(|i| i ^ seed as u8).collect();
    let whole = udp(family, &data);

    wire.rx
        .push_back(first_fragment(family, 0x4000 | seed as u16, &whole[..24]));
    net.poll(Time::from_millis(FIRST), &mut wire);
    assert!(wire.wrote.is_empty(), "{:?}", names(&wire.wrote));

    let at = (FIRST + timeout).saturating_add_signed(late);
    wire.rx.push_back(match family {
        Family::V4 => arp_request(),
        Family::V6 => solicitation(),
    });
    let _ = net.poll_ingress_single(Time::from_millis(at - 1), &mut wire);
    assert!(wire.wrote.is_empty() && wire.refused.is_empty());

    wire.room = room;
    match sending {
        Sending::Poll => net.poll(Time::from_millis(at), &mut wire),
        Sending::PollEgress => net.poll_egress(Time::from_millis(at), &mut wire),
    };
    wire.room = usize::MAX;
    let refused = core::mem::take(&mut wire.refused);
    let wrote = names(&core::mem::take(&mut wire.wrote));

    wire.rx.push_back(echo_request(family));
    let _ = net.poll_ingress_single(Time::from_millis(at), &mut wire);
    assert!(wire.wrote.is_empty() && wire.refused.is_empty());
    net.poll_egress(Time::from_millis(at), &mut wire);
    Shown {
        family,
        refused,
        wrote,
        wrote_next: names(&wire.wrote),
    }
}

/// The observation works. Before the deadline no Time Exceeded goes. At or past it, a sending
/// poll with room writes it; and one in which the device lends room for the link's frame and
/// refuses IP's has ended the reassembly all the same, which shows as Time Exceeded before the
/// reply to the echo request that came after that poll.
#[test]
fn a_poll_with_room_ends_a_reassembly_at_its_deadline() {
    let mut rng = Rng(0x865);
    for case in 0..64u64 {
        let sending = [Sending::Poll, Sending::PollEgress][(case % 2) as usize];
        let family = [Family::V4, Family::V6][(case / 2 % 2) as usize];
        let early = life(
            family,
            case,
            -1 - rng.below(5000) as i64,
            sending,
            usize::MAX,
        );
        assert!(!early.told(), "case {case}: {early:?}");

        let late = if case < 4 { 0 } else { rng.below(5000) as i64 };
        let with_room = life(family, case, late, sending, usize::MAX);
        let ip_refused = life(family, case, late, sending, 1);
        if case < 4 {
            println!(
                "control case {case}: late {late} ms, {sending:?}, room for all: {with_room:?}"
            );
            println!(
                "control case {case}: late {late} ms, {sending:?}, room for one frame: {ip_refused:?}"
            );
        }
        assert!(with_room.refused.is_empty());
        assert!(
            with_room.wrote.iter().any(|f| f == time_exceeded(family)),
            "case {case}, late {late}: {with_room:?}"
        );
        assert_eq!(ip_refused.refused.len(), 1, "case {case}: {ip_refused:?}");
        assert_eq!(ip_refused.wrote.len(), 1, "case {case}: {ip_refused:?}");
        assert!(
            ip_refused.ended_in_poll(),
            "case {case}, late {late}: {ip_refused:?}"
        );
    }
    println!("controls: 64 lives each; all as said");
}

/// After a sending poll at `now`, no reassembly whose deadline came by `now` is open, and a
/// refused frame is no excuse. Here the device refuses the link's frame.
#[test]
fn a_reassembly_ends_at_its_deadline_when_the_device_refuses_the_links_frame() {
    let mut rng = Rng(0x865);
    let mut reached = 0;
    let mut open = Vec::new();
    for case in 0..64u64 {
        let sending = [Sending::Poll, Sending::PollEgress][(case % 2) as usize];
        let family = [Family::V4, Family::V6][(case / 2 % 2) as usize];
        let late = if case < 4 { 0 } else { rng.below(5000) as i64 };
        let shown = life(family, case, late, sending, 0);
        if case < 4 {
            println!("refused case {case}: late {late} ms, {sending:?}: {shown:?}");
        }
        if shown.refused.is_empty() {
            continue;
        }
        reached += 1;
        assert!(shown.wrote.is_empty(), "case {case}: {shown:?}");
        assert!(shown.told(), "case {case}: {shown:?}");
        if !shown.ended_in_poll() {
            open.push((case, late, sending));
        }
    }
    println!(
        "refused: {reached} of 64 lives had the device refuse the link's frame in a sending poll at or past a reassembly's deadline; in {} the reassembly was still open after that poll and ended in the next",
        open.len()
    );
    assert!(reached > 0);
    assert!(
        open.is_empty(),
        "a reassembly past its deadline stayed open through a sending poll in {} lives; the first (case, late ms, call): {:?}",
        open.len(),
        open[0]
    );
}

/// The fewest ICMP messages a network keeps, and what it keeps by default.
const PLACES: [usize; 2] = [4, 16];

/// The frame with which the peer asks for the host's link address.
fn lookup(family: Family) -> Vec<u8> {
    match family {
        Family::V4 => arp_request(),
        Family::V6 => solicitation(),
    }
}

/// How many Time Exceeded and how many Echo Replies are among `frames`.
fn errors_and_replies(family: Family, frames: &[Vec<u8>]) -> (usize, usize) {
    let sent = names(frames);
    let count = |what| sent.iter().filter(|f| *f == what).count();
    (count(time_exceeded(family)), count(echo_reply(family)))
}

/// The multicast group `last` of `family`.
fn group(family: Family, last: u8) -> Address {
    match family {
        Family::V4 => Address::V4([239, 1, 1, last]),
        Family::V6 => {
            let last = 0x100 + u16::from(last);
            Address::from(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 0, last))
        }
    }
}

/// Whether `frame` is a report of groups: an IGMP message, or an MLDv2 Report.
fn reports_groups(frame: &[u8]) -> bool {
    match frame[12..14] {
        [8, 0] => frame[23] == 2,
        [0x86, 0xdd] => frame[20] == 0 && frame[54] == 58 && frame[62] == 143,
        _ => false,
    }
}

/// An Echo Request that comes in the poll in which four reassemblies time out
/// is answered, and each of the four senders gets its Time Exceeded (RFC 1122
/// section 3.3.2, RFC 8200 section 4.5): no message takes the place of another.
#[test]
fn an_echo_and_four_reassembly_timeouts_all_get_replies() {
    for (family, places) in cases() {
        let (mut wire, mut net) = host_with(1, places);
        let whole = udp(family, &[1; 40]);
        for id in 1..=4 {
            wire.rx.push_back(first_fragment(family, id, &whole[..24]));
        }
        net.poll(Time::from_millis(FIRST), &mut wire);
        assert!(wire.wrote.is_empty());

        let deadline = FIRST + net.reassembly_timeout().as_millis() as u64;
        wire.rx.push_back(lookup(family));
        net.poll(Time::from_millis(deadline - 1), &mut wire);
        wire.wrote.clear();
        wire.rx.push_back(echo_request(family));
        net.poll(Time::from_millis(deadline), &mut wire);

        assert!(wire.refused.is_empty());
        let sent = errors_and_replies(family, &wire.wrote);
        assert_eq!(sent, (4, 1), "{family:?}, {places} places");
    }
}

/// Four reassemblies time out while every place for an ICMP message is taken
/// by a reply to a host whose link address is not known yet. Once it is, all
/// of them go: no Time Exceeded is lost (RFC 1122 section 3.3.2: "an ICMP
/// Time Exceeded message sent to the source host (if fragment zero has been
/// received)").
#[test]
fn reassembly_timeouts_with_every_place_taken_wait_for_room() {
    for (family, places) in cases() {
        let (mut wire, mut net) = host_with(1, places);
        let whole = udp(family, &[1; 40]);
        for id in 1..=4 {
            wire.rx.push_back(first_fragment(family, id, &whole[..24]));
        }
        net.poll(Time::from_millis(FIRST), &mut wire);

        let deadline = FIRST + net.reassembly_timeout().as_millis() as u64;
        for _ in 0..places {
            wire.rx.push_back(echo_request(family));
        }
        for ms in [deadline - 1, deadline] {
            net.poll(Time::from_millis(ms), &mut wire);
            let sent = errors_and_replies(family, &wire.wrote);
            assert_eq!(sent, (0, 0), "control: the replies wait");
        }
        wire.rx.push_back(lookup(family));
        net.poll(Time::from_millis(deadline + 1), &mut wire);

        assert!(wire.refused.is_empty());
        let sent = errors_and_replies(family, &wire.wrote);
        assert_eq!(sent, (4, places), "{family:?}, {places} places");
    }
}

/// An Echo Request that comes right after the program joined every group it
/// may be in, of both families, is answered, and the reports of all go out
/// (RFC 2236 section 3, RFC 3810 section 6.1). So do the reports when it then
/// leaves them all and joins as many others.
#[test]
fn an_echo_and_the_reports_of_every_group_all_go_out() {
    for (family, places) in cases() {
        let (mut wire, mut net) = host_with(1, places);
        wire.rx.push_back(lookup(family));
        net.poll(Time::from_millis(FIRST), &mut wire);
        wire.wrote.clear();

        let groups = |from: u8| {
            let both = [Family::V4, Family::V6].into_iter();
            both.flat_map(move |family| (from..from + 8).map(move |last| group(family, last)))
        };
        for addr in groups(1) {
            net.join_multicast_group(addr).unwrap();
        }
        wire.rx.push_back(echo_request(family));
        net.poll(Time::from_millis(FIRST + 1), &mut wire);
        assert!(wire.refused.is_empty());
        let reports = wire.wrote.iter().filter(|f| reports_groups(f)).count();
        let (_, replies) = errors_and_replies(family, &wire.wrote);
        assert_eq!((reports, replies), (16, 1), "{family:?}, {places} places");
        wire.wrote.clear();

        for addr in groups(1) {
            net.leave_multicast_group(addr).unwrap();
        }
        for addr in groups(9) {
            net.join_multicast_group(addr).unwrap();
        }
        wire.rx.push_back(echo_request(family));
        net.poll(Time::from_millis(FIRST + 2), &mut wire);
        assert!(wire.refused.is_empty());
        let reports = wire.wrote.iter().filter(|f| reports_groups(f)).count();
        let (_, replies) = errors_and_replies(family, &wire.wrote);
        assert_eq!((reports, replies), (32, 1), "{family:?}, {places} places");
    }
}

/// A report goes out while every place for an ICMP message is taken by a
/// reply to a host that does not answer the lookup.
#[test]
fn a_report_does_not_wait_for_a_silent_host() {
    for (family, places) in cases() {
        let (mut wire, mut net) = host_with(1, places);
        for _ in 0..places {
            wire.rx.push_back(echo_request(family));
        }
        net.poll(Time::from_millis(FIRST), &mut wire);
        net.join_multicast_group(group(family, 1)).unwrap();
        net.poll(Time::from_millis(FIRST + 1), &mut wire);

        assert!(wire.refused.is_empty());
        let (_, replies) = errors_and_replies(family, &wire.wrote);
        assert_eq!(replies, 0, "control: the replies wait");
        let reports = wire.wrote.iter().filter(|f| reports_groups(f)).count();
        assert_eq!(reports, 1, "{family:?}, {places} places");
    }
}

/// The peer's Echo Request, sent as from 10.0.0.9.
fn echo_from_silent() -> Vec<u8> {
    let mut frame = echo_request(Family::V4);
    frame[29] = SILENT[3];
    frame[24..26].fill(0);
    let c = fold(sum(&frame[14..34], 0));
    frame[24..26].copy_from_slice(&c.to_be_bytes());
    frame
}

/// The frame of the peer's ICMPv6 message `message`, whose checksum is still zero.
fn icmp6(mut message: Vec<u8>) -> Vec<u8> {
    let c = checksum6(OWN6, 58, &message);
    message[2..4].copy_from_slice(&c);
    packet6(OWN_MAC, OWN6, 58, 64, &message)
}

/// The host's own error about a datagram to a closed port of its own reaches the socket (RFC 1122
/// section 4.1.3.1), though two Time Exceeded wait beyond the places for replies and errors. One
/// reply before them can never go, for its host does not answer lookups; the one behind it, or
/// the one after that, may have become too long for its path. The device takes every frame, or one
/// frame and then every one.
#[test]
fn an_error_inside_is_told_with_every_place_taken() {
    for (room, shorter, long_last) in [
        (1, true, false),
        (1, true, true),
        (1, false, false),
        (usize::MAX, true, false),
        (usize::MAX, false, false),
    ] {
        let (mut wire, mut net) = host_with(1, 4);
        let socket = net
            .bind_udp(PORT, UdpBuffers::new(), UdpOptions::new())
            .unwrap();
        let deadline = FIRST + net.reassembly_timeout().as_millis() as u64;
        let late = Time::from_millis(deadline);
        for id in [1, 2] {
            let part = &udp(Family::V4, &[1; 40])[..24];
            wire.rx.push_back(first_fragment(Family::V4, id, part));
        }
        net.poll(Time::from_millis(FIRST), &mut wire);

        let silent = (Address::V4(SILENT), 7);
        net.udp_mut(&socket).send_to(b"lost", silent).unwrap();
        let mut ms = deadline - 4000;
        while net.udp_mut(&socket).take_error().unwrap().is_none() {
            assert!(ms < deadline, "the lookup of 10.0.0.9 ends");
            net.poll(Time::from_millis(ms), &mut wire);
            ms += 100;
        }

        // The peer is known, and has a datagram of the host's.
        let now = Time::from_millis(ms);
        wire.rx.extend([arp_request(), solicitation()]);
        net.poll(now, &mut wire);
        let peer = (Address::from(Ipv6Address::from(PEER6)), 7);
        net.udp_mut(&socket).send_to(&[7; 1400], peer).unwrap();
        net.poll(now, &mut wire);
        let sent = wire.wrote.pop().expect("the datagram goes");
        wire.wrote.clear();

        // The device takes nothing while four Echo Requests come and the reassemblies end.
        wire.room = 0;
        let long = [&[128, 0, 0, 0, 0, 7, 0, 1][..], &[1; 1392]].concat();
        let mut behind = [icmp6(long), echo_request(Family::V4)];
        if long_last {
            behind.reverse();
        }
        wire.rx
            .extend([echo_request(Family::V4), echo_from_silent()]);
        wire.rx.extend(behind);
        net.poll(now, &mut wire);
        net.poll(late, &mut wire);
        if shorter {
            let too_big = [&[2, 0, 0, 0, 0, 0, 5, 0][..], &sent[14..14 + 1232]].concat();
            wire.rx.push_back(icmp6(too_big));
            net.poll(late, &mut wire);
        }
        let _ = net.udp_mut(&socket).take_error();

        let closed = (Address::V4(OWN), 7);
        net.udp_mut(&socket).send_to(b"closed", closed).unwrap();
        for frames in [room, usize::MAX] {
            wire.room = frames;
            net.poll(late, &mut wire);
        }
        let error = net.udp_mut(&socket).take_error().unwrap();
        assert!(
            matches!(error, Some(UdpError::Icmp(m)) if (m.kind, m.code) == (3, 3)),
            "room for {room}, shorter path {shorter}, long last {long_last}: {error:?}"
        );

        let (errors, replies) = errors_and_replies(Family::V4, &wire.wrote);
        let (_, long_replies) = errors_and_replies(Family::V6, &wire.wrote);
        assert_eq!(
            (errors, replies, long_replies),
            (2, 2, usize::from(!shorter))
        );
    }
}

/// The device takes no frame in the poll in which a lookup ends without an answer, and replies
/// that can go have every place. The socket whose datagram waited for that lookup gets its error
/// at the latest in the first poll in which the device takes frames, and `poll_at` asks for that
/// poll at once. It gets it in the poll before if the transports have the turn there, as after a
/// frame of the link or IP.
#[test]
fn a_failed_lookup_is_told_once_the_device_takes_frames_again() {
    for transport_last in [true, false] {
        let (mut wire, mut net) = host_with(1, 4);
        let socket = net
            .bind_udp(PORT, UdpBuffers::new(), UdpOptions::new())
            .unwrap();
        let deadline = FIRST + net.reassembly_timeout().as_millis() as u64;
        let part = &udp(Family::V4, &[1; 40])[..24];
        wire.rx.push_back(first_fragment(Family::V4, 1, part));
        net.poll(Time::from_millis(FIRST), &mut wire);

        let silent = (Address::V4(SILENT), 7);
        net.udp_mut(&socket).send_to(b"lost", silent).unwrap();
        wire.rx.extend([arp_request(), echo_from_silent()]);
        for before in [3400, 2300, 1200] {
            net.poll(Time::from_millis(deadline - before), &mut wire);
        }
        wire.wrote.clear();

        if transport_last {
            let other = net
                .bind_udp(PORT + 1, UdpBuffers::new(), UdpOptions::new())
                .unwrap();
            net.udp_mut(&other)
                .send_to(b"last", (Address::V4(PEER), 7))
                .unwrap();
            net.poll(Time::from_millis(deadline - 1200), &mut wire);
            assert_eq!(wire.wrote.len(), 1);
        }

        // The reply to 10.0.0.9 has three more behind it, and then a Time Exceeded.
        wire.wrote.clear();
        wire.room = 0;
        wire.rx.extend([(); 3].map(|()| echo_request(Family::V4)));
        net.poll(Time::from_millis(deadline - 300), &mut wire);
        assert_eq!(net.udp_mut(&socket).take_error().unwrap(), None);
        let late = Time::from_millis(deadline);
        net.poll(late, &mut wire);
        let early = net.udp_mut(&socket).take_error().unwrap();
        assert_eq!(early.is_none(), transport_last, "control: the error waits");
        assert_eq!(net.poll_at(late), Some(late));

        wire.room = usize::MAX;
        net.poll(late, &mut wire);
        let error = net.udp_mut(&socket).take_error().unwrap();
        assert!(early.or(error).is_some(), "the error is lost");
        let sent = errors_and_replies(Family::V4, &wire.wrote);
        assert_eq!(sent, (1, 3));
    }
}

fn cases() -> impl Iterator<Item = (Family, usize)> {
    let families = [Family::V4, Family::V6].into_iter();
    families.flat_map(|family| PLACES.map(|places| (family, places)))
}

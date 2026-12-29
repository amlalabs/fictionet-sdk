//! A reassembly past its deadline ends in every poll that sends (RFC 1122
//! 3.3.2, RFC 8200 4.5), also when the device lends no room for the link's
//! own frame and the poll sends nothing. Through public calls alone.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net, OwnedNet};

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
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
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
        Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048)
            .udp_sockets(1)
            .udp_datagrams(4)
            .udp_queue_bytes(4096),
    )
    .build(&mut wire, Instant::ZERO)
    .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
        Cidr::new(Address::from(Ipv6Address::from(OWN6)), 64).unwrap(),
    ])
    .unwrap();
    // Duplicate address detection and the router solicitations are over.
    for second in 0..FIRST / 1000 {
        net.poll(Instant::from_millis(second * 1000), &mut wire);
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
const FIRST: i64 = 20_000;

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
    let timeout = net.reassembly_timeout().total_millis() as i64;
    let data: Vec<u8> = (0..40u8).map(|i| i ^ seed as u8).collect();
    let whole = udp(family, &data);

    wire.rx
        .push_back(first_fragment(family, 0x4000 | seed as u16, &whole[..24]));
    net.poll(Instant::from_millis(FIRST), &mut wire);
    assert!(wire.wrote.is_empty(), "{:?}", names(&wire.wrote));

    let at = FIRST + timeout + late;
    wire.rx.push_back(match family {
        Family::V4 => arp_request(),
        Family::V6 => solicitation(),
    });
    let _ = net.poll_ingress_single(Instant::from_millis(at - 1), &mut wire);
    assert!(wire.wrote.is_empty() && wire.refused.is_empty());

    wire.room = room;
    match sending {
        Sending::Poll => net.poll(Instant::from_millis(at), &mut wire),
        Sending::PollEgress => net.poll_egress(Instant::from_millis(at), &mut wire),
    };
    wire.room = usize::MAX;
    let refused = core::mem::take(&mut wire.refused);
    let wrote = names(&core::mem::take(&mut wire.wrote));

    wire.rx.push_back(echo_request(family));
    let _ = net.poll_ingress_single(Instant::from_millis(at), &mut wire);
    assert!(wire.wrote.is_empty() && wire.refused.is_empty());
    net.poll_egress(Instant::from_millis(at), &mut wire);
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

/// An Echo Request that comes in the poll in which four reassemblies time out
/// is answered, and each of the four senders gets its Time Exceeded (RFC 1122
/// section 3.3.2, RFC 8200 section 4.5): no message takes the place of another.
#[test]
fn an_echo_and_four_reassembly_timeouts_all_get_replies() {
    let mut seen = Vec::new();
    for family in [Family::V4, Family::V6] {
        let (mut wire, mut net) = host(1);
        let whole = udp(family, &[1; 40]);
        for id in 1..=4 {
            wire.rx.push_back(first_fragment(family, id, &whole[..24]));
        }
        net.poll(Instant::from_millis(FIRST), &mut wire);
        assert!(wire.wrote.is_empty());

        let deadline = FIRST + net.reassembly_timeout().total_millis() as i64;
        wire.rx.push_back(match family {
            Family::V4 => arp_request(),
            Family::V6 => solicitation(),
        });
        net.poll(Instant::from_millis(deadline - 1), &mut wire);
        wire.wrote.clear();
        wire.rx.push_back(echo_request(family));
        net.poll(Instant::from_millis(deadline), &mut wire);

        assert!(wire.refused.is_empty());
        let sent = names(&wire.wrote);
        seen.push((
            sent.iter().filter(|f| *f == time_exceeded(family)).count(),
            sent.iter().filter(|f| *f == echo_reply(family)).count(),
        ));
    }
    assert_eq!(seen, [(4, 1), (4, 1)], "IPv4 and IPv6 (errors, replies)");
}

/// An Echo Request that comes right after the program joined four groups is
/// answered, and the four membership reports go out.
#[test]
fn an_echo_and_four_membership_reports_all_go_out() {
    let mut seen = Vec::new();
    for family in [Family::V4, Family::V6] {
        let (mut wire, mut net) = host(1);
        wire.rx.push_back(match family {
            Family::V4 => arp_request(),
            Family::V6 => solicitation(),
        });
        net.poll(Instant::from_millis(FIRST), &mut wire);
        wire.wrote.clear();

        for last in 1..=4u8 {
            let group = match family {
                Family::V4 => Address::V4([239, 1, 1, last]),
                Family::V6 => Address::from(Ipv6Address::new(
                    0xff02,
                    0,
                    0,
                    0,
                    0,
                    0,
                    0,
                    0x100 + u16::from(last),
                )),
            };
            net.join_multicast_group(group).unwrap();
        }
        wire.rx.push_back(echo_request(family));
        net.poll(Instant::from_millis(FIRST + 1), &mut wire);

        assert!(wire.refused.is_empty());
        let reports = wire
            .wrote
            .iter()
            .filter(|f| match family {
                Family::V4 => f[12..14] == [8, 0] && f[23] == 2,
                Family::V6 => {
                    f[12..14] == [0x86, 0xdd] && f[20] == 0 && f[54] == 58 && f[62] == 143
                }
            })
            .count();
        let replies = names(&wire.wrote)
            .iter()
            .filter(|f| *f == echo_reply(family))
            .count();
        seen.push((reports, replies));
    }
    assert_eq!(seen, [(4, 1), (4, 1)], "IPv4 and IPv6 (reports, replies)");
}

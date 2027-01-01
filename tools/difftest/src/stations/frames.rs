//! The frames of the other stations.

use std::net::{IpAddr, Ipv6Addr};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

use super::plan::HOST_V6;
use crate::dst::frames::{self, Ip4, Seg};
use crate::wire::{self, Packet, Transport, flag, sum};

/// The octets of an Echo Request that each fragment has.
const PIECE: usize = 24;
/// The number of the asker's Echo Request, which no item has.
pub(super) const ASKED: usize = 0xffff;
/// The number of the unfinished one.
pub(super) const UNFINISHED: usize = 0xfffe;
const ALL_NODES: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 1);

/// The address of station `n`.
pub(super) fn station(v6: bool, n: u8) -> IpAddr {
    if v6 {
        Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 1, n.into()).into()
    } else {
        [10, 0, 0, n].into()
    }
}

/// The address of stranger `n`: on the link, and it answers nothing.
fn stranger(v6: bool, n: u16) -> IpAddr {
    if v6 {
        Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 2, n).into()
    } else {
        [10, 0, 0, 100 + (n % 150) as u8].into()
    }
}

/// The Ethernet address of the station at `address`.
const fn mac(address: IpAddr) -> [u8; 6] {
    let [.., a, b] = match address {
        IpAddr::V4(a) => a.to_ipv6_mapped().octets(),
        IpAddr::V6(a) => a.octets(),
    };
    [2, 0, 0, 0xd, a, b]
}

/// The host's address of the family of `other`.
pub(super) fn host(other: IpAddr) -> IpAddr {
    if other.is_ipv6() {
        HOST_V6.into()
    } else {
        GUEST_V4.into()
    }
}

/// A message of Neighbor Discovery from `src`, to `dst` or to all nodes.
fn discovery(src: IpAddr, dst: Option<IpAddr>, kind: u8, rest: u32, data: &[u8]) -> Vec<u8> {
    let to = dst.unwrap_or(IpAddr::V6(ALL_NODES));
    let message = frames::icmp(src, to, (kind, 0), rest, data);
    let mut packet = frames::ip_packet(src, to, 58, &message, Ip4::default());
    packet[7] = 255;
    let to = if dst.is_some() {
        GUEST_MAC
    } else {
        [0x33, 0x33, 0, 0, 0, 1]
    };
    frames::ethernet(mac(src), to, &packet)
}

/// A Router Advertisement (RFC 4861 4.2) of a router that is no default router.
pub(super) fn advertisement(hop_limit: u8, retrans_ms: u32) -> Vec<u8> {
    let router = Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 0xfe).into();
    let rest = u32::from(hop_limit) << 24;
    // No Reachable Time.
    let data = u64::from(retrans_ms).to_be_bytes();
    discovery(router, None, 134, rest, &data)
}

/// The Neighbor Advertisement with the address `of` and the flags `flags`.
fn neighbor(of: Ipv6Addr, to: Option<IpAddr>, flags: u32) -> Vec<u8> {
    let mut data = of.octets().to_vec();
    data.extend([2, 1]);
    data.extend(mac(of.into()));
    discovery(of.into(), to, 136, flags, &data)
}

/// Another station has the address that the host tests (RFC 4862 5.4.4).
pub(super) fn claim() -> Vec<u8> {
    neighbor(HOST_V6, None, 0x2000_0000)
}

/// The answer of the station at `address` to the host's address `to`.
pub(super) fn answer(address: IpAddr, to: IpAddr) -> Vec<u8> {
    match address {
        IpAddr::V4(a) => wire::build_arp_reply(mac(address), a.octets(), GUEST_MAC, GUEST_V4),
        IpAddr::V6(a) => neighbor(a, Some(to), 0x6000_0000),
    }
}

/// The station that asks for the host's IPv6 address after the test.
pub(super) fn asker() -> IpAddr {
    station(true, 9)
}

/// Its question, and its Echo Request right after, which has the number
/// [`ASKED`].
pub(super) fn question() -> [Vec<u8>; 2] {
    let from = asker();
    let mut data = HOST_V6.octets().to_vec();
    data.extend([1, 1]);
    data.extend(mac(from));
    let question = discovery(from, Some(HOST_V6.into()), 135, 0, &data);
    let mut request = ping(from, ASKED, &[0]);
    [question, request.remove(0)]
}

/// The Echo Request of item `at`, with one fragment for each codepoint of `marks`.
pub(super) fn ping(from: IpAddr, at: usize, marks: &[u8]) -> Vec<Vec<u8>> {
    let (v6, to) = (from.is_ipv6(), host(from));
    let kind = if v6 { 128 } else { 8 };
    let data = vec![at as u8; PIECE * marks.len() - 8];
    let message = frames::icmp(from, to, (kind, 0), at as u32, &data);
    let protocol = if v6 { 58 } else { 1 };
    let packets = if marks.len() == 1 {
        vec![frames::ip_packet(
            from,
            to,
            protocol,
            &message,
            Ip4::default(),
        )]
    } else {
        let pieces = frames::cut(&message, PIECE);
        frames::fragments(from, to, protocol, (0x5000 + at as u32) & 0xffff, &pieces)
    };
    (packets.into_iter().zip(marks))
        .map(|(mut packet, mark)| {
            set_ecn(&mut packet, *mark);
            frames::ethernet(mac(from), GUEST_MAC, &packet)
        })
        .collect()
}

/// Gives an IP packet without one the ECN codepoint `mark`.
fn set_ecn(packet: &mut [u8], mark: u8) {
    if packet[0] >> 4 == 6 {
        packet[1] |= mark << 4;
        return;
    }
    packet[1] |= mark;
    packet[10..12].fill(0);
    let check = !(sum(0, &packet[..20]) as u16);
    packet[10..12].copy_from_slice(&check.to_be_bytes());
}

/// The SYN of stranger `n` to `port`.
pub(super) fn syn(v6: bool, n: u16, port: u16) -> Vec<u8> {
    let from = stranger(v6, n);
    let segment = Seg {
        sport: 1024 + n,
        dport: port,
        seq: u32::from(n) << 16,
        flags: flag::SYN,
        window: 65_535,
        ..Seg::default()
    };
    let segment = frames::tcp(from, host(from), &segment);
    let packet = frames::ip_packet(from, host(from), 6, &segment, Ip4::default());
    frames::ethernet(mac(from), GUEST_MAC, &packet)
}

/// The address that `frame` asks for, by ARP or Neighbor Discovery, and the one
/// it comes from.
pub(super) fn asked(frame: &[u8]) -> Option<(IpAddr, IpAddr)> {
    match wire::parse(frame)?.packet {
        Packet::Arp {
            op: 1,
            sender,
            target,
        } => Some((target, sender)),
        Packet::Ip(ip) => match ip.transport {
            Transport::Icmp {
                kind: 135, body, ..
            } if ip.src.is_ipv6() => {
                let target = <[u8; 16]>::try_from(body.get(4..20)?).ok()?;
                Some((target.into(), ip.src))
            }
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_frame_has_its_checksums_right() {
        let marks = [1, 3, 1];
        for v6 in [false, true] {
            let from = station(v6, 20);
            let mut all = ping(from, 3, &[2]);
            all.extend([syn(v6, 7, 80), answer(from, host(from))]);
            if v6 {
                all.extend([advertisement(9, 250), claim()]);
                all.extend(question());
            }
            for frame in all {
                match wire::parse(&frame).expect("a frame").packet {
                    Packet::Ip(ip) => {
                        assert!(ip.header_ok);
                        let message = match &ip.transport {
                            Transport::Icmp { checksum_ok, .. } => *checksum_ok,
                            Transport::Tcp(t) => t.checksum_ok,
                            _ => false,
                        };
                        assert!(message, "{frame:02x?}");
                    }
                    packet => assert!(matches!(packet, Packet::Arp { op: 2, .. })),
                }
            }
            let pieces = ping(from, 3, &marks);
            assert_eq!(
                pieces.iter().map(|f| wire::ecn(f)).collect::<Vec<_>>(),
                marks
            );
        }
    }

    #[test]
    fn a_question_for_an_address_is_read() {
        let from = asker();
        assert_eq!(asked(&question()[0]), Some((HOST_V6.into(), from)));
        assert_eq!(asked(&answer(from, host(from))), None);
    }
}

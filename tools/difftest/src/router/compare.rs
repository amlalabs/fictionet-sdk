//! What two routers sent for the same packets, side by side.

use std::fmt::Write as _;
use std::net::{Ipv4Addr, Ipv6Addr};

use super::hosts::talk;
use super::machine::{STATIONS, Sent};
use super::packets::check4;

/// The frame without what no two routers share: the padding, and in the
/// router's own messages the Identification of IPv4 and the Flow Label of IPv6,
/// which Linux draws (RFC 6437 section 3).
fn plain(frame: &[u8]) -> Vec<u8> {
    let mut frame = frame.to_vec();
    let Some(kind) = frame.get(12..14) else {
        return frame;
    };
    let len = match kind {
        [8, 0] if frame.len() >= 34 => usize::from(frame[16]) << 8 | usize::from(frame[17]),
        [0x86, 0xdd] if frame.len() >= 54 => {
            40 + (usize::from(frame[18]) << 8 | usize::from(frame[19]))
        }
        _ => return frame,
    };
    frame.truncate(14 + len);
    if frame[12] == 8 && frame.len() >= 34 && is_routers(&frame) {
        frame[18..20].fill(0);
        check4(&mut frame[14..]);
    }
    if frame[12] == 0x86 && is_routers6(&frame) {
        frame[15] &= 0xf0;
        frame[16..18].fill(0);
    }
    frame
}

/// Whether the IPv4 packet in `frame` is an ICMP message from an address of
/// the router.
fn is_routers(frame: &[u8]) -> bool {
    frame[23] == 1 && (frame[26..30] == [10, 0, 0, 2] || frame[26..30] == [10, 1, 0, 2])
}

/// Whether the IPv6 packet in `frame` is an `ICMPv6` message from an address of
/// the router.
fn is_routers6(frame: &[u8]) -> bool {
    frame[20] == 58 && (frame[37] == 2 || frame[33..35] == [0xff, 0xfe])
}

/// A frame with its port, as compared.
pub type Seen = (usize, Vec<u8>);

/// All of `sent` but how the router finds its neighbors, in an order that is
/// the same for both routers.
pub fn seen(sent: &[Sent]) -> Vec<Seen> {
    let packets = sent.iter().filter(|sent| talk(&sent.frame).is_none());
    let mut all: Vec<Seen> = packets
        .map(|sent| (sent.port, plain(&sent.frame)))
        .collect();
    all.sort();
    all
}

/// What kind of packet the router made of `given`: the same words for packets
/// that differ in their addresses alone.
pub fn kind(given: &[u8], (port, frame): &Seen) -> String {
    let mut words = format!("p{port} ");
    let Some(kind) = frame.get(12..14) else {
        return words + "a short frame";
    };
    let p = &frame[14..];
    let (own, message) = match kind {
        [8, 0] if p.len() >= 20 => {
            let header = usize::from(p[0] & 15) * 4;
            (is_routers(frame) && p.len() >= header + 8, header)
        }
        [0x86, 0xdd] if p.len() >= 40 => (p.len() >= 48 && is_routers6(frame), 40),
        _ => return words + "another protocol",
    };
    if own {
        let m = &p[message..];
        let _ = write!(words, "icmp {}/{}", m[0], m[1]);
        let _ = write!(words, " {:02x?} len {}", &m[4..8], p.len());
    } else if frame.len() == given.len() {
        let differs: Vec<usize> = (14..frame.len())
            .filter(|&at| frame[at] != given[at])
            .collect();
        let _ = write!(words, "sent on, changed at {:?}", shift(&differs));
    } else {
        let _ = write!(words, "sent on in part, {} octets", p.len());
    }
    words
}

/// Offsets in the packet, of offsets in the frame.
fn shift(at: &[usize]) -> Vec<usize> {
    at.iter().map(|at| at - 14).collect()
}

fn digits(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut all, b| {
        let _ = write!(all, "{b:02x}");
        all
    })
}

/// A frame in words, and in hexadecimal digits.
pub fn text(frame: &[u8]) -> String {
    let mut words = String::new();
    if frame.len() < 14 {
        return digits(frame);
    }
    let to: [u8; 6] = frame[..6].try_into().expect("six octets");
    if !STATIONS.contains(&to) {
        let _ = write!(words, "to {} ", digits(&to));
    }
    let p = &frame[14..];
    match frame[12..14] {
        [8, 0] if p.len() >= 20 => {
            let at = |at: usize| Ipv4Addr::new(p[at], p[at + 1], p[at + 2], p[at + 3]);
            let _ = write!(
                words,
                "{} > {} ttl {} proto {} len {} frag {:02x}{:02x} ihl {}",
                at(12),
                at(16),
                p[8],
                p[9],
                u16::from_be_bytes([p[2], p[3]]),
                p[6],
                p[7],
                p[0] & 15
            );
        }
        [0x86, 0xdd] if p.len() >= 40 => {
            let at = |at: usize| {
                let octets: [u8; 16] = p[at..at + 16].try_into().expect("sixteen octets");
                Ipv6Addr::from(octets)
            };
            let _ = write!(
                words,
                "{} > {} hops {} next {} len {}",
                at(8),
                at(24),
                p[7],
                p[6],
                u16::from_be_bytes([p[4], p[5]])
            );
        }
        _ => {
            let _ = write!(words, "type {:02x}{:02x}", frame[12], frame[13]);
        }
    }
    let _ = write!(words, "  {}", digits(&p[..p.len().min(120)]));
    words
}

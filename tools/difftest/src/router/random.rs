//! Packets drawn at random: most are right, many are odd, some damaged.

use super::hosts::{host4, host6, station};
use super::machine::STATIONS;
use super::packets::{DF, MF, V4, V6, check4, frame};
use crate::dst::plan::Rng;

/// Addresses that no packet on a link should have.
const ODD4: [[u8; 4]; 10] = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [127, 0, 0, 1],
    [224, 0, 0, 1],
    [239, 1, 1, 1],
    [240, 0, 0, 1],
    [255, 255, 255, 255],
    [169, 254, 1, 1],
    [10, 0, 0, 255],
    [10, 1, 0, 255],
];

fn odd6(rng: &mut Rng) -> [u8; 16] {
    let mut ip = [0; 16];
    let head: &[u8] = rng.pick(&[
        &[][..],
        &[0xfe, 0x80],
        &[0xff, 1],
        &[0xff, 2],
        &[0xff, 5],
        &[0xff, 0x0e],
        &[0x20, 1, 0x0d, 0xb8],
        &[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 10, 1, 0],
    ]);
    ip[..head.len()].copy_from_slice(head);
    ip[15] = rng.pick(&[0, 1, 2, 9]);
    ip
}

/// An address on or behind the link `port`, or one no route leads to.
fn address4(rng: &mut Rng, port: usize) -> [u8; 4] {
    let at = rng.range(3, 12) as u8;
    match rng.weighted(&[70, 8, 8, 4, 10]) {
        0 => host4(port, at),
        1 => [10, 2, 0, at],
        2 => [10, 3, 0, at],
        3 => [192, 0, 2, at],
        _ => rng.pick(&ODD4),
    }
}

fn address6(rng: &mut Rng, port: usize) -> [u8; 16] {
    let at = rng.range(3, 12) as u8;
    match rng.weighted(&[70, 8, 8, 4, 10]) {
        0 => host6(port, at),
        1 => host6(2, at),
        2 => host6(3, at),
        3 => host6(9, at),
        _ => odd6(rng),
    }
}

/// How many octets of data a packet has.
fn length(rng: &mut Rng) -> usize {
    let most = match rng.weighted(&[60, 20, 20]) {
        0 => 64,
        1 => 1240,
        _ => 1452,
    };
    rng.range(if most > 1240 { 1200 } else { 0 }, most) as usize
}

fn options(rng: &mut Rng) -> Vec<u8> {
    let mut all = Vec::new();
    while all.len() < 40 && rng.chance(70) {
        let kind = rng.pick(&[0, 1, 7, 68, 130, 131, 136, 137, 148, 0x9e]);
        if kind < 2 {
            all.push(kind);
            continue;
        }
        let len = match kind {
            7 | 131 | 137 => 3 + 4 * rng.range(1, 3) as usize,
            68 => 4 + 4 * rng.range(1, 4) as usize,
            130 => 11,
            _ => 4,
        };
        let mut option = vec![0; len];
        option[0] = kind;
        option[1] = len as u8;
        let least = if kind == 68 { 5 } else { 4 };
        option[2] = least + 4 * rng.range(0, (len as u64 - 3) / 4) as u8;
        for hop in option[3..].chunks_mut(4) {
            let port = rng.range(0, 1) as usize;
            let ip = if rng.chance(50) {
                [10, port as u8, 0, 2]
            } else {
                address4(rng, port)
            };
            hop.copy_from_slice(&ip[..hop.len()]);
        }
        if kind == 68 {
            option[3] = rng.pick(&[0, 1, 3, 2]) | rng.pick(&[0, 0, 0x10, 0xf0]);
        }
        if rng.chance(8) {
            let at = rng.range(1, len as u64 - 1) as usize;
            option[at] = rng.next() as u8;
        }
        all.extend(option);
    }
    all.truncate(40);
    all
}

fn ipv4(rng: &mut Rng, port: usize) -> Vec<u8> {
    let from = address4(rng, port);
    let other = if rng.chance(90) { 1 - port } else { port };
    let is_echo = rng.chance(15);
    let to = if is_echo && rng.chance(60) {
        [10, rng.range(0, 1) as u8, 0, 2]
    } else {
        address4(rng, other)
    };
    let len = length(rng);
    let mut p = if is_echo {
        V4::echo(from, to, len)
    } else {
        V4::udp(from, to, len)
    };
    p.id = rng.next() as u16;
    p.ttl = rng.pick(&[64, 64, 64, 255, 2, 1, 0]);
    if rng.chance(20) {
        p.tos = rng.next() as u8;
    }
    p.flags = rng.pick(&[
        0,
        0,
        0,
        DF,
        DF,
        MF,
        MF | 0xb9,
        0xb9,
        0x8000,
        DF | MF,
        0x1fff,
    ]);
    if p.flags & MF != 0 {
        p.payload.truncate(p.payload.len() / 8 * 8);
    }
    if !is_echo && rng.chance(15) {
        p.protocol = rng.pick(&[1, 6, 47, 200]);
        if p.protocol == 1 {
            // An ICMP message of any type.
            p.payload[0] = rng.pick(&[0, 3, 4, 5, 8, 11, 12, 13, 17, 42]);
        }
    }
    if rng.chance(25) {
        p.options = options(rng);
    }
    p.octets()
}

fn extension(rng: &mut Rng) -> (u8, Vec<u8>) {
    let kind = rng.pick(&[0, 0, 43, 44, 60, 60]);
    let rest = match kind {
        43 => {
            let mut rest = vec![
                2,
                rng.pick(&[0, 2, 3, 4]),
                rng.range(0, 1) as u8,
                0,
                0,
                0,
                0,
            ];
            rest.extend(host6(1, 9));
            rest
        }
        44 => {
            let place = rng.pick(&[0u16, 1, 185 << 3, (185 << 3) | 1]).to_be_bytes();
            vec![0, place[0], place[1], 0, 0, 0, rng.next() as u8]
        }
        _ => {
            let option = rng.pick(&[1, 5, 0x1e, 0x5e, 0x9e, 0xde, 0xc2]);
            let data = if option == 5 { 2 } else { 4 };
            let mut rest = vec![0, option, data, 0, 0, 0, 0];
            if option == 5 {
                rest[5] = 1;
            }
            rest
        }
    };
    (kind, rest)
}

fn ipv6(rng: &mut Rng, port: usize) -> Vec<u8> {
    let from = address6(rng, port);
    let other = if rng.chance(90) { 1 - port } else { port };
    let is_echo = rng.chance(15);
    let to = if is_echo && rng.chance(60) {
        host6(rng.range(0, 1) as usize, 2)
    } else {
        address6(rng, other)
    };
    let len = length(rng).min(1452);
    let mut p = if is_echo {
        V6::echo(from, to, len)
    } else if rng.chance(10) {
        let kind = rng.pick(&[1, 2, 3, 4, 100, 129, 200]);
        V6::icmp(
            from,
            to,
            [&[kind, 0, 0, 0, 0, 0, 0, 0][..], &vec![0; len]].concat(),
        )
    } else {
        V6::udp(from, to, len)
    };
    p.hops = rng.pick(&[64, 64, 64, 255, 2, 1, 0]);
    if rng.chance(20) {
        p.class_and_flow = rng.next() as u32 & 0x0fff_ffff;
    }
    if !is_echo && rng.chance(10) {
        p.next = rng.pick(&[6, 47, 59, 200]);
    }
    if rng.chance(25) {
        for _ in 0..rng.range(1, 2) {
            p.extensions.push(extension(rng));
        }
        let room = 1500 - 40 - 24 * p.extensions.len();
        p.payload.truncate(room);
    }
    p.octets()
}

/// Damages the packet `p`, and sometimes hides that from the checksum.
fn damage(rng: &mut Rng, p: &mut Vec<u8>) {
    let is_v4 = p[0] >> 4 == 4;
    match rng.range(0, 3) {
        0 => p.truncate(rng.range(1, p.len() as u64) as usize),
        1 => p.extend(vec![0xee; rng.range(1, 40) as usize]),
        _ => {
            let header = if is_v4 { 20 } else { 40 };
            let at = rng.range(0, header - 1) as usize;
            // An address stays: a host that never answers is another test.
            let at = if at >= if is_v4 { 12 } else { 8 } {
                at % 8
            } else {
                at
            };
            p[at] ^= 1 << rng.range(0, 7);
        }
    }
    if is_v4 && p.len() >= 20 && rng.chance(70) {
        check4(p);
    }
}

/// A frame for the router and the link it comes on.
pub fn draw(rng: &mut Rng) -> (usize, Vec<u8>) {
    let port = rng.range(0, 1) as usize;
    let mut p = if rng.chance(55) {
        ipv4(rng, port)
    } else {
        ipv6(rng, port)
    };
    p.truncate(1500);
    let is_v4 = p[0] >> 4 == 4;
    if rng.chance(12) {
        damage(rng, &mut p);
        p.truncate(1500);
    }
    let from = station(port, &host4(port, 9));
    let to = match rng.weighted(&[92, 3, 3, 2]) {
        0 => STATIONS[port],
        1 => [0xff; 6],
        2 if is_v4 => [1, 0, 0x5e, 0, 0, 1],
        2 => [0x33, 0x33, 0, 0, 0, 1],
        _ => [2, 9, 9, 9, 9, 9],
    };
    let mut frame = frame(to, from, &p);
    let kind: [u8; 2] = if is_v4 { [8, 0] } else { [0x86, 0xdd] };
    frame[12..14].copy_from_slice(&kind);
    (port, frame)
}

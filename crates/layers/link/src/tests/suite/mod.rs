use std::alloc::Global;

use fictionet_block::{Block, Boxed};
use fictionet_layer_link::{Config, Link, MIN_FRAME, MTU, Medium, OwnedLink};

mod far_clock;
mod link;
mod nd;
mod no_hangs;
mod tables;

/// The link's entropy sources for the test number `seed`, each seeded
/// independently.
pub fn link_sources(seed: u64) -> fictionet_layer_link::Sources {
    let mut nd = [3; 32];
    nd[..8].copy_from_slice(&seed.to_le_bytes());
    let mut dad = [6; 32];
    dad[..8].copy_from_slice(&seed.to_le_bytes());
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new(nd),
        dad: fictionet_core::DadSource::new(dad),
    }
}

/// The arenas of a host's link with places for eight IPv4 and eight IPv6
/// neighbours and 32 notices.
pub fn arenas() -> fictionet_layer_link::Arenas<OwnedLink<Global>> {
    fictionet_layer_link::Arenas::on(
        Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_OWN; fictionet_layer_link::nd::ADDRESSES6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_DEST6; fictionet_layer_link::nd::DESTS6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::NOTHING_OWED; fictionet_layer_link::OWED],
            Global,
        )
        .unwrap(),
    )
}

pub const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
pub const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
pub const ME: u32 = 0x0a00_0001;
pub const YOU: u32 = 0x0a00_0002;

/// A link on arrays of the default sizes.
pub fn made(medium: Medium, address: [u8; 6], seed: u64) -> Link<OwnedLink<Global>> {
    Link::new(
        &Config::DEFAULT,
        arenas(),
        medium,
        address,
        link_sources(seed),
        MTU,
    )
    .expect("the default layout")
}

/// An Ethernet link at `OURS` that holds `ME`.
pub fn link() -> Link<OwnedLink<Global>> {
    let mut l = made(Medium::Ethernet, OURS, 1);
    l.addresses[0] = ME;
    l.addresses_len = 1;
    l
}

/// An Ethernet frame of type `kind`.
pub fn frame(to: [u8; 6], from: [u8; 6], kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&kind.to_be_bytes());
    f.extend_from_slice(payload);
    f
}

/// `frame` padded with zero octets to Ethernet's minimum of 60 (RFC 894).
pub fn padded(to: [u8; 6], from: [u8; 6], kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = frame(to, from, kind, payload);
    if f.len() < MIN_FRAME {
        f.resize(MIN_FRAME, 0);
    }
    f
}

/// An ARP packet for IPv4 on Ethernet.
pub fn arp(
    op: u16,
    sender_link: [u8; 6],
    sender: u32,
    target_link: [u8; 6],
    target: u32,
) -> Vec<u8> {
    let mut p = vec![0, 1, 8, 0, 6, 4];
    p.extend_from_slice(&op.to_be_bytes());
    p.extend_from_slice(&sender_link);
    p.extend_from_slice(&sender.to_be_bytes());
    p.extend_from_slice(&target_link);
    p.extend_from_slice(&target.to_be_bytes());
    p
}

/// The `ICMPv6` checksum (RFC 4443 section 2.3); 0 over a message that holds its own.
pub fn checksum(source: u128, destination: u128, message: &[u8]) -> u16 {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&source.to_be_bytes());
    bytes.extend_from_slice(&destination.to_be_bytes());
    bytes.extend_from_slice(&(message.len() as u32).to_be_bytes());
    bytes.extend_from_slice(&[0, 0, 0, 58]);
    bytes.extend_from_slice(message);
    if bytes.len() % 2 == 1 {
        bytes.push(0);
    }
    let mut sum: u32 = 0;
    for pair in bytes.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An Ethernet frame holding an IPv6 packet with the `ICMPv6` message
/// `message`, its checksum set.
pub fn icmp6(
    to: [u8; 6],
    from: [u8; 6],
    source: u128,
    destination: u128,
    hops: u8,
    message: &[u8],
) -> Vec<u8> {
    let mut m = message.to_vec();
    m[2] = 0;
    m[3] = 0;
    let sum = checksum(source, destination, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&0x86ddu16.to_be_bytes());
    f.extend_from_slice(&[0x60, 0, 0, 0]);
    f.extend_from_slice(&(m.len() as u16).to_be_bytes());
    f.extend_from_slice(&[58, hops]);
    f.extend_from_slice(&source.to_be_bytes());
    f.extend_from_slice(&destination.to_be_bytes());
    f.extend_from_slice(&m);
    f
}

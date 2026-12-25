//! IP packets and Ethernet frames written field by field, wrong ones too.

use std::net::IpAddr;

use crate::wire::{pseudo, sum};

/// An IPv4 packet to write.
#[derive(Debug, Clone)]
pub struct V4 {
    pub from: [u8; 4],
    pub to: [u8; 4],
    pub tos: u8,
    pub id: u16,
    /// The flags and the fragment offset, as the header has them.
    pub flags: u16,
    pub ttl: u8,
    pub protocol: u8,
    pub options: Vec<u8>,
    pub payload: Vec<u8>,
}

/// Don't Fragment, in [`V4::flags`].
pub const DF: u16 = 0x4000;
/// More Fragments.
pub const MF: u16 = 0x2000;

impl V4 {
    /// A UDP packet with `len` octets of data.
    pub fn udp(from: [u8; 4], to: [u8; 4], len: usize) -> Self {
        Self {
            from,
            to,
            tos: 0,
            id: 0x1234,
            flags: 0,
            ttl: 64,
            protocol: 17,
            options: Vec::new(),
            payload: udp(from.into(), to.into(), len),
        }
    }

    /// An ICMP echo request with `len` octets of data.
    pub fn echo(from: [u8; 4], to: [u8; 4], len: usize) -> Self {
        let mut payload = vec![8, 0, 0, 0, 0, 7, 0, 1];
        payload.extend((0..len).map(|at| at as u8));
        let check = !sum(0, &payload) as u16;
        payload[2..4].copy_from_slice(&check.to_be_bytes());
        Self {
            protocol: 1,
            payload,
            ..Self::udp(from, to, 0)
        }
    }

    pub fn octets(&self) -> Vec<u8> {
        let mut options = self.options.clone();
        options.resize(options.len().div_ceil(4) * 4, 0);
        let header = 20 + options.len();
        let mut p = vec![0x40 | (header / 4) as u8, self.tos];
        p.extend(((header + self.payload.len()) as u16).to_be_bytes());
        p.extend(self.id.to_be_bytes());
        p.extend(self.flags.to_be_bytes());
        p.extend([self.ttl, self.protocol, 0, 0]);
        p.extend(self.from);
        p.extend(self.to);
        p.extend(options);
        check4(&mut p);
        p.extend(&self.payload);
        p
    }
}

/// Writes the header checksum of the IPv4 packet `p`.
pub fn check4(p: &mut [u8]) {
    let header = (usize::from(p[0] & 15) * 4).clamp(20, p.len());
    p[10..12].fill(0);
    let check = !sum(0, &p[..header]) as u16;
    p[10..12].copy_from_slice(&check.to_be_bytes());
}

/// An IPv6 packet to write.
#[derive(Debug, Clone)]
pub struct V6 {
    pub from: [u8; 16],
    pub to: [u8; 16],
    /// The Traffic Class and the Flow Label.
    pub class_and_flow: u32,
    pub hops: u8,
    /// Each extension header's number, and the header after its first octet.
    pub extensions: Vec<(u8, Vec<u8>)>,
    pub next: u8,
    pub payload: Vec<u8>,
}

impl V6 {
    /// A UDP packet with `len` octets of data.
    pub fn udp(from: [u8; 16], to: [u8; 16], len: usize) -> Self {
        Self {
            from,
            to,
            class_and_flow: 0,
            hops: 64,
            extensions: Vec::new(),
            next: 17,
            payload: udp(from.into(), to.into(), len),
        }
    }

    /// An `ICMPv6` message; its checksum is written.
    pub fn icmp(from: [u8; 16], to: [u8; 16], mut message: Vec<u8>) -> Self {
        let head = pseudo(from.into(), to.into(), 58, message.len());
        let check = !sum(head, &message) as u16;
        message[2..4].copy_from_slice(&check.to_be_bytes());
        Self {
            next: 58,
            payload: message,
            ..Self::udp(from, to, 0)
        }
    }

    /// An echo request with `len` octets of data.
    pub fn echo(from: [u8; 16], to: [u8; 16], len: usize) -> Self {
        let mut message = vec![128, 0, 0, 0, 0, 7, 0, 1];
        message.extend((0..len).map(|at| at as u8));
        Self::icmp(from, to, message)
    }

    pub fn octets(&self) -> Vec<u8> {
        let kinds = self.extensions.iter().map(|(kind, _)| *kind);
        let mut nexts = kinds.chain([self.next]);
        let first = nexts.next().unwrap_or(59);
        let mut body = Vec::new();
        for ((_, rest), next) in self.extensions.iter().zip(nexts) {
            body.push(next);
            body.extend(rest);
        }
        body.extend(&self.payload);
        let mut p = (0x6000_0000 | self.class_and_flow).to_be_bytes().to_vec();
        p.extend((body.len() as u16).to_be_bytes());
        p.extend([first, self.hops]);
        p.extend(self.from);
        p.extend(self.to);
        p.extend(body);
        p
    }
}

/// A UDP datagram from port 4000 to port 5000 with `len` octets of data.
fn udp(from: IpAddr, to: IpAddr, len: usize) -> Vec<u8> {
    let whole = 8 + len;
    let mut p = vec![0x0f, 0xa0, 0x13, 0x88];
    p.extend((whole as u16).to_be_bytes());
    p.extend([0, 0]);
    p.extend((0..len).map(|at| at as u8));
    let check = match !sum(pseudo(from, to, 17, whole), &p) as u16 {
        0 => 0xffff,
        check => check,
    };
    p[6..8].copy_from_slice(&check.to_be_bytes());
    p
}

/// The packet `p` in an Ethernet frame.
pub fn frame(to: [u8; 6], from: [u8; 6], p: &[u8]) -> Vec<u8> {
    let kind: [u8; 2] = match p.first().map(|octet| octet >> 4) {
        Some(6) => [0x86, 0xdd],
        _ => [8, 0],
    };
    [&to[..], &from, &kind, p].concat()
}

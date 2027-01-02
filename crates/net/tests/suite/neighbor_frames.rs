//! The frames of the neighbors that a host at 10.0.0.1 or `fd00::1` sends to.

use super::accept_wire::{SYN, sum};
use fictionet_core::Address;

pub const fn mac(last: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, last]
}

/// A frame to the host.
fn frame(kind: u16, body: &[u8]) -> Vec<u8> {
    let mut frame = [&mac(1)[..], &mac(9), &kind.to_be_bytes(), body].concat();
    frame.resize(frame.len().max(60), 0);
    frame
}

fn ipv4(from: u8, protocol: u8, body: &[u8]) -> Vec<u8> {
    let [high, low] = (20 + body.len() as u16).to_be_bytes();
    let mut p = vec![0x45, 0, high, low, 0, 0, 0x40, 0, 64, protocol, 0, 0];
    p.extend(four(from));
    p.extend(four(1));
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(body);
    frame(0x0800, &p)
}

#[derive(Clone, Copy, Debug)]
pub enum Family {
    V4,
    V6,
}
use Family::{V4, V6};

const fn four(host: u8) -> [u8; 4] {
    [10, 0, 0, host]
}

const fn six(host: u8) -> [u8; 16] {
    [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, host]
}

impl Family {
    pub const fn host(self, host: u8) -> Address {
        match self {
            V4 => Address::V4(four(host)),
            V6 => Address::V6(six(host)),
        }
    }

    /// The answer of `from` to a request for its link address.
    pub fn answers(self, from: u8) -> Vec<u8> {
        match self {
            V4 => super::ninth_lookup::reply(from, mac(from)),
            V6 => {
                let head = [136, 0, 0, 0, 0x60, 0, 0, 0];
                icmpv6(from, [&head[..], &six(from), &[2, 1], &mac(from)].concat())
            }
        }
    }

    /// A SYN of `from` to the host's `port`.
    pub fn dials(self, from: u8, port: u16) -> Vec<u8> {
        let mut segment = [&[3, 232][..], &port.to_be_bytes(), &[0, 0, 1, 0], &[0; 4]].concat();
        segment.extend([0x50, SYN, 0x10, 0, 0, 0, 0, 0]);
        let length = [0, 6, 0, segment.len() as u8];
        let check = match self {
            V4 => sum(&[&four(from), &four(1), &length, &segment]),
            V6 => sum(&[&six(from), &six(1), &length, &segment]),
        };
        segment[16..18].copy_from_slice(&check.to_be_bytes());
        match self {
            V4 => ipv4(from, 6, &segment),
            V6 => ipv6(from, 6, &segment),
        }
    }

    /// The neighbor that the frame has a datagram for.
    pub const fn datagram_to(self, f: &[u8]) -> Option<u8> {
        match self {
            V4 if f[13] == 0 && f[23] == 17 => Some(f[33]),
            V6 if f[13] == 0xdd && f[20] == 17 => Some(f[53]),
            _ => None,
        }
    }
}

fn icmpv6(from: u8, mut message: Vec<u8>) -> Vec<u8> {
    let len = message.len() as u8;
    let check = sum(&[&six(from), &six(1), &[0, len, 0, 58], &message]);
    message[2..4].copy_from_slice(&check.to_be_bytes());
    ipv6(from, 58, &message)
}

fn ipv6(from: u8, protocol: u8, body: &[u8]) -> Vec<u8> {
    let head = [0x60, 0, 0, 0, 0, body.len() as u8, protocol, 255];
    frame(0x86dd, &[&head[..], &six(from), &six(1), body].concat())
}

/// The neighbor whose link address the frame asks for.
pub const fn asked_for(f: &[u8]) -> Option<u8> {
    match [f[12], f[13]] {
        [8, 6] if f[21] == 1 => Some(f[41]),
        [0x86, 0xdd] if f[20] == 58 && f[54] == 135 => Some(f[77]),
        _ => None,
    }
}

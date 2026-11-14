//! Multipath TCP (RFC 8684): the option codec, the data sequence numbers,
//! the keys' token, IDSN and join HMAC, the DSS checksum, and the data
//! sequence mapping of a connection with one subflow.
//!
//! The specification is written here from the RFC: the option layouts of
//! its figures 4 to 15 as a reader and a writer, serial arithmetic on
//! 64-bit data sequence numbers (RFC 1982), the 32-to-64-bit expansion of
//! section 3.3.1 as a choice among the three candidates, SHA-256 from FIPS
//! 180-4 and HMAC from RFC 2104, and the RFC 1071 sum over the DSS
//! pseudo-header. Each is compared with `fictionet::stdlib::protocols::mptcp`
//! on every input. These are the properties the Lean files in
//! `verification/mptcp/lean/` prove (`decode_encode`, the length table, the
//! `Pure` module) and the transmit and data vectors they generate.
//!
//! The join handshake's truncation of the HMAC to 64 bits on the SYN/ACK
//! and 160 bits on the third ACK happens in `fictionet-extras`
//! (`extras/src/linux/mptcp.rs`), which this crate does not build. Here
//! the full HMAC is checked, and that both truncated forms survive the
//! codec.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::protocols::mptcp::{
    AddAddr, Capable, DataError, DataLevel, DataSequence, Dss, Error, Join, Keys, Mapping,
    MptcpOption, Sequence, dss_checksum, idsn, join_hmac, token,
};
use fictionet::{Budget, Chunk};

use crate::checksum::rfc1071;
use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{self, Spec, Why};

/// The longest option Length: the 40 bytes a TCP header has for options.
const MAX_LEN: usize = 40;

// ---------------------------------------------------------------------------
// The option layouts, from RFC 8684's figures

fn be16(d: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([d[at], d[at + 1]])
}

fn be32(d: &[u8], at: usize) -> u32 {
    u32::from_be_bytes(d[at..at + 4].try_into().expect("4 bytes"))
}

fn be64(d: &[u8], at: usize) -> u64 {
    u64::from_be_bytes(d[at..at + 8].try_into().expect("8 bytes"))
}

/// Reads an option's data, the bytes after Kind and Length, as the RFC's
/// figures lay it out. `length` is the option's Length, `data.len() + 2`.
pub fn decode(data: &[u8]) -> Result<MptcpOption, Error> {
    let length = data.len() + 2;
    if length > MAX_LEN {
        return Err(Error::TooLong(length));
    }
    let Some(&first) = data.first() else {
        return Err(Error::NoSubtype);
    };
    let sub = first >> 4;
    let low = first & 0x0f;
    let bad = Err(Error::Length {
        subtype: sub,
        length,
    });
    Ok(match sub {
        // Figure 4. Version 1 has Lengths 4 (SYN), 12 (SYN/ACK), 20 (third
        // ACK), 22 and 24 (first data, the second with a checksum). Version
        // 0 (RFC 6824 figure 4) has 12 and 20 only.
        0 => {
            let keys = match (length, low) {
                (12, _) => Keys::Sender(be64(data, 2)),
                (20, _) => Keys::Both {
                    sender: be64(data, 2),
                    receiver: be64(data, 10),
                },
                (4, v) if v != 0 => Keys::Absent,
                (22 | 24, v) if v != 0 => Keys::Data {
                    sender: be64(data, 2),
                    receiver: be64(data, 10),
                    data_level_length: be16(data, 18),
                    checksum: (length == 24).then(|| be16(data, 20)),
                },
                _ => return bad,
            };
            let flags = data[1];
            // Section 3.1: no crypto algorithm bit (D to H) is invalid.
            if flags & 0x1f == 0 {
                return Err(Error::NoAlgorithm);
            }
            MptcpOption::Capable(Capable {
                version: low,
                checksum_required: flags & 0x80 != 0,
                extensibility: flags & 0x40 != 0,
                no_new_subflows: flags & 0x20 != 0,
                algorithms: flags & 0x1f,
                keys,
            })
        }
        // Figures 5, 6 and 7.
        1 => MptcpOption::Join(match length {
            12 => Join::Syn {
                backup: low & 1 != 0,
                address_id: data[1],
                token: be32(data, 2),
                random: be32(data, 6),
            },
            16 => Join::SynAck {
                backup: low & 1 != 0,
                address_id: data[1],
                hmac: data[2..10].try_into().expect("8 bytes"),
                random: be32(data, 10),
            },
            24 => Join::Ack {
                hmac: data[2..22].try_into().expect("20 bytes"),
            },
            _ => return bad,
        }),
        // Figure 9: flags A (Data ACK present), a (8 octets), M (mapping
        // present), m (8-octet DSN), F (DATA_FIN). The mapping is the DSN,
        // 4 octets of subflow sequence number, 2 of Data-Level Length, and 2
        // of checksum when negotiated, which only the Length tells.
        2 => {
            if data.len() < 2 {
                return bad;
            }
            let flags = data[1];
            let ack_len = match (flags & 0x01 != 0, flags & 0x02 != 0) {
                (false, _) => 0,
                (true, false) => 4,
                (true, true) => 8,
            };
            let dsn_len = match (flags & 0x04 != 0, flags & 0x08 != 0) {
                (false, _) => None,
                (true, false) => Some(4),
                (true, true) => Some(8),
            };
            let base = 4 + ack_len;
            let checksum = match dsn_len {
                None if length == base => false,
                Some(n) if length == base + n + 6 => false,
                Some(n) if length == base + n + 8 => true,
                _ => return bad,
            };
            let sequence = |at: usize, n: usize| {
                if n == 4 {
                    Sequence::Short(be32(data, at))
                } else {
                    Sequence::Long(DataSequence::new(be64(data, at)))
                }
            };
            let data_ack = (ack_len > 0).then(|| sequence(2, ack_len));
            let mapping = dsn_len.map(|n| {
                let at = 2 + ack_len;
                Mapping {
                    data_sequence_number: sequence(at, n),
                    subflow_sequence_number: be32(data, at + n),
                    data_level_length: be16(data, at + n + 4),
                    checksum: checksum.then(|| be16(data, at + n + 6)),
                }
            });
            MptcpOption::Dss(Dss {
                data_ack,
                mapping,
                data_fin: flags & 0x10 != 0,
            })
        }
        // Figure 12: E (echo, no HMAC), the Address ID, 4 or 16 octets of
        // address, an optional port, and 8 octets of HMAC unless E.
        3 => {
            let echo = low & 1 != 0;
            let hmac = if echo { 0 } else { 8 };
            let (v6, port) = match data.len().checked_sub(2 + hmac) {
                Some(4) => (false, false),
                Some(6) => (false, true),
                Some(16) => (true, false),
                Some(18) => (true, true),
                _ => return bad,
            };
            let address = if v6 {
                let a: [u8; 16] = data[2..18].try_into().expect("16 bytes");
                IpAddr::V6(Ipv6Addr::from(a))
            } else {
                let a: [u8; 4] = data[2..6].try_into().expect("4 bytes");
                IpAddr::V4(Ipv4Addr::from(a))
            };
            let after = if v6 { 18 } else { 6 };
            let hmac_at = after + if port { 2 } else { 0 };
            MptcpOption::AddAddr(AddAddr {
                address_id: data[1],
                address,
                port: port.then(|| be16(data, after)),
                hmac: (!echo).then(|| data[hmac_at..hmac_at + 8].try_into().expect("8 bytes")),
            })
        }
        // Figure 13: one or more Address IDs.
        4 => {
            if data.len() < 2 {
                return bad;
            }
            MptcpOption::RemoveAddr {
                address_ids: data[1..].to_vec(),
            }
        }
        // Figure 11: Length 3, the B flag.
        5 => {
            if length != 3 {
                return bad;
            }
            MptcpOption::Prio {
                backup: low & 1 != 0,
            }
        }
        // Figures 14 and 15: 12 reserved bits, then 64 bits.
        6 | 7 => {
            if length != 12 {
                return bad;
            }
            let value = be64(data, 2);
            if sub == 6 {
                MptcpOption::Fail {
                    data_sequence_number: DataSequence::new(value),
                }
            } else {
                MptcpOption::FastClose {
                    receiver_key: value,
                }
            }
        }
        // Figure 16: flags U, V, W (reserved) and T, then the reason.
        8 => {
            if length != 4 {
                return bad;
            }
            MptcpOption::TcpRst {
                transient: low & 1 != 0,
                reason: data[1],
            }
        }
        // Section 7.2: 0x9 to 0xe unassigned, 0xf private experiments.
        other => return Err(Error::Subtype(other)),
    })
}

/// The bytes a writer sends for an option it read from `data`: reserved
/// bits are written as zero (section 3: "MUST be set to zero" by the
/// sender, ignored by the receiver).
pub fn canonical(data: &[u8]) -> Vec<u8> {
    let mut out = data.to_vec();
    match (data[0] >> 4, data.len() + 2) {
        // Every MP_CAPABLE bit is a version or a flag.
        (0, _) => {}
        (1, 24) | (6, _) | (7, _) => {
            out[0] &= 0xf0;
            out[1] = 0;
        }
        // DSS: the top 3 flag bits are reserved, and a and m give the size
        // of a Data ACK and a DSN that A and M say are absent.
        (2, _) => {
            out[0] &= 0xf0;
            out[1] &= 0x1f;
            if out[1] & 0x01 == 0 {
                out[1] &= !0x02;
            }
            if out[1] & 0x04 == 0 {
                out[1] &= !0x08;
            }
        }
        (4, _) => out[0] &= 0xf0,
        // MP_JOIN's SYN and SYN/ACK, ADD_ADDR, MP_PRIO and MP_TCPRST keep
        // their lowest flag (B, E, B and T).
        _ => out[0] &= 0xf1,
    }
    out
}

/// Writes an option as the figures lay it out, or says why it cannot be.
pub fn encode(option: &MptcpOption) -> Result<Vec<u8>, Error> {
    let mut b = Vec::new();
    match option {
        MptcpOption::Capable(c) => {
            // The version has 4 bits, the algorithms 5; version 0 defines
            // only the SYN/ACK and third-ACK layouts.
            let v0_layout = matches!(c.keys, Keys::Sender(_) | Keys::Both { .. });
            if c.version > 15 || c.algorithms == 0 || c.algorithms > 0x1f {
                return Err(Error::Unwritable);
            }
            if c.version == 0 && !v0_layout {
                return Err(Error::Unwritable);
            }
            let flags = (u8::from(c.checksum_required) << 7)
                | (u8::from(c.extensibility) << 6)
                | (u8::from(c.no_new_subflows) << 5)
                | c.algorithms;
            b.extend_from_slice(&[c.version, flags]);
            match c.keys {
                Keys::Absent => {}
                Keys::Sender(k) => b.extend_from_slice(&k.to_be_bytes()),
                Keys::Both { sender, receiver } => {
                    b.extend_from_slice(&sender.to_be_bytes());
                    b.extend_from_slice(&receiver.to_be_bytes());
                }
                Keys::Data {
                    sender,
                    receiver,
                    data_level_length,
                    checksum,
                } => {
                    b.extend_from_slice(&sender.to_be_bytes());
                    b.extend_from_slice(&receiver.to_be_bytes());
                    b.extend_from_slice(&data_level_length.to_be_bytes());
                    if let Some(c) = checksum {
                        b.extend_from_slice(&c.to_be_bytes());
                    }
                }
            }
        }
        MptcpOption::Join(Join::Syn {
            backup,
            address_id,
            token,
            random,
        }) => {
            b.extend_from_slice(&[0x10 | u8::from(*backup), *address_id]);
            b.extend_from_slice(&token.to_be_bytes());
            b.extend_from_slice(&random.to_be_bytes());
        }
        MptcpOption::Join(Join::SynAck {
            backup,
            address_id,
            hmac,
            random,
        }) => {
            b.extend_from_slice(&[0x10 | u8::from(*backup), *address_id]);
            b.extend_from_slice(hmac);
            b.extend_from_slice(&random.to_be_bytes());
        }
        MptcpOption::Join(Join::Ack { hmac }) => {
            b.extend_from_slice(&[0x10, 0]);
            b.extend_from_slice(hmac);
        }
        MptcpOption::Dss(d) => {
            let seq = |s: Sequence, b: &mut Vec<u8>| match s {
                Sequence::Short(n) => b.extend_from_slice(&n.to_be_bytes()),
                Sequence::Long(n) => b.extend_from_slice(&n.to_bits().to_be_bytes()),
            };
            let long = |s: Sequence| matches!(s, Sequence::Long(_));
            let mut flags = u8::from(d.data_fin) << 4;
            if let Some(a) = d.data_ack {
                flags |= 0x01 | (u8::from(long(a)) << 1);
            }
            if let Some(m) = d.mapping {
                flags |= 0x04 | (u8::from(long(m.data_sequence_number)) << 3);
            }
            b.extend_from_slice(&[0x20, flags]);
            if let Some(a) = d.data_ack {
                seq(a, &mut b);
            }
            if let Some(m) = d.mapping {
                seq(m.data_sequence_number, &mut b);
                b.extend_from_slice(&m.subflow_sequence_number.to_be_bytes());
                b.extend_from_slice(&m.data_level_length.to_be_bytes());
                if let Some(c) = m.checksum {
                    b.extend_from_slice(&c.to_be_bytes());
                }
            }
        }
        MptcpOption::AddAddr(a) => {
            b.extend_from_slice(&[0x30 | u8::from(a.hmac.is_none()), a.address_id]);
            match a.address {
                IpAddr::V4(v4) => b.extend_from_slice(&v4.octets()),
                IpAddr::V6(v6) => b.extend_from_slice(&v6.octets()),
            }
            if let Some(p) = a.port {
                b.extend_from_slice(&p.to_be_bytes());
            }
            if let Some(h) = a.hmac {
                b.extend_from_slice(&h);
            }
        }
        MptcpOption::RemoveAddr { address_ids } => {
            // At least one ID, and no more than the 40-byte option holds.
            if address_ids.is_empty() || address_ids.len() + 3 > MAX_LEN {
                return Err(Error::Unwritable);
            }
            b.push(0x40);
            b.extend_from_slice(address_ids);
        }
        MptcpOption::Prio { backup } => b.push(0x50 | u8::from(*backup)),
        MptcpOption::Fail {
            data_sequence_number,
        } => {
            b.extend_from_slice(&[0x60, 0]);
            b.extend_from_slice(&data_sequence_number.to_bits().to_be_bytes());
        }
        MptcpOption::FastClose { receiver_key } => {
            b.extend_from_slice(&[0x70, 0]);
            b.extend_from_slice(&receiver_key.to_be_bytes());
        }
        MptcpOption::TcpRst { transient, reason } => {
            b.extend_from_slice(&[0x80 | u8::from(*transient), *reason]);
        }
    }
    Ok(b)
}

/// An option of any subtype, every field from the input.
fn option(input: &mut Input) -> MptcpOption {
    let sequence = |input: &mut Input| {
        if input.bool() {
            Sequence::Long(DataSequence::new(input.u64()))
        } else {
            Sequence::Short(input.u32())
        }
    };
    match input.u8() % 9 {
        0 => MptcpOption::Capable(Capable {
            version: input.u8() % 20,
            checksum_required: input.bool(),
            extensibility: input.bool(),
            no_new_subflows: input.bool(),
            algorithms: input.u8() % 0x24,
            keys: match input.u8() % 4 {
                0 => Keys::Absent,
                1 => Keys::Sender(input.u64()),
                2 => Keys::Both {
                    sender: input.u64(),
                    receiver: input.u64(),
                },
                _ => Keys::Data {
                    sender: input.u64(),
                    receiver: input.u64(),
                    data_level_length: input.u16(),
                    checksum: input.bool().then(|| input.u16()),
                },
            },
        }),
        1 => MptcpOption::Join(match input.u8() % 3 {
            0 => Join::Syn {
                backup: input.bool(),
                address_id: input.u8(),
                token: input.u32(),
                random: input.u32(),
            },
            1 => Join::SynAck {
                backup: input.bool(),
                address_id: input.u8(),
                hmac: std::array::from_fn(|_| input.u8()),
                random: input.u32(),
            },
            _ => Join::Ack {
                hmac: std::array::from_fn(|_| input.u8()),
            },
        }),
        2 => MptcpOption::Dss(Dss {
            data_ack: input.bool().then(|| sequence(input)),
            mapping: input.bool().then(|| Mapping {
                data_sequence_number: sequence(input),
                subflow_sequence_number: input.u32(),
                data_level_length: input.u16(),
                checksum: input.bool().then(|| input.u16()),
            }),
            data_fin: input.bool(),
        }),
        3 => MptcpOption::AddAddr(AddAddr {
            address_id: input.u8(),
            address: if input.bool() {
                IpAddr::V6(Ipv6Addr::from(std::array::from_fn::<u8, 16, _>(|_| {
                    input.u8()
                })))
            } else {
                IpAddr::V4(Ipv4Addr::from(input.u32()))
            },
            port: input.bool().then(|| input.u16()),
            hmac: input.bool().then(|| std::array::from_fn(|_| input.u8())),
        }),
        4 => MptcpOption::RemoveAddr {
            address_ids: input.bytes(40).to_vec(),
        },
        5 => MptcpOption::Prio {
            backup: input.bool(),
        },
        6 => MptcpOption::Fail {
            data_sequence_number: DataSequence::new(input.u64()),
        },
        7 => MptcpOption::FastClose {
            receiver_key: input.u64(),
        },
        _ => MptcpOption::TcpRst {
            transient: input.bool(),
            reason: input.u8(),
        },
    }
}

// ---------------------------------------------------------------------------
// Serial arithmetic on data sequence numbers (RFC 1982, SERIAL_BITS 64)

const HALF: u128 = 1 << 63;
const SPACE: u128 = 1 << 64;

/// RFC 1982 section 3.2: `a` is `b` plus the signed distance, which is
/// undefined exactly half the space away.
pub fn serial_offset(a: u64, b: u64) -> Option<i64> {
    let d = (u128::from(a) + SPACE - u128::from(b)) % SPACE;
    match d.cmp(&HALF) {
        std::cmp::Ordering::Less => Some(d as i64),
        std::cmp::Ordering::Equal => None,
        std::cmp::Ordering::Greater => Some(-((SPACE - d) as i64)),
    }
}

/// RFC 8684 section 3.3.1: a 4-octet DSN is the low 32 bits of the 64-bit
/// one, and the receiver expands it near the number it expects. Of the
/// three numbers with those low bits around `near`, the one less than 2^31
/// away; exactly 2^31 away counts as behind (the Lean `Pure` module's tie).
pub fn expand(near: u64, low: u32) -> u64 {
    let high = near >> 32;
    let mut chosen = None;
    for h in [high.wrapping_sub(1), high, high.wrapping_add(1)] {
        let candidate = (h << 32) | u64::from(low);
        let d = (i128::from(candidate) - i128::from(near)).rem_euclid(1 << 64);
        let signed = if d >= 1 << 63 { d - (1 << 64) } else { d };
        if (-(1i128 << 31)..(1i128 << 31)).contains(&signed) {
            assert!(chosen.is_none(), "one candidate is within the half-window");
            chosen = Some(candidate);
        }
    }
    chosen.expect("one candidate is within the half-window")
}

// ---------------------------------------------------------------------------
// SHA-256 (FIPS 180-4) and HMAC (RFC 2104)

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// FIPS 180-4 section 6.2.
pub fn sha256(message: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    // Section 5.1.1: a 1 bit, zeros, and the length in bits as 64 bits.
    let mut m = message.to_vec();
    m.push(0x80);
    while m.len() % 64 != 56 {
        m.push(0);
    }
    m.extend_from_slice(&((message.len() as u64) * 8).to_be_bytes());
    for block in m.chunks(64) {
        let mut w = [0u32; 64];
        for (t, word) in w.iter_mut().take(16).enumerate() {
            *word = be32(block, t * 4);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16]
                .wrapping_add(s0)
                .wrapping_add(w[t - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[t])
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// RFC 2104 section 2, with B = 64 for SHA-256 and a key shorter than B.
pub fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
    let mut k = [0u8; 64];
    k[..key.len()].copy_from_slice(key);
    let mut inner: Vec<u8> = k.iter().map(|b| b ^ 0x36).collect();
    inner.extend_from_slice(message);
    let mut outer: Vec<u8> = k.iter().map(|b| b ^ 0x5c).collect();
    outer.extend_from_slice(&sha256(&inner));
    sha256(&outer)
}

// ---------------------------------------------------------------------------
// The data sequence mapping of one subflow (RFC 8684 sections 3.1, 3.3)

/// The DSS checksum (section 3.3.1): RFC 1071 over the pseudo-header of the
/// 64-bit DSN, the relative subflow sequence number, the Data-Level Length
/// and two zero octets, then the data.
pub fn dss_sum(dsn: u64, ssn: u32, length: u16, data: &[u8]) -> u16 {
    let mut covered = Vec::with_capacity(16 + data.len());
    covered.extend_from_slice(&dsn.to_be_bytes());
    covered.extend_from_slice(&ssn.to_be_bytes());
    covered.extend_from_slice(&length.to_be_bytes());
    covered.extend_from_slice(&[0, 0]);
    covered.extend_from_slice(data);
    rfc1071(&covered)
}

/// The stream's byte at `offset`: a pattern, so that a stream of 4 GiB
/// needs no memory.
fn stream_byte(offset: u64) -> u8 {
    (offset % 251) as u8
}

/// The stream's bytes from `offset`, `len` of them: a slice of `pattern`.
fn stream(pattern: &[u8], offset: u64, len: usize) -> &[u8] {
    let at = (offset % 251) as usize;
    &pattern[at..at + len]
}

/// What a sender's DSS must say for stream bytes `[offset, offset + len)`,
/// with DATA_FIN after them when `fin` (sections 3.1, 3.3.1, 3.3.3): the
/// first data byte is IDSN + 1, the subflow sequence number counts from
/// the SYN (so the first byte is 1), the Data-Level Length counts the
/// DATA_FIN, a DATA_FIN alone has subflow sequence number 0, and the
/// checksum covers the mapping's data.
fn expected_mapping(idsn: u64, offset: u64, data: &[u8], fin: bool, checksums: bool) -> Mapping {
    let dsn = idsn.wrapping_add(1).wrapping_add(offset);
    let ssn = if data.is_empty() {
        0
    } else {
        (offset.wrapping_add(1)) as u32
    };
    // The caller maps no more than 16 bits of data and DATA_FIN.
    let length = u16::try_from(data.len() + usize::from(fin)).expect("within 16 bits");
    Mapping {
        data_sequence_number: Sequence::Long(DataSequence::new(dsn)),
        subflow_sequence_number: ssn,
        data_level_length: length,
        checksum: checksums.then(|| dss_sum(dsn, ssn, length, data)),
    }
}

/// The largest window TCP can advertise (RFC 7323 section 2.3): a sender
/// never retransmits a byte further back than this from the newest.
const MAX_WINDOW: u64 = 1 << 30;

/// A connection's data level at both ends: host A sends a stream in
/// segments, retransmits some, and ends it with DATA_FIN; host B takes
/// each new segment in order when `deliver`. Every DSS A writes is the
/// mapping the RFC gives, and B hands up exactly the stream, with a Data
/// ACK one past the last byte it has, and one past the DATA_FIN once it
/// has that.
struct Connection {
    keys: (u64, u64),
    a: DataLevel,
    b: DataLevel,
    iss_a: u32,
    iss_b: u32,
    idsn_a: u64,
    idsn_b: u64,
    deliver: bool,
    checksums: bool,
    budget: Budget,
    pattern: Vec<u8>,
    /// How many segments the run sends, and the size of each one that
    /// reads no shape of its own.
    segments: usize,
    fixed: usize,
    /// Segments so far, stream octets sent, and whether DATA_FIN went.
    n: usize,
    sent: u64,
    finished: bool,
    received: Vec<u8>,
    /// A segment that cannot be mapped ended the connection.
    ended: bool,
}

/// The most segments a run sends, and the largest: delivered segments are
/// short; a sender alone may send 4 GiB, enough to take the subflow
/// sequence number round once.
fn most(deliver: bool) -> (usize, usize) {
    if deliver { (32, 64) } else { (70_000, 65_535) }
}

impl Connection {
    fn new(
        (key_a, key_b): (u64, u64),
        (iss_a, iss_b): (u32, u32),
        deliver: bool,
        checksums: bool,
        segments: usize,
        fixed: usize,
    ) -> Connection {
        let idsn_a = u64::from_be_bytes(sha256(&key_a.to_be_bytes())[24..].try_into().unwrap());
        let idsn_b = u64::from_be_bytes(sha256(&key_b.to_be_bytes())[24..].try_into().unwrap());
        let (_, most_len) = most(deliver);
        Connection {
            keys: (key_a, key_b),
            a: DataLevel::new(key_a, key_b, iss_a, iss_b, checksums, None),
            b: DataLevel::new(key_b, key_a, iss_b, iss_a, checksums, None),
            iss_a,
            iss_b,
            idsn_a,
            idsn_b,
            deliver,
            checksums,
            budget: Budget::unlimited(),
            pattern: (0..most_len as u64 + 251).map(stream_byte).collect(),
            segments,
            fixed,
            n: 0,
            sent: 0,
            finished: false,
            received: Vec::new(),
            ended: false,
        }
    }

    /// One segment: new data, or a retransmission `back` octets from the
    /// newest, within the window.
    fn segment(&mut self, back: Option<u64>, size: usize, end_now: bool) -> Result<(), Why> {
        let c = self;
        c.n += 1;
        let retransmit = back.is_some();
        let (offset, size, fin) = if let Some(back) = back {
            let back = back % c.sent.min(MAX_WINDOW) + 1;
            let offset = c.sent - back;
            let size = size.min((c.sent - offset) as usize);
            (offset, size, c.finished && offset + size as u64 == c.sent)
        } else if c.finished {
            return Ok(());
        } else {
            (c.sent, size, end_now)
        };
        let data = stream(&c.pattern, offset, size);
        let seq = c.iss_a.wrapping_add(1).wrapping_add(offset as u32);
        let dss = c.a.sent(seq, data, fin, true);
        if data.is_empty() && !fin {
            return Ok(());
        }
        // RFC 8684 section 3.3: the Data-Level Length is 16 bits and counts
        // the DATA_FIN, so 65,535 octets of data with DATA_FIN cannot be
        // mapped. The sender says so with an error and sends no DSS, and
        // the connection ends there.
        if data.len() + usize::from(fin) > usize::from(u16::MAX) {
            c.ended = true;
            // mutant: src/stdlib/protocols/mptcp.rs:Sender::mapping `.ok_or(DataError::Length)?;` -> `.unwrap_or(0);`
            // input: findings/mptcp/no-dss-for-65535-bytes-and-data-fin
            ensure!(
                dss.is_none() && c.a.error() == Some(DataError::Length),
                "RFC 8684 3.3: a Data-Level Length past 16 bits is an error, with no DSS"
            );
            return Ok(());
        }
        let want = expected_mapping(c.idsn_a, offset, data, fin, c.checksums);
        // RFC 8684 sections 3.3.1 and 3.7: data is sent under a mapping the
        // receiver knows, and A, which has had no Data ACK, puts a mapping
        // in every segment. Each mapping here covers only its own segment.
        let Some(dss) = dss else {
            fail!("RFC 8684 3.3.1: a segment with data or DATA_FIN has a DSS");
        };
        // mutant: src/stdlib/protocols/mptcp.rs:Sender::mapping `let subflow_sequence_number = if payload.is_empty() { 0 } else { offset };` -> `let subflow_sequence_number = offset;`
        // input: seed-9
        // mutant: src/stdlib/protocols/mptcp.rs:Sender::mapping `let start = self.state.next().expand(Sequence::Short(low));` -> `let start = DataSequence::new(low as u64);`
        // input: seed-7
        ensure_eq!(
            dss.mapping,
            Some(want),
            "RFC 8684 3.3.1: the mapping of stream bytes {offset}+{size}"
        );
        // mutant: src/stdlib/protocols/mptcp.rs:sent `data_fin: fin,` -> `data_fin: false,`
        // input: seed-8
        ensure_eq!(dss.data_fin, fin, "RFC 8684 3.3.3: DATA_FIN as sent");
        if retransmit {
            return Ok(());
        }
        c.sent += size as u64;
        c.finished |= fin;
        if !c.deliver {
            return Ok(());
        }
        // B takes the segment in order, as its subflow hands it up.
        let asked = c.b.received(seq, data.len(), [MptcpOption::Dss(dss)]);
        let mut chunk = Chunk::unpaid(data.to_vec());
        c.b.arrived(seq, &mut chunk, 1 << 20, &c.budget);
        c.received.extend_from_slice(&chunk);
        // mutant: src/stdlib/protocols/mptcp.rs:Receiver::received `if length == 0 {` -> `if length == 1 {`
        // input: seed-9
        ensure!(
            c.b.error().is_none() && !c.b.fallen_back(),
            "a mapped in-order stream neither fails nor falls back"
        );
        let want: Vec<u8> = (0..c.sent).map(stream_byte).collect();
        // A retransmission that overlaps what arrived keeps its new tail.
        // mutant: src/stdlib/protocols/mptcp.rs:DataStream::admit `data.slice(skip..data.len()),` -> `data.slice(0..data.len() - skip),`
        // input: seed-8
        ensure_eq!(c.received, want, "RFC 8684 3.3: the stream in order, whole");
        // mutant: src/stdlib/protocols/mptcp.rs:Receiver::received `answer |= fin;` -> `answer |= !fin;`
        // input: seed-8
        ensure_eq!(asked, fin, "RFC 8684 3.3.3: a DATA_FIN asks for an ACK");
        let ack =
            c.b.sent(c.iss_b.wrapping_add(1), &[], false, true)
                .and_then(|d| d.data_ack);
        let next = c
            .idsn_a
            .wrapping_add(1)
            .wrapping_add(c.sent)
            .wrapping_add(u64::from(c.finished));
        // mutant: src/stdlib/protocols/mptcp.rs:DataStream::ack `self.next.advance(u64::from(self.fin == Some(self.next)))` -> `self.next`
        // input: seed-8
        // mutant: src/stdlib/protocols/mptcp.rs:deliver `self.next = self.next.advance(count as u64);` -> `self.next = self.next.advance(count as u64 + 1);`
        // input: seed-8
        ensure_eq!(
            ack,
            Some(Sequence::Long(DataSequence::new(next))),
            "RFC 8684 3.3.2: the Data ACK is the next DSN expected"
        );
        Ok(())
    }

    /// At the end, A's own Data ACK, with nothing from B: B's IDSN + 1.
    fn end(&mut self) -> Result<(), Why> {
        let c = self;
        if !c.deliver || c.ended {
            return Ok(());
        }
        let ack =
            c.a.sent(
                c.iss_a.wrapping_add(1).wrapping_add(c.sent as u32),
                &[],
                false,
                true,
            )
            .and_then(|d| d.data_ack);
        if c.a.error().is_none() {
            // mutant: src/stdlib/protocols/mptcp.rs:DataLevel::new `next: remote.advance(1),` -> `next: remote,`
            // input: seed-12
            ensure_eq!(
                ack,
                Some(Sequence::Long(DataSequence::new(c.idsn_b.wrapping_add(1)))),
                "RFC 8684 3.1: the first DSN expected is the peer's IDSN + 1"
            );
        }
        Ok(())
    }
}

/// The middle of every seed: sequence numbers at the 2^63 and 2^31 points
/// (an `other` half the space from `near`, and a `low` exactly 2^31 from
/// `near`'s low bits), keys, random numbers, and checksummed data.
fn middle(s: &mut Seed) {
    s.u64(0x0000_0001_7fff_ffff)
        .u32(0xffff_ffff)
        .u64(0x8000_0001_7fff_ffff);
    s.u64(0xfedc_ba98_7654_3210).u64(0x0123_4567_89ab_cdef);
    s.u32(0xaabb_ccdd).u32(0x1122_3344);
    s.u32(0x0102_0304).u16(0x0506).bytes(b"odd-length data");
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = Vec::new();
    let (key_a, key_b): (u64, u64) = (0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210);
    let mut keys = [0u8; 16];
    keys[..8].copy_from_slice(&key_a.to_be_bytes());
    keys[8..].copy_from_slice(&key_b.to_be_bytes());
    let mut s = Seed::new();
    let no_data = |s: &mut Seed| {
        s.u64(key_a)
            .u64(key_b)
            .u32(1)
            .u32(2)
            .bool(false)
            .u32(0)
            .u16(0);
    };

    // seed-0: MP_CAPABLE's third ACK, flags A and H; a DSS with both
    // numbers long and a checksum.
    let mut capable = vec![0x01, 0x81];
    capable.extend_from_slice(&keys);
    s.bytes(&capable);
    s.u8(2).bool(true).bool(true).u64(u64::MAX);
    s.bool(true)
        .bool(true)
        .u64(1 << 63)
        .u32(7)
        .u16(300)
        .bool(true)
        .u16(0xbeef);
    s.bool(true);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-1: a DSS with every flag and every reserved bit set; MP_CAPABLE
    // version 0 with no keys, which cannot be written.
    let mut dss = vec![0x2f, 0xff];
    dss.extend((1..=22).map(|n| n as u8));
    s.bytes(&dss);
    s.u8(0).u8(0).bool(true).bool(false).bool(true).u8(1).u8(0);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-2: ADD_ADDR, IPv6 with port and HMAC; ADD_ADDR, IPv4 echo with
    // a port.
    let mut add = vec![0x30, 7, 0x20, 1, 0x0d, 0xb8];
    add.extend_from_slice(&[0; 9]);
    add.extend_from_slice(&[1, 0x1f, 0x90, 1, 2, 3, 4, 5, 6, 7, 8]);
    s.bytes(&add);
    s.u8(3)
        .u8(9)
        .bool(false)
        .u32(0x0a00_0001)
        .bool(true)
        .u16(8080)
        .bool(false);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-3: MP_JOIN on the third ACK with reserved bits set; MP_FAIL.
    let mut join = vec![0x1f, 0xff];
    join.extend((1..=20).map(|n| n as u8));
    s.bytes(&join);
    s.u8(6).u64(0x1234_5678_9abc_def0);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-4: MP_CAPABLE that names no algorithm; a REMOVE_ADDR too long
    // to write.
    s.bytes(&[0x01, 0x00]);
    s.u8(4).bytes(&[5; 40]);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-5: an option over 40 bytes; MP_TCPRST.
    s.bytes(&[0x40; 39]);
    s.u8(8).bool(true).u8(4);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-6: an unassigned subtype; MP_PRIO.
    s.bytes(&[0x90, 0]);
    s.u8(5).bool(true);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-7: a sender alone through a full 32-bit subflow wrap: 66,000
    // segments of 65,535 bytes, one shaped segment in four a
    // retransmission within the window.
    s.bytes(&[0x50]).u8(5).bool(false);
    middle(&mut s);
    s.u64(key_a).u64(key_b).u32(0xffff_ff00).u32(9).bool(false);
    s.u32(66_000).u16(65_535);
    for n in 0..1100u64 {
        let retransmit = n % 4 == 0 && n > 0;
        s.u8(if retransmit { 0 } else { 1 }).u16(65_535).u8(1);
        if retransmit {
            s.u64(n * 977_777 + 5);
        }
    }
    seeds.push(s.take());

    // seed-8: delivered segments with checksums, two retransmissions and a
    // DATA_FIN, then the DATA_FIN retransmitted.
    s.bytes(&[0x50]).u8(5).bool(false);
    middle(&mut s);
    s.u64(key_a)
        .u64(key_b)
        .u32(0xffff_fff0)
        .u32(0x7fff_ffff)
        .bool(true)
        .bool(true);
    s.u32(9).u16(0);
    for (n, size) in [17u16, 40, 0, 64, 9, 3, 0, 5, 1].into_iter().enumerate() {
        let retransmit = matches!(n, 4 | 7 | 8);
        s.u8(if retransmit { 0 } else { 1 }).u16(size);
        s.u8(if n == 5 { 0 } else { 1 });
        if retransmit {
            s.u64(if n == 8 { 0 } else { 20 });
        }
    }
    seeds.push(s.take());

    // seed-9: a bare DATA_FIN after data, without checksums.
    s.bytes(&[0x50]).u8(5).bool(false);
    middle(&mut s);
    s.u64(key_b).u64(key_a).u32(5).u32(6).bool(true).bool(false);
    s.u32(3).u16(0);
    s.u8(1).u16(10).u8(1);
    s.u8(1).u16(0).u8(0);
    s.u8(1).u16(0).u8(1);
    seeds.push(s.take());

    // seed-10: a DSN at itself, and an even step from it.
    s.bytes(&[0x50]).u8(5).bool(false);
    s.u64(0x10).u32(0x8).u64(0x10);
    s.u64(key_a).u64(key_b).u32(1).u32(2);
    s.u32(3).u16(4).bytes(b"even");
    no_data(&mut s);
    seeds.push(s.take());

    // seed-11: an unassigned subtype read, which writes nothing back, then
    // ADD_ADDR, IPv4 echo with a port, written: the write alone checks the
    // echo flag.
    s.bytes(&[0x90, 0]);
    s.u8(3)
        .u8(9)
        .bool(false)
        .u32(0x0a00_0001)
        .bool(true)
        .u16(8080)
        .bool(false);
    middle(&mut s);
    no_data(&mut s);
    seeds.push(s.take());

    // seed-12: a delivered connection with no segments: A's Data ACK is
    // its first, from nothing B sent.
    s.bytes(&[0x50]).u8(5).bool(false);
    middle(&mut s);
    s.u64(key_a).u64(key_b).u32(5).u32(6).bool(true).bool(false);
    s.u32(0).u16(0);
    seeds.push(s.take());
    seeds
}

// ---------------------------------------------------------------------------
// The specification as a transition system

/// What the environment does next: one of each of the codec, number, key
/// and checksum steps, in order, then a connection and its segments.
#[derive(Clone, Debug)]
pub enum Choice {
    /// An option's data, as the TCP header hands it over.
    Read(Vec<u8>),
    /// A value of any subtype, written.
    Write(MptcpOption),
    /// Data sequence numbers: serial order, advance, and the expansion of
    /// a 4-octet DSN.
    Serial { near: u64, low: u32, other: u64 },
    /// The keys: token and IDSN (section 3.1), the join HMAC (section
    /// 3.2).
    Keys {
        key: u64,
        peer: u64,
        r_own: u32,
        r_peer: u32,
    },
    /// The DSS checksum over any data, at the DSN of the serial step.
    Checksum {
        ssn: u32,
        length: u16,
        covered: Vec<u8>,
    },
    /// A connection with these keys, ISNs and settings.
    Open {
        keys: (u64, u64),
        iss: (u32, u32),
        deliver: bool,
        checksums: bool,
        segments: usize,
        fixed: usize,
    },
    /// A segment from A: new data, or a retransmission `back` octets from
    /// the newest, of a size, ending the stream or not; `None` is new
    /// data of the connection's fixed size.
    Segment(Option<(Option<u64>, usize, bool)>),
}

/// How far a run is, the DSN of the serial step, and the connection.
pub struct State {
    phase: u8,
    near: u64,
    connection: Option<Connection>,
    steps: usize,
    verdict: Result<(), Why>,
}

/// The key: the phase, and the connection's settings and stream as the
/// reference holds them, with what the data levels say of their state.
/// Both data levels are deterministic in their settings and the stream
/// sent and received, retransmissions aside, which change neither.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    phase: u8,
    near: u64,
    verdict: Result<(), Why>,
    connection: Option<Connected>,
}

/// A connection's part of the key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Connected {
    settings: (u64, u64, u32, u32, bool, bool),
    sent: u64,
    finished: bool,
    received: usize,
    /// A's error, B's error, and whether B fell back.
    levels: (u8, u8, bool),
}

/// A data level's error, as a number for the key.
fn error(level: &DataLevel) -> u8 {
    match level.error() {
        None => 0,
        Some(DataError::ChecksumMode) => 1,
        Some(DataError::Checksum) => 2,
        Some(DataError::Mapping) => 3,
        Some(DataError::Length) => 4,
    }
}

/// MPTCP (RFC 8684).
pub struct Mptcp;

const READ: u8 = 0;
const WRITE: u8 = 1;
const SERIAL: u8 = 2;
const KEYS: u8 = 3;
const CHECKSUM: u8 = 4;
const OPEN: u8 = 5;
const SEGMENTS: u8 = 6;

impl Spec for Mptcp {
    type State = State;
    type Choice = Choice;
    type Key = Key;

    fn start(&self) -> State {
        State {
            phase: READ,
            near: 0,
            connection: None,
            steps: 0,
            verdict: Ok(()),
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        match state.phase {
            READ => {
                let mut capable = vec![0x01, 0x81];
                capable.extend_from_slice(&[7; 16]);
                out.extend([
                    Choice::Read(capable),
                    Choice::Read(vec![0x2f, 0xff, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
                    Choice::Read(vec![0x01, 0x00]),
                    Choice::Read(vec![0x90, 0]),
                ]);
            }
            WRITE => out.extend([
                Choice::Write(MptcpOption::Prio { backup: true }),
                Choice::Write(MptcpOption::RemoveAddr {
                    address_ids: vec![5; 40],
                }),
                Choice::Write(MptcpOption::Dss(Dss {
                    data_ack: Some(Sequence::Short(9)),
                    mapping: Some(Mapping {
                        data_sequence_number: Sequence::Long(DataSequence::new(1 << 63)),
                        subflow_sequence_number: 7,
                        data_level_length: 300,
                        checksum: Some(0xbeef),
                    }),
                    data_fin: true,
                })),
            ]),
            SERIAL => out.extend([
                Choice::Serial {
                    near: 0x0000_0001_7fff_ffff,
                    low: 0xffff_ffff,
                    other: 0x8000_0001_7fff_ffff,
                },
                Choice::Serial {
                    near: 0x10,
                    low: 0x8,
                    other: 0x10,
                },
            ]),
            KEYS => out.push(Choice::Keys {
                key: 0xfedc_ba98_7654_3210,
                peer: 0x0123_4567_89ab_cdef,
                r_own: 0xaabb_ccdd,
                r_peer: 0x1122_3344,
            }),
            CHECKSUM => out.push(Choice::Checksum {
                ssn: 1,
                length: 3,
                covered: b"odd".to_vec(),
            }),
            OPEN => {
                for (deliver, checksums) in [(true, true), (false, false)] {
                    out.push(Choice::Open {
                        keys: (0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
                        iss: (0xffff_fff0, 7),
                        deliver,
                        checksums,
                        segments: 4,
                        fixed: 9,
                    });
                }
            }
            _ => {
                let Some(c) = &state.connection else {
                    return;
                };
                if c.ended {
                    return;
                }
                for (back, size, end) in [
                    (None, 5, false),
                    (None, 0, true),
                    (None, 3, true),
                    (Some(0), 2, false),
                    (Some(0), 1, false),
                ] {
                    if back.is_none() || c.sent > 0 {
                        out.push(Choice::Segment(Some((back, size, end))));
                    }
                }
            }
        }
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        // Every step before the segments reads zeros from an input that
        // has ended, and so does every segment the connection sends.
        Some(match state.phase {
            READ => Choice::Read(input.bytes(44).to_vec()),
            WRITE => Choice::Write(option(input)),
            SERIAL => Choice::Serial {
                near: input.u64(),
                low: input.u32(),
                other: input.u64(),
            },
            KEYS => Choice::Keys {
                key: input.u64(),
                peer: input.u64(),
                r_own: input.u32(),
                r_peer: input.u32(),
            },
            CHECKSUM => Choice::Checksum {
                ssn: input.u32(),
                length: input.u16(),
                covered: input.bytes(64).to_vec(),
            },
            OPEN => {
                let keys = (input.u64(), input.u64());
                let iss = (input.u32(), input.u32());
                let deliver = input.bool();
                let checksums = deliver && input.bool();
                let (most_segments, most_len) = most(deliver);
                let segments = input.u32() as usize % (most_segments + 1);
                let fixed = usize::from(input.u16()) % (most_len + 1);
                Choice::Open {
                    keys,
                    iss,
                    deliver,
                    checksums,
                    segments,
                    fixed,
                }
            }
            _ => {
                let c = state.connection.as_ref()?;
                if c.n >= c.segments || c.ended {
                    return None;
                }
                // Every 64th segment (and every one, when delivered) reads
                // its own shape: new data, or a retransmission within the
                // window.
                if !c.deliver && !c.n.is_multiple_of(64) {
                    return Some(Choice::Segment(None));
                }
                let retransmit = input.u8().is_multiple_of(4) && c.sent > 0;
                let size = usize::from(input.u16()) % (most(c.deliver).1 + 1);
                let end_now = input.u8().is_multiple_of(8);
                let back = retransmit.then(|| input.u64());
                Choice::Segment(Some((back, size, end_now)))
            }
        })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.phase = (state.phase + 1).min(SEGMENTS);
        state.steps += 1;
        state.verdict = match choice {
            Choice::Read(bytes) => read(&bytes),
            Choice::Write(value) => write(&value),
            Choice::Serial { near, low, other } => {
                state.near = near;
                serial(near, low, other)
            }
            Choice::Keys {
                key,
                peer,
                r_own,
                r_peer,
            } => keys(key, peer, r_own, r_peer),
            Choice::Checksum {
                ssn,
                length,
                covered,
            } => checksum(state.near, ssn, length, &covered),
            Choice::Open {
                keys,
                iss,
                deliver,
                checksums,
                segments,
                fixed,
            } => {
                state.connection = Some(Connection::new(
                    keys, iss, deliver, checksums, segments, fixed,
                ));
                Ok(())
            }
            Choice::Segment(shape) => match &mut state.connection {
                Some(c) => {
                    let (back, size, end_now) = shape.unwrap_or((None, c.fixed, false));
                    c.segment(back, size, end_now)
                }
                None => Err(why!("a segment before the connection")),
            },
        };
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        state.verdict.clone()
    }

    fn finish(&self, state: &mut State) -> Result<(), Why> {
        match &mut state.connection {
            Some(c) => c.end(),
            None => Ok(()),
        }
    }

    fn key(&self, state: &State) -> Key {
        Key {
            phase: state.phase,
            near: state.near,
            verdict: state.verdict.clone(),
            connection: state.connection.as_ref().map(|c| Connected {
                settings: (c.keys.0, c.keys.1, c.iss_a, c.iss_b, c.deliver, c.checksums),
                sent: c.sent,
                finished: c.finished || c.ended,
                received: c.received.len(),
                levels: (error(&c.a), error(&c.b), c.b.fallen_back()),
            }),
        }
    }

    /// Every choice is the environment acting, so each moves the
    /// explorer's clock: a cycle of choices is the environment repeating
    /// itself, not the code spinning. The count is not in the key.
    fn clock(&self, state: &State) -> u64 {
        state.steps as u64
    }
}

/// An option's data read as the figures say, and written back.
fn read(bytes: &[u8]) -> Result<(), Why> {
    let read = MptcpOption::parse(bytes);
    // mutant: src/stdlib/protocols/mptcp.rs:parse `Some(n) if rest.len() == 1 + ack_len + n + 6 => false,` -> `Some(n) if rest.len() == 1 + ack_len + n + 4 => false,`
    // input: seed-1
    // mutant: src/stdlib/protocols/mptcp.rs:parse `if algorithms == 0 {` -> `if algorithms == 0x1f {`
    // input: seed-4
    ensure_eq!(read, decode(bytes), "RFC 8684 figures: the option read");
    if let Ok(value) = &read {
        // mutant: src/stdlib/protocols/mptcp.rs:write `b.extend_from_slice(&[sub, flags]);` -> `b.extend_from_slice(&[sub | 1, flags]);`
        // input: seed-1
        ensure_eq!(
            value.to_bytes().as_deref(),
            Ok(canonical(bytes).as_slice()),
            "RFC 8684 section 3: written back with reserved bits zero"
        );
    }

    Ok(())
}

/// A value of any subtype: it writes as the figures say, and reads back as
/// itself.
fn write(value: &MptcpOption) -> Result<(), Why> {
    let written = value.to_bytes();
    if let Ok(bytes) = &written {
        // mutant: src/stdlib/protocols/mptcp.rs:write `address_ids.len() > MAX_REMOVE_IDS` -> `address_ids.len() > MAX_REMOVE_IDS + 3`
        // input: seed-4
        ensure!(bytes.len() + 2 <= MAX_LEN, "an option fits a TCP header");
    }
    // mutant: src/stdlib/protocols/mptcp.rs:write `if c.version == 0 && !matches!(c.keys, Keys::Sender(_) | Keys::Both { .. }) {` -> `if false {`
    // input: seed-1
    // mutant: src/stdlib/protocols/mptcp.rs:write `b.extend_from_slice(&[sub | u8::from(a.hmac.is_none()), a.address_id]);` -> `b.extend_from_slice(&[sub | u8::from(a.hmac.is_some()), a.address_id]);`
    // input: seed-11
    ensure_eq!(
        written,
        encode(value),
        "RFC 8684 figures: the option written"
    );
    if let Ok(bytes) = &written {
        // mutant: src/stdlib/protocols/mptcp.rs:parse `if length != 12 {` -> `if length != 11 {`
        // input: seed-3
        ensure_eq!(
            MptcpOption::parse(bytes).as_ref(),
            Ok(value),
            "decode of encode is the value"
        );
    }

    Ok(())
}

/// Serial order, advance, and the expansion of a 4-octet DSN.
fn serial(near: u64, low: u32, other: u64) -> Result<(), Why> {
    let n = DataSequence::new(near);
    // mutant: src/stdlib/protocols/mptcp.rs:offset_from `(distance != i64::MIN).then_some(distance)` -> `Some(distance)`
    // input: seed-6
    ensure_eq!(
        DataSequence::new(other).offset_from(n),
        serial_offset(other, near),
        "RFC 1982: the serial distance, none at 2^63"
    );
    // mutant: src/stdlib/protocols/mptcp.rs:at_or_before `.is_some_and(|distance| distance <= 0)` -> `.is_some_and(|distance| distance < 0)`
    // input: seed-10
    ensure_eq!(
        DataSequence::new(other).at_or_before(n),
        serial_offset(other, near).is_some_and(|d| d <= 0),
        "RFC 1982: at or before"
    );
    let step = other >> 1;
    // mutant: src/stdlib/protocols/mptcp.rs:advance `Self(self.0.wrapping_add(bytes))` -> `Self(self.0.wrapping_add(bytes | 1))`
    // input: seed-10
    ensure_eq!(
        n.advance(step).to_bits(),
        near.wrapping_add(step),
        "RFC 1982 section 3.1: addition modulo 2^64"
    );
    // mutant: src/stdlib/protocols/mptcp.rs:expand `let distance = low.wrapping_sub(self.short()) as i32;` -> `let distance = low.wrapping_sub(self.short()).wrapping_sub(1) as i32;`
    // input: seed-6
    ensure_eq!(
        n.expand(Sequence::Short(low)).to_bits(),
        expand(near, low),
        "RFC 8684 3.3.1: a 4-octet DSN expanded near the expected one"
    );
    // mutant: src/stdlib/protocols/mptcp.rs:expand `Sequence::Long(full) => full,` -> `Sequence::Long(full) => Self(full.0 ^ 1),`
    // input: seed-0
    ensure_eq!(
        n.expand(Sequence::Long(DataSequence::new(other))).to_bits(),
        other,
        "an 8-octet DSN is already full"
    );

    Ok(())
}

/// The token, IDSN and join HMAC of a key.
fn keys(key: u64, peer: u64, r_own: u32, r_peer: u32) -> Result<(), Why> {
    let digest = sha256(&key.to_be_bytes());
    // mutant: src/stdlib/protocols/mptcp.rs:token `u32::from_be_bytes([d[0], d[1], d[2], d[3]])` -> `u32::from_be_bytes([d[1], d[2], d[3], d[4]])`
    // input: seed-6
    ensure_eq!(
        token(key),
        be32(&digest, 0),
        "RFC 8684 3.1: the token is the high 32 bits of SHA-256(key)"
    );
    // mutant: src/stdlib/protocols/mptcp.rs:idsn `low.copy_from_slice(&d[24..]);` -> `low.copy_from_slice(&d[..8]);`
    // input: seed-6
    ensure_eq!(
        idsn(key).to_bits(),
        be64(&digest, 24),
        "RFC 8684 3.1: the IDSN is the low 64 bits of SHA-256(key)"
    );
    let mut hmac_key = key.to_be_bytes().to_vec();
    hmac_key.extend_from_slice(&peer.to_be_bytes());
    let mut message = r_own.to_be_bytes().to_vec();
    message.extend_from_slice(&r_peer.to_be_bytes());
    let mac = hmac_sha256(&hmac_key, &message);
    // mutant: src/stdlib/protocols/mptcp.rs:join_hmac `message[..4].copy_from_slice(&own_random.to_be_bytes());` -> `message[..4].copy_from_slice(&peer_random.to_be_bytes());`
    // input: seed-6
    ensure_eq!(
        join_hmac(key, peer, r_own, r_peer),
        mac,
        "RFC 8684 3.2: HMAC-SHA256(Key-own || Key-peer, R-own || R-peer)"
    );
    // The truncated forms the SYN/ACK and third ACK carry read back as
    // the leftmost 64 and 160 bits.
    for join in [
        Join::SynAck {
            backup: false,
            address_id: 0,
            hmac: mac[..8].try_into().unwrap(),
            random: r_own,
        },
        Join::Ack {
            hmac: mac[..20].try_into().unwrap(),
        },
    ] {
        let Ok(bytes) = MptcpOption::Join(join).to_bytes() else {
            fail!("RFC 8684 3.2: a join with a truncated HMAC writes");
        };
        // mutant: src/stdlib/protocols/mptcp.rs:parse `24 => {` -> `24 => { r.skip(1).map_err(short)?;`
        // input: seed-0
        ensure_eq!(
            MptcpOption::parse(&bytes),
            Ok(MptcpOption::Join(join)),
            "RFC 8684 3.2: the truncated HMAC survives the codec"
        );
    }

    Ok(())
}

/// The DSS checksum over any data.
fn checksum(near: u64, ssn: u32, length: u16, covered: &[u8]) -> Result<(), Why> {
    // mutant: src/stdlib/protocols/mptcp.rs:dss_checksum `header[12..14].copy_from_slice(&data_level_length.to_be_bytes());` -> `header[12..14].copy_from_slice(&data_level_length.to_le_bytes());`
    // input: seed-6
    ensure_eq!(
        dss_checksum(DataSequence::new(near), ssn, length, covered),
        dss_sum(near, ssn, length, covered),
        "RFC 8684 3.3.1: the DSS checksum"
    );

    Ok(())
}

pub fn run(data: &[u8]) {
    spec::run(&Mptcp, data);
}

//! The binary packet protocol (RFC 4253 section 6): framing one payload into
//! an unencrypted packet with its MAC, and opening one decrypted packet.
//!
//! The cipher is not here. A sender seals the packet in place and encrypts
//! it; a receiver decrypts a whole packet and opens it. The MAC is a trait
//! parameter: every theorem about this module holds for any implementation
//! that computes `MAC(key, sequence_number || unencrypted_packet)` (RFC 4253
//! section 6.4).

use fictionet_codec::parse::Span;

/// The `packet_length` and `padding_length` fields: 5 bytes (RFC 4253 section 6).
pub const HEADER_LEN: usize = 5;

/// "There MUST be at least four bytes of padding" (RFC 4253 section 6).
pub const MIN_PADDING: u64 = 4;

/// The padding length is one byte: at most 255 (RFC 4253 section 6).
pub const MAX_PADDING: u64 = 255;

/// "The minimum size of a packet is 16 (or the cipher block size, whichever
/// is larger) bytes (plus 'mac')" (RFC 4253 section 6).
pub const MIN_PACKET: u64 = 16;

/// The alignment floor: "the length ... MUST be a multiple of the cipher
/// block size or 8, whichever is larger" (RFC 4253 section 6).
pub const MIN_ALIGN: u64 = 8;

/// One more than the largest `packet_length`: it is a uint32.
const LENGTH_LIMIT: u64 = 0x1_0000_0000;

/// The MAC of one direction in one key epoch, keyed: `mac = MAC(key,
/// sequence_number || unencrypted_packet)` (RFC 4253 section 6.4).
pub trait PacketMac {
    /// Write the MAC of `bytes` under `sequence` into `tag`, whose length is
    /// the framing's MAC length.
    fn sign(&self, sequence: u32, bytes: &[u8], tag: &mut [u8]);
    /// Whether `tag` is the MAC of `bytes` under `sequence`.
    fn check(&self, sequence: u32, bytes: &[u8], tag: &[u8]) -> bool;
}

/// MAC "none": the empty tag (RFC 4253 section 6.4, the initial epoch).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoMac;

impl PacketMac for NoMac {
    fn sign(&self, _sequence: u32, _bytes: &[u8], _tag: &mut [u8]) {}

    fn check(&self, _sequence: u32, _bytes: &[u8], tag: &[u8]) -> bool {
        tag.is_empty()
    }
}

/// The framing of one direction in one key epoch: the cipher block size (0
/// for a stream cipher) and the MAC length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Framing {
    /// Cipher block size in bytes. A stream cipher can use zero.
    pub block: usize,
    /// Length of the trailing MAC tag in bytes.
    pub mac_len: usize,
}

impl Framing {
    /// Cipher "none", MAC "none" (RFC 4253 sections 6, 6.4).
    pub const INITIAL: Self = Self {
        block: 8,
        mac_len: 0,
    };
}

/// The packet alignment: the block size or 8, whichever is larger.
#[must_use]
pub const fn align(framing: &Framing) -> u64 {
    let block = framing.block as u64;
    if block < MIN_ALIGN { MIN_ALIGN } else { block }
}

/// The smallest packet size: 16 or the block size, whichever is larger.
const fn smallest(framing: &Framing) -> u64 {
    let block = framing.block as u64;
    if block < MIN_PACKET {
        MIN_PACKET
    } else {
        block
    }
}

/// The shortest packet for `payload` bytes before alignment: at least four
/// bytes of padding, and at least the smallest packet size.
const fn floor(framing: &Framing, payload: u64) -> u64 {
    let total = payload + HEADER_LEN as u64 + MIN_PADDING;
    let least = smallest(framing);
    if total < least { least } else { total }
}

/// The least multiple of `step` that is at least `total`.
const fn round_up(total: u64, step: u64) -> u64 {
    let over = total % step;
    if over == 0 {
        total
    } else {
        total + (step - over)
    }
}

/// Returns the shortest unencrypted packet length for the payload.
///
/// Returns `None` if the payload cannot fit within `peer_max` bytes,
/// including the MAC.
#[must_use]
pub const fn packet_len(framing: &Framing, peer_max: usize, payload_len: usize) -> Option<usize> {
    let payload = payload_len as u64;
    if payload >= LENGTH_LIMIT {
        return None;
    }
    let total = round_up(floor(framing, payload), align(framing));
    if total - payload - HEADER_LEN as u64 > MAX_PADDING {
        return None;
    }
    if total - 4 >= LENGTH_LIMIT {
        return None;
    }
    let max = peer_max as u64;
    if total > max {
        return None;
    }
    if framing.mac_len as u64 > max - total {
        return None;
    }
    Some(total as usize)
}

/// Bounds a received packet before collecting its body.
///
/// `packet_length` is the decrypted four-byte header field; the returned length includes that
/// field and excludes the MAC. Reject lengths that cannot contain the
/// padding-length byte, violate cipher alignment, or exceed `limit` with
/// the MAC included (RFC 4253 sections 6 and 6.1).
///
/// This does not authenticate the header. The completed decrypted packet
/// and its MAC must still pass `open` before any payload is delivered.
#[must_use]
pub fn received_len(framing: &Framing, limit: usize, packet_length: u32) -> Option<usize> {
    let total = u64::from(packet_length) + 4;
    if total < HEADER_LEN as u64 {
        return None;
    }
    if total % align(framing) != 0 {
        return None;
    }
    if total > limit as u64 {
        return None;
    }
    if framing.mac_len as u64 > limit as u64 - total {
        return None;
    }
    Some(total as usize)
}

/// Seals one packet in place.
///
/// `bytes` holds the payload at offset 5 and the
/// padding pool right after it: the padding is the start of the pool. Writes
/// `packet_length` and `padding_length` into the first five bytes and the MAC
/// into `tag`, and returns the length of the unencrypted packet. `None`
/// when no packet within `peer_max` carries the payload (`packet_len`), when
/// `bytes` cannot hold the padding, or when `tag` is not the MAC length.
pub fn seal<M: PacketMac>(
    framing: &Framing,
    mac: &M,
    peer_max: usize,
    sequence: u32,
    bytes: &mut [u8],
    payload_len: usize,
    tag: &mut [u8],
) -> Option<usize> {
    let Some(total) = packet_len(framing, peer_max, payload_len) else {
        return None;
    };
    if bytes.len() < total {
        return None;
    }
    if tag.len() != framing.mac_len {
        return None;
    }
    let length = (total - 4) as u32;
    bytes[0] = (length / 0x100_0000) as u8;
    bytes[1] = (length / 0x1_0000) as u8;
    bytes[2] = (length / 0x100) as u8;
    bytes[3] = length as u8;
    bytes[4] = (total - HEADER_LEN - payload_len) as u8;
    mac.sign(sequence, &bytes[..total], tag);
    Some(total)
}

/// Opens one decrypted packet and checks its MAC.
///
/// Returns the payload's span in `bytes`,
/// or `None` when the packet is refused. A packet is refused when it is
/// shorter than its header, when `packet_length` is not the rest of the
/// packet, when `padding_length` exceeds what follows the header, when it is
/// not aligned ("This constraint MUST be enforced, even when using stream
/// ciphers"), when packet and MAC exceed `limit`, or when the MAC does not
/// match (RFC 4253 sections 6, 6.4). The padding and minimum size rules bind
/// senders and are not checked.
pub fn open<M: PacketMac>(
    framing: &Framing,
    mac: &M,
    limit: usize,
    sequence: u32,
    bytes: &[u8],
    tag: &[u8],
) -> Option<Span> {
    let total = bytes.len();
    if total < HEADER_LEN {
        return None;
    }
    let length = u64::from(bytes[0]) * 0x100_0000
        + u64::from(bytes[1]) * 0x1_0000
        + u64::from(bytes[2]) * 0x100
        + u64::from(bytes[3]);
    if length + 4 != total as u64 {
        return None;
    }
    let padding = bytes[4] as usize;
    if padding > total - HEADER_LEN {
        return None;
    }
    if !(total as u64).is_multiple_of(align(framing)) {
        return None;
    }
    if tag.len() != framing.mac_len {
        return None;
    }
    if total > limit {
        return None;
    }
    if tag.len() > limit - total {
        return None;
    }
    if !mac.check(sequence, bytes, tag) {
        return None;
    }
    Some(Span {
        start: HEADER_LEN,
        end: total - padding,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    #[test]
    fn receive_length_bounds_untrusted_header() {
        let framing = Framing {
            block: 16,
            mac_len: 20,
        };
        assert_eq!(received_len(&framing, 35000, 0), None);
        assert_eq!(received_len(&framing, 35000, 13), None);
        assert_eq!(received_len(&framing, 35000, u32::MAX), None);
        assert_eq!(received_len(&framing, 36, 12), Some(16));
        assert_eq!(received_len(&framing, 35, 12), None);
        assert_eq!(
            received_len(
                &Framing {
                    block: 8,
                    mac_len: usize::MAX
                },
                35000,
                12
            ),
            None
        );
    }

    #[test]
    fn receive_length_accepts_required_payloads() {
        for block in [8, 16] {
            for mac_len in [0, 12, 16, 20] {
                let framing = Framing { block, mac_len };
                for payload in [0, 1, 31, 1024, 32768] {
                    let total = packet_len(&framing, 35000, payload).unwrap();
                    assert_eq!(
                        received_len(
                            &framing,
                            35000,
                            u32::try_from(total - 4).expect("test packet length fits u32")
                        ),
                        Some(total)
                    );
                }
            }
        }
    }

    /// A MAC whose tag is the low bytes of the sequence number plus the
    /// packet's byte sum, enough to tell packets and numbers apart.
    struct SumMac;

    impl PacketMac for SumMac {
        fn sign(&self, sequence: u32, packet: &[u8], tag: &mut [u8]) {
            let sum = packet
                .iter()
                .fold(sequence, |a, b| a.wrapping_add(u32::from(*b)));
            for (i, t) in tag.iter_mut().enumerate() {
                *t = sum.to_le_bytes()[i % 4];
            }
        }

        fn check(&self, sequence: u32, packet: &[u8], tag: &[u8]) -> bool {
            let mut want = vec![0; tag.len()];
            self.sign(sequence, packet, &mut want);
            want == tag
        }
    }

    fn sealed(framing: &Framing, payload: &[u8], sequence: u32) -> (Vec<u8>, Vec<u8>) {
        let mut packet = vec![0u8; HEADER_LEN];
        packet.extend_from_slice(payload);
        packet.extend((0..255u8).map(|i| i ^ 0x5a));
        let mut tag = vec![0u8; framing.mac_len];
        let total = seal(
            framing,
            &SumMac,
            35000,
            sequence,
            &mut packet,
            payload.len(),
            &mut tag,
        )
        .expect("a packet carries the payload");
        packet.truncate(total);
        (packet, tag)
    }

    #[test]
    fn sealed_packets_follow_the_sender_rules_and_open() {
        for block in [0, 8, 16, 32] {
            for mac_len in [0, 12, 20, 32] {
                let framing = Framing { block, mac_len };
                for len in [0u32, 1, 2, 3, 6, 7, 11, 15, 16, 17, 100, 1000, 32768] {
                    let payload: Vec<u8> = (0..len).map(|i| (i * 7).to_le_bytes()[0]).collect();
                    let (packet, tag) = sealed(&framing, &payload, 9);
                    let padding = usize::from(packet[4]);
                    assert!(padding >= 4);
                    assert_eq!(packet.len() % block.max(8), 0);
                    assert!(packet.len() >= block.max(16));
                    assert!(padding < block.max(8) + 4 || packet.len() == block.max(16));
                    assert_eq!(
                        usize::try_from(u32::from_be_bytes([
                            packet[0], packet[1], packet[2], packet[3]
                        ]))
                        .expect("test packet length fits usize"),
                        packet.len() - 4
                    );
                    let span = open(&framing, &SumMac, 35000, 9, &packet, &tag).expect("opens");
                    assert_eq!(packet[span.start..span.end], payload[..]);
                    assert!(
                        open(&framing, &SumMac, 35000, 10, &packet, &tag).is_none() || mac_len == 0
                    );
                }
            }
        }
    }

    #[test]
    fn open_refuses_broken_packets() {
        let framing = Framing {
            block: 16,
            mac_len: 20,
        };
        let (packet, tag) = sealed(&framing, b"hello", 3);
        assert!(open(&framing, &SumMac, 35000, 3, &packet, &tag).is_some());
        assert!(open(&framing, &SumMac, packet.len() + 19, 3, &packet, &tag).is_none());
        assert!(
            open(
                &framing,
                &SumMac,
                35000,
                3,
                &packet[..packet.len() - 16],
                &tag
            )
            .is_none()
        );
        assert!(open(&framing, &SumMac, 35000, 3, &packet, &tag[..19]).is_none());
        let mut bad = packet.clone();
        bad[4] = u8::try_from(packet.len() - 4).expect("test padding fits u8");
        assert!(open(&framing, &SumMac, 35000, 3, &bad, &tag).is_none());
        let mut bad = packet.clone();
        bad[3] ^= 1;
        assert!(open(&framing, &SumMac, 35000, 3, &bad, &tag).is_none());
        assert!(open(&framing, &SumMac, 35000, 3, &packet[..4], &tag).is_none());
    }

    #[test]
    fn no_packet_carries_what_does_not_fit() {
        let framing = Framing {
            block: 8,
            mac_len: 20,
        };
        assert!(packet_len(&framing, 35000, 32768).is_some());
        assert!(packet_len(&framing, 100, 90).is_none());
        assert!(packet_len(&framing, usize::MAX, (1usize << 32) - 5).is_none());
        let big = Framing {
            block: 256,
            mac_len: 0,
        };
        assert!(packet_len(&big, usize::MAX, 0).is_some());
        let huge = Framing {
            block: 512,
            mac_len: 0,
        };
        assert!(packet_len(&huge, usize::MAX, 0).is_none());
    }
}

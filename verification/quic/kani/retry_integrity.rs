//! Retry integrity per version in the rustls adapter
//!
//! Compiled into `crypto/rustls.rs` under `cfg(kani)`. The harnesses call
//! the production `interpret_version`, `retry_integrity`, `retry_tag` and
//! `is_valid_retry` for every 32-bit version. The known answers in
//! `packet/rfc9369_vectors.rs` check one version 2 Retry and both version 2
//! Initial packets, and `packet.rs`'s `header_encoding` a version 1 Initial;
//! these harnesses cover what single samples cannot: the drafts, versions
//! the engine does not run, and the agreement of key schedule and type bits.
//!
//! The expected keys and nonces are copied from the RFCs, not from the
//! code: RFC 9001 section 5.8 and RFC 9369 section 3.3.3.

use super::*;
use crate::version::{is_known, TypeBits, QUIC_V1, QUIC_V2};

/// RFC 9001 section 5.8
const RETRY_KEY_V1: [u8; 16] = [
    0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e,
];
const RETRY_NONCE_V1: [u8; 12] = [
    0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb,
];
/// RFC 9369 section 3.3.3
const RETRY_KEY_V2: [u8; 16] = [
    0x8f, 0xb4, 0xb0, 0x1b, 0x56, 0xac, 0x48, 0xe2, 0x60, 0xfb, 0xcb, 0xce, 0xad, 0x7c, 0xcc, 0x92,
];
const RETRY_NONCE_V2: [u8; 12] = [
    0xd8, 0x69, 0x69, 0xbc, 0x2d, 0x7c, 0x6d, 0x99, 0x90, 0xef, 0xb0, 0x4a,
];

const CID: [u8; 8] = [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08];

/// A Retry's integrity tag uses the key and nonce of the Retry's own
/// version, and a version the engine does not run has none. The adapter
/// runs version two's key schedule for exactly the version whose Long
/// Header type bits are version two's, so packet types and protection never
/// disagree on a version.
#[kani::proof]
fn retry_integrity_and_type_bits_follow_the_version() {
    let version: u32 = kani::any();
    let interpreted = interpret_version(version);
    assert_eq!(interpreted.is_ok(), is_known(version));
    assert_eq!(
        matches!(interpreted, Ok(Version::V2)),
        TypeBits::of(version) == TypeBits::V2
    );
    let integrity = interpreted.ok().and_then(retry_integrity);
    match version {
        QUIC_V2 => assert_eq!(integrity, Some((RETRY_NONCE_V2, RETRY_KEY_V2))),
        QUIC_V1 | 0xff00_0021..=0xff00_0022 => {
            assert_eq!(integrity, Some((RETRY_NONCE_V1, RETRY_KEY_V1)))
        }
        0xff00_001d..=0xff00_0020 => {
            let (nonce, key) = integrity.unwrap();
            assert!(nonce != RETRY_NONCE_V1 && nonce != RETRY_NONCE_V2);
            assert!(key != RETRY_KEY_V1 && key != RETRY_KEY_V2);
        }
        _ => assert_eq!(integrity, None),
    }
}

/// Neither Retry function reaches the cipher for a version the engine does
/// not run: a Retry in such a version is never valid and gets no tag.
#[kani::proof]
fn a_retry_in_an_unknown_version_is_never_valid() {
    let version: u32 = kani::any();
    kani::assume(!is_known(version));
    // A Retry Pseudo-Packet: the Original Destination Connection ID with
    // its length, a first byte and a tag's worth of anything.
    let mut pseudo_packet = [0; 1 + CID.len() + 1 + 16];
    pseudo_packet[0] = CID.len() as u8;
    pseudo_packet[1..=CID.len()].copy_from_slice(&CID);
    pseudo_packet[CID.len() + 1] = 0xf0;
    let tag_start = pseudo_packet.len() - 16;
    assert!(retry_tag(version, &pseudo_packet[..tag_start]).is_none());
    assert!(!is_valid_retry(version, &mut pseudo_packet));
}

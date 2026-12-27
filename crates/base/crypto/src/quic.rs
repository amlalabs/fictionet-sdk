//! The QUIC key schedule and packet protection steps (RFC 9001), for QUIC
//! version 1 and version 2 (RFC 9369).

use crate::{Aead, Aes128Gcm, Error, Sha256};
use fictionet_kdf::IncrementalHash;

/// A QUIC version. The versions differ in their Initial salt, their key
/// labels and their Retry key and nonce.
#[derive(Clone, Copy)]
pub enum Version {
    /// QUIC version 1 (RFC 9000).
    V1,
    /// QUIC version 2 (RFC 9369).
    V2,
}

impl Version {
    const fn initial_salt(self) -> [u8; 20] {
        // RFC 9001 section 5.2 and RFC 9369 section 3.3.1.
        match self {
            Self::V1 => [
                0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17, 0x9a, 0xe6, 0xa4, 0xc8,
                0x0c, 0xad, 0xcc, 0xbb, 0x7f, 0x0a,
            ],
            Self::V2 => [
                0x0d, 0xed, 0xe3, 0xde, 0xf7, 0x00, 0xa6, 0xdb, 0x81, 0x93, 0x81, 0xbe, 0x6e, 0x26,
                0x9d, 0xcb, 0xf9, 0xbd, 0x2e, 0xd9,
            ],
        }
    }

    const fn labels(self) -> [&'static [u8]; 4] {
        // RFC 9001 sections 5.1, 5.4, 6.1 and RFC 9369 section 3.3.2.
        match self {
            Self::V1 => [b"quic key", b"quic iv", b"quic hp", b"quic ku"],
            Self::V2 => [b"quicv2 key", b"quicv2 iv", b"quicv2 hp", b"quicv2 ku"],
        }
    }

    const fn retry_parameters(self) -> ([u8; 16], [u8; 12]) {
        // RFC 9001 section 5.8 and RFC 9369 section 3.3.3.
        match self {
            Self::V1 => (
                [
                    0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3,
                    0x68, 0xc8, 0x4e,
                ],
                [
                    0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb,
                ],
            ),
            Self::V2 => (
                [
                    0x8f, 0xb4, 0xb0, 0x1b, 0x56, 0xac, 0x48, 0xe2, 0x60, 0xfb, 0xcb, 0xce, 0xad,
                    0x7c, 0xcc, 0x92,
                ],
                [
                    0xd8, 0x69, 0x69, 0xbc, 0x2d, 0x7c, 0x6d, 0x99, 0x90, 0xef, 0xb0, 0x4a,
                ],
            ),
        }
    }
}

/// Returns the client and server Initial secrets, in that order, derived
/// from the client's first Destination Connection ID (RFC 9001 section 5.2).
///
/// # Errors
///
/// [`Error::Length`] when `destination_id` is longer than 20 bytes.
pub fn initial_secrets(
    version: Version,
    destination_id: &[u8],
) -> Result<([u8; 32], [u8; 32]), Error> {
    if destination_id.len() > 20 {
        return Err(Error::Length);
    }
    let mut initial = [0; 32];
    fictionet_kdf::hkdf_extract::<Sha256>(
        Some(&version.initial_salt()),
        destination_id,
        &mut initial,
    );
    let mut client = [0; 32];
    let mut server = [0; 32];
    fictionet_kdf::expand_label::<Sha256>(&initial, b"client in", &[], &mut client)
        .map_err(|_| Error::Length)?;
    fictionet_kdf::expand_label::<Sha256>(&initial, b"server in", &[], &mut server)
        .map_err(|_| Error::Length)?;
    Ok((client, server))
}

type PacketKeys<const KEY: usize> = ([u8; KEY], [u8; 12], [u8; KEY]);

/// Returns the packet protection key, IV and header protection key, in that
/// order, derived from a traffic `secret` (RFC 9001 section 5.1).
///
/// # Errors
///
/// [`Error::Length`] when `secret` is not `H::OUT` bytes long or `KEY` is
/// longer than HKDF can expand, 255 digests.
pub fn packet_keys<H: IncrementalHash, const KEY: usize>(
    version: Version,
    secret: &[u8],
) -> Result<PacketKeys<KEY>, Error> {
    if secret.len() != H::OUT {
        return Err(Error::Length);
    }
    let [key_label, iv_label, hp_label, _] = version.labels();
    let mut key = [0; KEY];
    let mut iv = [0; 12];
    let mut hp = [0; KEY];
    fictionet_kdf::expand_label::<H>(secret, key_label, &[], &mut key)
        .map_err(|_| Error::Length)?;
    fictionet_kdf::expand_label::<H>(secret, iv_label, &[], &mut iv).map_err(|_| Error::Length)?;
    fictionet_kdf::expand_label::<H>(secret, hp_label, &[], &mut hp).map_err(|_| Error::Length)?;
    Ok((key, iv, hp))
}

/// Writes the traffic secret for the next key phase into `out`
/// (RFC 9001 section 6.1).
///
/// # Errors
///
/// [`Error::Length`] when `secret` or `out` is not `H::OUT` bytes long.
pub fn next_secret<H: IncrementalHash>(
    version: Version,
    secret: &[u8],
    out: &mut [u8],
) -> Result<(), Error> {
    if secret.len() != H::OUT || out.len() != H::OUT {
        return Err(Error::Length);
    }
    let [_, _, _, label] = version.labels();
    fictionet_kdf::expand_label::<H>(secret, label, &[], out).map_err(|_| Error::Length)
}

/// Returns the AEAD nonce for a packet: the IV XOR the packet number,
/// left-padded to 12 bytes (RFC 9001 section 5.3).
#[must_use]
pub const fn nonce(iv: &[u8; 12], packet_number: u64) -> [u8; 12] {
    let mut out = [0; 12];
    fictionet_kdf::xor_nonce(iv, packet_number, &mut out);
    out
}

/// Applies header protection (RFC 9001 section 5.4.1) to `packet`.
///
/// The packet number starts at `pn_offset`, and `mask` comes from
/// [`crate::HeaderProtection::header_mask`]. It masks the low four bits of a long header's
/// first byte or five of a short one's, and the packet number bytes, whose
/// count it reads from the first byte before masking it.
///
/// # Errors
///
/// [`Error::Length`] when `pn_offset` is 0, or `packet` ends before
/// `pn_offset + 20`, the end of the sample.
pub fn protect_header(mask: &[u8; 5], packet: &mut [u8], pn_offset: usize) -> Result<(), Error> {
    // RFC 9001 section 5.4.2: sample the 16 bytes at pn_offset + 4.
    let offset = pn_offset.checked_sub(1).ok_or(Error::Length)?;
    let (first, rest) = packet.split_first_mut().ok_or(Error::Length)?;
    let tail = rest.get_mut(offset..).ok_or(Error::Length)?;
    if tail.len() < 20 {
        return Err(Error::Length);
    }
    let length = usize::from(*first & 0x03) + 1;
    *first ^= mask[0] & if *first & 0x80 != 0 { 0x0f } else { 0x1f };
    for (byte, value) in tail.iter_mut().take(length).zip(mask.iter().skip(1)) {
        *byte ^= value;
    }
    Ok(())
}

/// Removes header protection from `packet`, the reverse of
/// [`protect_header`]: it unmasks the first byte, reads the packet number
/// length from it, unmasks that many packet number bytes and returns the
/// length.
///
/// # Errors
///
/// [`Error::Length`] when `pn_offset` is 0, or `packet` ends before
/// `pn_offset + 20`, the end of the sample.
pub fn unprotect_header(
    mask: &[u8; 5],
    packet: &mut [u8],
    pn_offset: usize,
) -> Result<usize, Error> {
    // RFC 9001 section 5.4.2: sample the 16 bytes at pn_offset + 4.
    let offset = pn_offset.checked_sub(1).ok_or(Error::Length)?;
    let (first, rest) = packet.split_first_mut().ok_or(Error::Length)?;
    let tail = rest.get_mut(offset..).ok_or(Error::Length)?;
    if tail.len() < 20 {
        return Err(Error::Length);
    }
    *first ^= mask[0] & if *first & 0x80 != 0 { 0x0f } else { 0x1f };
    let length = usize::from(*first & 0x03) + 1;
    for (byte, value) in tail.iter_mut().take(length).zip(mask.iter().skip(1)) {
        *byte ^= value;
    }
    Ok(length)
}

/// Returns the Retry Integrity Tag over the Retry pseudo-packet
/// (RFC 9001 section 5.8).
///
/// # Errors
///
/// Passes on an error from the AES-128-GCM key setup or seal. It does not
/// happen: the key is a fixed 16 bytes and there is no plaintext.
pub fn retry_tag(version: Version, pseudo_packet: &[u8]) -> Result<[u8; 16], Error> {
    let (key, nonce) = version.retry_parameters();
    let mut tag = [0; 16];
    Aes128Gcm::new_from_slice(&key)?.encrypt_in_place_detached(
        &nonce,
        pseudo_packet,
        &mut [],
        &mut tag,
    )?;
    Ok(tag)
}

/// Checks a Retry Integrity Tag against the Retry pseudo-packet
/// (RFC 9001 section 5.8).
///
/// # Errors
///
/// [`Error::Tag`] when the tag does not match.
pub fn verify_retry_tag(
    version: Version,
    pseudo_packet: &[u8],
    tag: &[u8; 16],
) -> Result<(), Error> {
    let (key, nonce) = version.retry_parameters();
    Aes128Gcm::new_from_slice(&key)?.decrypt_in_place_detached(&nonce, pseudo_packet, &mut [], tag)
}

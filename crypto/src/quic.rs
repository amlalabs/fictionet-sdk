use crate::{Aead, Aes128Gcm, Error, Hash, Sha256, tls13};

#[derive(Clone, Copy)]
pub enum Version {
    V1,
    V2,
}

impl Version {
    fn initial_salt(self) -> [u8; 20] {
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

    fn labels(self) -> [&'static [u8]; 4] {
        // RFC 9001 sections 5.1, 5.4, 6.1 and RFC 9369 section 3.3.2.
        match self {
            Self::V1 => [b"quic key", b"quic iv", b"quic hp", b"quic ku"],
            Self::V2 => [b"quicv2 key", b"quicv2 iv", b"quicv2 hp", b"quicv2 ku"],
        }
    }

    fn retry_parameters(self) -> ([u8; 16], [u8; 12]) {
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

pub fn initial_secrets(
    version: Version,
    destination_id: &[u8],
) -> Result<([u8; 32], [u8; 32]), Error> {
    if destination_id.len() > 20 {
        return Err(Error::Length);
    }
    let initial = Sha256::hkdf_extract(&version.initial_salt(), destination_id);
    let mut client = [0; 32];
    let mut server = [0; 32];
    tls13::expand_label::<Sha256>(&initial, b"client in", &[], &mut client)?;
    tls13::expand_label::<Sha256>(&initial, b"server in", &[], &mut server)?;
    Ok((client, server))
}

type PacketKeys<const KEY: usize> = ([u8; KEY], [u8; 12], [u8; KEY]);

pub fn packet_keys<H: Hash, const KEY: usize>(
    version: Version,
    secret: &H::Out,
) -> Result<PacketKeys<KEY>, Error> {
    let [key_label, iv_label, hp_label, _] = version.labels();
    let mut key = [0; KEY];
    let mut iv = [0; 12];
    let mut hp = [0; KEY];
    tls13::expand_label::<H>(secret.as_ref(), key_label, &[], &mut key)?;
    tls13::expand_label::<H>(secret.as_ref(), iv_label, &[], &mut iv)?;
    tls13::expand_label::<H>(secret.as_ref(), hp_label, &[], &mut hp)?;
    Ok((key, iv, hp))
}

pub fn next_secret<H: Hash>(version: Version, secret: &H::Out) -> Result<H::Out, Error> {
    let [_, _, _, label] = version.labels();
    let mut out = H::ZERO;
    tls13::expand_label::<H>(secret.as_ref(), label, &[], out.as_mut())?;
    Ok(out)
}

pub fn nonce(iv: &[u8; 12], packet_number: u64) -> [u8; 12] {
    // RFC 9001 section 5.3: left-pad the packet number to the 12-byte IV.
    let mut out = *iv;
    for (byte, counter) in out.iter_mut().skip(4).zip(packet_number.to_be_bytes()) {
        *byte ^= counter;
    }
    out
}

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

pub fn retry_tag(version: Version, pseudo_packet: &[u8]) -> Result<[u8; 16], Error> {
    let (key, nonce) = version.retry_parameters();
    let mut tag = [0; 16];
    Aes128Gcm::new(&key)?.seal(&nonce, pseudo_packet, &mut [], &mut tag)?;
    Ok(tag)
}

pub fn verify_retry_tag(
    version: Version,
    pseudo_packet: &[u8],
    tag: &[u8; 16],
) -> Result<(), Error> {
    let (key, nonce) = version.retry_parameters();
    Aes128Gcm::new(&key)?.open(&nonce, pseudo_packet, &mut [], tag)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn header_unprotection_is_bounded() {
    let mut packet: [u8; 64] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= 64);
    let offset: usize = kani::any();
    let mask: [u8; 5] = kani::any();
    if let Some(packet) = packet.get_mut(..length) {
        match unprotect_header(&mask, packet, offset) {
            Ok(length) => {
                assert!((1..=4).contains(&length));
            }
            Err(error) => {
                assert!(error == Error::Length);
            }
        }
    }
}

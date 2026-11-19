//! RFC 9001 Appendix A through the engine's own packet protection.
//!
//! The ciphers and the key schedule come from `fictionet-crypto`, which
//! checks them against the same appendix. These tests check what the
//! engine adds: the nonce, the header protection sample and mask, the
//! packet number decoding, and seal and open over a whole packet, with real
//! AES-128-GCM and ChaCha20-Poly1305 instead of the `testing::Mask` stand-in.

use fictionet_core::Time;
use fictionet_crypto::{
    Aead as Cipher, Aes128Gcm, ChaCha20Poly1305, Sha256,
    quic::{self, Version},
};
use fictionet_engine_quic_shape::*;

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            _ => panic!("not a hex digit"),
        })
        .collect();
    digits.chunks(2).map(|p| p[0] * 16 + p[1]).collect()
}

/// The engine's `Aead` over a cipher of the shared crypto crate, with its
/// header protection key.
struct Real<C> {
    cipher: C,
    hp: Vec<u8>,
}

impl<C: Cipher> Real<C> {
    fn new(key: &[u8], hp: &[u8]) -> Self {
        Self {
            cipher: C::new(key).unwrap(),
            hp: hp.to_vec(),
        }
    }
}

impl<C: Cipher> Aead for Real<C> {
    fn seal(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool {
        let (aad, rest) = packet.split_at_mut(header);
        let (data, tail) = rest.split_at_mut(payload);
        let mut tag = [0u8; TAG];
        let sealed = self.cipher.seal(nonce, aad, data, &mut tag).is_ok();
        tail[..TAG].copy_from_slice(&tag);
        sealed
    }

    fn open(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool {
        let (aad, rest) = packet.split_at_mut(header);
        let (data, tail) = rest.split_at_mut(payload);
        let tag: [u8; TAG] = tail[..TAG].try_into().unwrap();
        self.cipher.open(nonce, aad, data, &tag).is_ok()
    }

    fn mask(&self, sample: &[u8; SAMPLE]) -> [u8; MASK] {
        C::header_mask(&self.hp, sample).unwrap()
    }
}

fn keys<A>(aead: A, iv: [u8; NONCE]) -> Keys<A> {
    Keys {
        aead,
        iv,
        packets: 0,
        limit: u64::MAX,
    }
}

/// RFC 9001 Appendix A.5: the 1-RTT keys of the ChaCha20-Poly1305 example.
fn a5_keys() -> Keys<Real<ChaCha20Poly1305>> {
    let secret: [u8; 32] = hex("9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b")
        .try_into()
        .unwrap();
    let (key, iv, hp) = quic::packet_keys::<Sha256, 32>(Version::V1, &secret).unwrap();
    keys(Real::new(&key, &hp), iv)
}

const A5_NUMBER: u64 = 654_360_564;
const A5_PROTECTED: &str = "4cfe4189655e5cd55c41f69080575d7999c25a5bfb";

/// RFC 9001 Appendix A.5: the unprotected header 0x42 0x00bff4 (a short
/// header with an empty connection ID and a three-octet packet number),
/// the PING payload 0x01, and room for the tag.
fn a5_unprotected() -> Vec<u8> {
    let mut packet = hex("4200bff4");
    packet.push(0x01);
    packet.resize(packet.len() + TAG, 0);
    packet
}

/// RFC 9001 Appendix A.5. Every input of the example is fixed by the RFC,
/// so the engine's seal and header protection must give its exact bytes.
#[test]
fn a5_chacha20_short_header_seals_to_the_published_packet() {
    let mut keys = a5_keys();
    assert_eq!(
        nonce(&keys.iv, A5_NUMBER).to_vec(),
        hex("e0459b3474bdd0e46d417eb0")
    );
    let mut packet = a5_unprotected();
    assert!(matches!(
        seal_packet(&mut keys, &mut packet, 1, 3, 1, A5_NUMBER),
        Sealed::Done
    ));
    assert_eq!(packet, hex(A5_PROTECTED));
    assert_eq!(
        header_sample(&packet, 1).to_vec(),
        hex("5e5cd55c41f69080575d7999c25a5bfb")
    );
    assert_eq!(
        keys.aead.mask(&header_sample(&packet, 1)).to_vec(),
        hex("aefefe7d03")
    );
    assert_eq!(keys.packets, 1);
}

/// RFC 9001 Appendix A.5 read back, with RFC 9000 section 17.1 and
/// Appendix A.3: the three-octet number decodes to 654360564 from any
/// largest received number within half the 2^24 window, and the packet
/// opens to its PING frame.
#[test]
fn a5_published_packet_opens_from_anywhere_in_the_decoding_window() {
    let keys = a5_keys();
    let half = 1u64 << 23;
    for largest in [
        A5_NUMBER - 1,
        A5_NUMBER - half - 1,
        A5_NUMBER + half - 2,
        A5_NUMBER + 1000,
    ] {
        let mut packet = hex(A5_PROTECTED);
        match open_packet(&keys, &mut packet, 1, Some(largest), false) {
            Ok(opened) => {
                assert_eq!(opened.number, A5_NUMBER);
                assert_eq!(opened.start, 4);
                assert_eq!(opened.payload, 1);
                assert_eq!(opened.reserved, 0);
                assert_eq!(packet[4], 0x01);
            }
            Err(_) => panic!("the published packet did not open"),
        }
    }
}

/// RFC 9000 section 17.1 and RFC 9001 section 5.5: from a largest number
/// outside the window the packet number decodes to another value, whose
/// nonce does not authenticate, so the packet is discarded.
#[test]
fn a5_published_packet_from_outside_the_window_is_discarded() {
    let keys = a5_keys();
    for largest in [
        None,
        Some(0),
        Some(A5_NUMBER - (1 << 23) - 2),
        Some(A5_NUMBER + (1 << 23) - 1),
    ] {
        let mut packet = hex(A5_PROTECTED);
        match open_packet(&keys, &mut packet, 1, largest, false) {
            Err(Discard::Authentication) => {}
            Err(_) => panic!("discarded for another reason"),
            Ok(_) => panic!("opened with the wrong packet number"),
        }
    }
}

/// RFC 9001 section 5.5: a change to any single bit of the protected packet
/// makes it fail to unprotect, and it is discarded.
#[test]
fn a5_every_single_bit_change_is_discarded() {
    let keys = a5_keys();
    let published = hex(A5_PROTECTED);
    for byte in 0..published.len() {
        for bit in 0..8 {
            let mut packet = published.clone();
            packet[byte] ^= 1 << bit;
            if open_packet(&keys, &mut packet, 1, Some(A5_NUMBER - 1), false).is_ok() {
                panic!("a change at byte {byte} bit {bit} was accepted");
            }
        }
    }
}

/// RFC 9001 section 5.4.1: the engine's short header protection agrees with
/// the shared implementation for every packet number length, both key
/// phases, every connection ID length and both header protection ciphers,
/// and removing it gives back the clear header.
#[test]
fn short_header_protection_matches_the_shared_implementation() {
    let aes = Real::<Aes128Gcm>::new(&[0x11; 16], &[0x22; 16]);
    let chacha = Real::<ChaCha20Poly1305>::new(&[0x33; 32], &[0x44; 32]);
    for cid in 0..=CID {
        for octets in 1..=4usize {
            for phase in [0u8, 0x04] {
                let pn_offset = 1 + cid;
                let mut clear = vec![0u8; pn_offset + 4 + SAMPLE + 7];
                for (i, b) in clear.iter_mut().enumerate() {
                    *b = (i as u8).wrapping_mul(37).wrapping_add(cid as u8);
                }
                clear[0] = 0x40 | phase | (octets as u8 - 1);
                check_protection(&aes, &clear, pn_offset, octets);
                check_protection(&chacha, &clear, pn_offset, octets);
            }
        }
    }
}

fn check_protection<A: Aead>(aead: &A, clear: &[u8], pn_offset: usize, octets: usize) {
    let mut ours = clear.to_vec();
    apply_header_protection(aead, &mut ours, pn_offset, octets);
    let mut shared = clear.to_vec();
    let mask = aead.mask(&header_sample(clear, pn_offset));
    quic::protect_header(&mask, &mut shared, pn_offset).unwrap();
    assert_eq!(ours, shared);
    let header = remove_header_protection(aead, &mut ours, pn_offset);
    assert_eq!(ours, clear);
    assert_eq!(header.octets, octets);
    assert_eq!(header.key_phase, clear[0] & 0x04 != 0);
    assert_eq!(header.reserved, clear[0] & 0x18);
    let mut truncated = 0u64;
    for b in &clear[pn_offset..pn_offset + octets] {
        truncated = (truncated << 8) | *b as u64;
    }
    assert_eq!(header.truncated, truncated);
}

/// RFC 9001 section 5.3: the engine's nonce is the shared one for numbers
/// across the whole packet number range.
#[test]
fn nonce_matches_the_shared_implementation() {
    let iv: [u8; NONCE] = hex("fa044b2f42a3fd3b46fb255c").try_into().unwrap();
    let mut number = 1u64;
    while number < (1 << 62) {
        assert_eq!(nonce(&iv, number), quic::nonce(&iv, number));
        assert_eq!(nonce(&iv, number - 1), quic::nonce(&iv, number - 1));
        number = number.wrapping_mul(3).wrapping_add(1);
    }
    assert_eq!(nonce(&iv, (1 << 62) - 1), quic::nonce(&iv, (1 << 62) - 1));
}

type AesConn = Connection<Real<Aes128Gcm>>;

fn config(role: Role, local: u8, peer: u8) -> Config {
    Config {
        role,
        local_cid: [local; CID],
        local_cid_len: 8,
        peer_cid: [peer; CID],
        peer_cid_len: 8,
        local_max_ack_delay: 25,
        peer_max_ack_delay: 25,
        ack_delay_exponent: 3,
        idle_timeout: 30_000,
        active_cid_limit: 4,
        peer_bidi_limit: 4,
        peer_uni_limit: 4,
        local_bidi_limit: 4,
        local_uni_limit: 4,
        max_data_local: 1 << 20,
        max_data_peer: 1 << 20,
        max_stream_data_local: 1 << 16,
        max_stream_data_peer: 1 << 16,
        send_limits: SendLimits {
            slots: 16,
            bytes: 65536,
            segment: 16384,
            backing: 65536,
        },
        key_limit: 1 << 23,
        integrity_limit: 1 << 52,
    }
}

/// A client and a server keyed, in each direction, with the AES-128-GCM
/// keys RFC 9001 Appendix A.1 derives from the Destination Connection ID
/// 0x8394c8f03e515708. Only the keys matter to the 1-RTT path here.
fn a1_pair() -> (AesConn, AesConn) {
    let (client_secret, server_secret) =
        quic::initial_secrets(Version::V1, &hex("8394c8f03e515708")).unwrap();
    let (ck, civ, chp) = quic::packet_keys::<Sha256, 16>(Version::V1, &client_secret).unwrap();
    let (sk, siv, shp) = quic::packet_keys::<Sha256, 16>(Version::V1, &server_secret).unwrap();
    assert_eq!(ck.to_vec(), hex("1f369613dd76d5467730efcbe3b1a22d"));
    assert_eq!(sk.to_vec(), hex("cf3a5331653c364c88f0f379b6067e37"));
    let client = AesConn::new(
        &config(Role::Client, 1, 2),
        Real::new(&sk, &shp),
        siv,
        Real::new(&ck, &chp),
        civ,
    )
    .unwrap();
    let server = AesConn::new(
        &config(Role::Server, 2, 1),
        Real::new(&ck, &chp),
        civ,
        Real::new(&sk, &shp),
        siv,
    )
    .unwrap();
    (client, server)
}

/// RFC 9000 sections 2.2 and 19.8 over real AES-128-GCM: stream bytes sent
/// by one engine reach the other engine intact.
#[test]
fn a1_keys_carry_stream_data_between_engines() {
    let (mut client, mut server) = a1_pair();
    let row = client.streams.open_local(0).unwrap();
    let data: Vec<u8> = (0..1000u32).map(|i| (i % 251) as u8).collect();
    let mut packet = vec![0u8; 1200];
    let total = match client.send_stream(&mut packet, row, &data, false, Time(10)) {
        Ok(total) => total,
        Err(_) => panic!("send refused"),
    };
    packet.truncate(total);
    assert!(!packet.windows(data.len()).any(|w| w == data.as_slice()));
    let received = match server.receive(&mut packet, Time(20)) {
        Ok(received) => received,
        Err(_) => panic!("receive refused"),
    };
    assert_eq!(received.number, 0);
    assert_eq!(received.summary.stream_bytes, 1000);
    assert_eq!(server.streams.data_received, 1000);
    assert!(packet.windows(data.len()).any(|w| w == data.as_slice()));
}

/// RFC 9001 sections 5.5 and 6.6 over real AES-128-GCM: a packet with a
/// changed bit fails authentication, is discarded without changing the
/// stream state, and counts toward the integrity limit; the original
/// packet is still accepted afterwards.
#[test]
fn a1_changed_packets_are_discarded_and_counted() {
    let (mut client, mut server) = a1_pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = vec![0u8; 1200];
    let total = match client.send_stream(&mut packet, row, &[7u8; 300], false, Time(10)) {
        Ok(total) => total,
        Err(_) => panic!("send refused"),
    };
    packet.truncate(total);
    let mut failures = 0;
    for byte in 9..total {
        let mut changed = packet.clone();
        changed[byte] ^= 0x10;
        match server.receive(&mut changed, Time(20)) {
            Err(ReceiveError::Discard(Discard::Authentication)) => failures += 1,
            Err(ReceiveError::Discard(_)) => {}
            Err(ReceiveError::Close(_)) => panic!("a forged packet closed the connection"),
            Ok(_) => panic!("a packet changed at byte {byte} was accepted"),
        }
    }
    assert_eq!(server.auth_failures, failures);
    assert_eq!(server.streams.data_received, 0);
    match server.receive(&mut packet, Time(30)) {
        Ok(received) => assert_eq!(received.summary.stream_bytes, 300),
        Err(_) => panic!("the original packet was refused"),
    }
}

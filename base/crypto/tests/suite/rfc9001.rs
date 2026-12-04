//! The QUIC version 1 key schedule and packet protection against the RFC 9001
//! appendix A examples, with header protection bounds and key updates.

use fictionet_crypto::{
    Aead, Aes128Gcm, ChaCha20Poly1305, Error, Hash, HeaderProtection, Sha256, Sha384,
    quic::{self, Version},
};

fn hex(text: &str) -> Result<Vec<u8>, Error> {
    let mut digits = text.bytes().filter(|b| !b.is_ascii_whitespace());
    let mut out = Vec::new();
    while let Some(high) = digits.next() {
        let low = digits.next().ok_or(Error::Length)?;
        let digit = |b: u8| match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => Err(Error::Length),
        };
        out.push(digit(high)? * 16 + digit(low)?);
    }
    Ok(out)
}

struct Packet<'a> {
    header: &'a str,
    payload: &'a str,
    padded_length: Option<usize>,
    number: u64,
    number_offset: usize,
    number_length: usize,
    protected: &'a str,
    sample: &'a str,
    mask: &'a str,
    masked_header: &'a str,
    nonce: Option<&'a str>,
    ciphertext: Option<&'a str>,
}

fn check_packet<A: Aead + HeaderProtection>(
    key: &[u8],
    iv: &[u8; 12],
    hp: &[u8],
    vector: &Packet<'_>,
) -> Result<(), Error> {
    let header = hex(vector.header)?;
    let mut plaintext = hex(vector.payload)?;
    if let Some(length) = vector.padded_length {
        plaintext.resize(length, 0);
    }
    let nonce = quic::nonce(iv, vector.number);
    if let Some(published) = vector.nonce {
        assert_eq!(nonce.as_ref(), hex(published)?);
    }
    let cipher = A::new_from_slice(key)?;
    let mut encrypted = plaintext.clone();
    let mut tag = [0; 16];
    cipher.encrypt_in_place_detached(&nonce, &header, &mut encrypted, &mut tag)?;
    encrypted.extend_from_slice(&tag);
    if let Some(published) = vector.ciphertext {
        assert_eq!(encrypted, hex(published)?);
    }
    let mut packet = header.clone();
    packet.extend_from_slice(&encrypted);
    let sample_start = vector.number_offset.checked_add(4).ok_or(Error::Length)?;
    let sample_end = sample_start.checked_add(16).ok_or(Error::Length)?;
    let sample: &[u8; 16] = packet
        .get(sample_start..sample_end)
        .ok_or(Error::Length)?
        .try_into()
        .map_err(|_| Error::Length)?;
    assert_eq!(sample.as_ref(), hex(vector.sample)?);
    let mask = A::header_mask(hp, sample)?;
    assert_eq!(mask.as_ref(), hex(vector.mask)?);
    quic::protect_header(&mask, &mut packet, vector.number_offset)?;
    assert_eq!(
        packet.get(..header.len()).ok_or(Error::Length)?,
        hex(vector.masked_header)?
    );
    assert_eq!(packet, hex(vector.protected)?);
    // Start the receive direction from the independently published packet.
    let mut received = hex(vector.protected)?;
    let sample = received
        .get(sample_start..sample_end)
        .ok_or(Error::Length)?
        .try_into()
        .map_err(|_| Error::Length)?;
    let mask = A::header_mask(hp, sample)?;
    assert_eq!(
        quic::unprotect_header(&mask, &mut received, vector.number_offset)?,
        vector.number_length
    );
    assert_eq!(received.get(..header.len()), Some(header.as_slice()));
    let end = received.len().checked_sub(16).ok_or(Error::Length)?;
    let tag = received
        .get(end..)
        .ok_or(Error::Length)?
        .try_into()
        .map_err(|_| Error::Length)?;
    let mut body = received
        .get(header.len()..end)
        .ok_or(Error::Length)?
        .to_vec();
    cipher.decrypt_in_place_detached(&nonce, &header, &mut body, tag)?;
    assert_eq!(body, plaintext);
    Ok(())
}

// RFC 9001 Appendix A.1.
#[test]
fn published_initial_secrets_keys_and_labels() -> Result<(), Error> {
    let id = hex("8394c8f03e515708")?;
    let initial = Sha256::hkdf_extract(&hex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a")?, &id);
    assert_eq!(
        initial.as_ref(),
        hex("7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44")?
    );
    let (client, server) = quic::initial_secrets(Version::V1, &id)?;
    assert_eq!(
        client.as_ref(),
        hex("c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea")?
    );
    assert_eq!(
        server.as_ref(),
        hex("3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b")?
    );
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V1, &client)?;
    assert_eq!(key.as_ref(), hex("1f369613dd76d5467730efcbe3b1a22d")?);
    assert_eq!(iv.as_ref(), hex("fa044b2f42a3fd3b46fb255c")?);
    assert_eq!(hp.as_ref(), hex("9f50449e04a0e810283a1e9933adedd2")?);
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V1, &server)?;
    assert_eq!(key.as_ref(), hex("cf3a5331653c364c88f0f379b6067e37")?);
    assert_eq!(iv.as_ref(), hex("0ac1493ca1905853b0bba03e")?);
    assert_eq!(hp.as_ref(), hex("c206b8d9b9f0f37644430b490eeaa314")?);
    let mut expanded = [0; 32];
    Sha256::hkdf_expand(
        &initial,
        &[&hex("00200f746c73313320636c69656e7420696e00")?],
        &mut expanded,
    )?;
    assert_eq!(
        expanded.as_ref(),
        hex("c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea")?
    );
    let mut expanded = [0; 32];
    Sha256::hkdf_expand(
        &initial,
        &[&hex("00200f746c7331332073657276657220696e00")?],
        &mut expanded,
    )?;
    assert_eq!(
        expanded.as_ref(),
        hex("3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b")?
    );
    let mut expanded = [0; 16];
    Sha256::hkdf_expand(
        &client,
        &[&hex("00100e746c7331332071756963206b657900")?],
        &mut expanded,
    )?;
    assert_eq!(expanded.as_ref(), hex("1f369613dd76d5467730efcbe3b1a22d")?);
    let mut expanded = [0; 12];
    Sha256::hkdf_expand(
        &client,
        &[&hex("000c0d746c733133207175696320697600")?],
        &mut expanded,
    )?;
    assert_eq!(expanded.as_ref(), hex("fa044b2f42a3fd3b46fb255c")?);
    let mut expanded = [0; 16];
    Sha256::hkdf_expand(
        &client,
        &[&hex("00100d746c733133207175696320687000")?],
        &mut expanded,
    )?;
    assert_eq!(expanded.as_ref(), hex("9f50449e04a0e810283a1e9933adedd2")?);
    Ok(())
}

// RFC 9001 Appendix A.2.
#[test]
fn published_client_initial_seals_protects_unprotects_and_opens() -> Result<(), Error> {
    let (client, server) = quic::initial_secrets(Version::V1, &hex("8394c8f03e515708")?)?;
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V1, &client)?;
    let _ = server;
    check_packet::<Aes128Gcm>(
        &key,
        &iv,
        &hp,
        &Packet {
            header: "c300000001088394c8f03e5157080000449e00000002",
            payload: "060040f1010000ed0303ebf8fa56f12939b9584a3896472ec40bb863cfd3e868
        04fe3a47f06a2b69484c00000413011302010000c000000010000e00000b6578
        616d706c652e636f6dff01000100000a00080006001d00170018001000070005
        04616c706e000500050100000000003300260024001d00209370b2c9caa47fba
        baf4559fedba753de171fa71f50f1ce15d43e994ec74d748002b000302030400
        0d0010000e0403050306030203080408050806002d00020101001c0002400100
        3900320408ffffffffffffffff05048000ffff07048000ffff08011001048000
        75300901100f088394c8f03e51570806048000ffff",
            padded_length: Some(1162),
            number: 2,
            number_offset: 18,
            number_length: 4,
            protected: "c000000001088394c8f03e5157080000449e7b9aec34d1b1c98dd7689fb8ec11
        d242b123dc9bd8bab936b47d92ec356c0bab7df5976d27cd449f63300099f399
        1c260ec4c60d17b31f8429157bb35a1282a643a8d2262cad67500cadb8e7378c
        8eb7539ec4d4905fed1bee1fc8aafba17c750e2c7ace01e6005f80fcb7df6212
        30c83711b39343fa028cea7f7fb5ff89eac2308249a02252155e2347b63d58c5
        457afd84d05dfffdb20392844ae812154682e9cf012f9021a6f0be17ddd0c208
        4dce25ff9b06cde535d0f920a2db1bf362c23e596d11a4f5a6cf3948838a3aec
        4e15daf8500a6ef69ec4e3feb6b1d98e610ac8b7ec3faf6ad760b7bad1db4ba3
        485e8a94dc250ae3fdb41ed15fb6a8e5eba0fc3dd60bc8e30c5c4287e53805db
        059ae0648db2f64264ed5e39be2e20d82df566da8dd5998ccabdae053060ae6c
        7b4378e846d29f37ed7b4ea9ec5d82e7961b7f25a9323851f681d582363aa5f8
        9937f5a67258bf63ad6f1a0b1d96dbd4faddfcefc5266ba6611722395c906556
        be52afe3f565636ad1b17d508b73d8743eeb524be22b3dcbc2c7468d54119c74
        68449a13d8e3b95811a198f3491de3e7fe942b330407abf82a4ed7c1b311663a
        c69890f4157015853d91e923037c227a33cdd5ec281ca3f79c44546b9d90ca00
        f064c99e3dd97911d39fe9c5d0b23a229a234cb36186c4819e8b9c5927726632
        291d6a418211cc2962e20fe47feb3edf330f2c603a9d48c0fcb5699dbfe58964
        25c5bac4aee82e57a85aaf4e2513e4f05796b07ba2ee47d80506f8d2c25e50fd
        14de71e6c418559302f939b0e1abd576f279c4b2e0feb85c1f28ff18f58891ff
        ef132eef2fa09346aee33c28eb130ff28f5b766953334113211996d20011a198
        e3fc433f9f2541010ae17c1bf202580f6047472fb36857fe843b19f5984009dd
        c324044e847a4f4a0ab34f719595de37252d6235365e9b84392b061085349d73
        203a4a13e96f5432ec0fd4a1ee65accdd5e3904df54c1da510b0ff20dcc0c77f
        cb2c0e0eb605cb0504db87632cf3d8b4dae6e705769d1de354270123cb11450e
        fc60ac47683d7b8d0f811365565fd98c4c8eb936bcab8d069fc33bd801b03ade
        a2e1fbc5aa463d08ca19896d2bf59a071b851e6c239052172f296bfb5e724047
        90a2181014f3b94a4e97d117b438130368cc39dbb2d198065ae3986547926cd2
        162f40a29f0c3c8745c0f50fba3852e566d44575c29d39a03f0cda721984b6f4
        40591f355e12d439ff150aab7613499dbd49adabc8676eef023b15b65bfc5ca0
        6948109f23f350db82123535eb8a7433bdabcb909271a6ecbcb58b936a88cd4e
        8f2e6ff5800175f113253d8fa9ca8885c2f552e657dc603f252e1a8e308f76f0
        be79e2fb8f5d5fbbe2e30ecadd220723c8c0aea8078cdfcb3868263ff8f09400
        54da48781893a7e49ad5aff4af300cd804a6b6279ab3ff3afb64491c85194aab
        760d58a606654f9f4400e8b38591356fbf6425aca26dc85244259ff2b19c41b9
        f96f3ca9ec1dde434da7d2d392b905ddf3d1f9af93d1af5950bd493f5aa731b4
        056df31bd267b6b90a079831aaf579be0a39013137aac6d404f518cfd4684064
        7e78bfe706ca4cf5e9c5453e9f7cfd2b8b4c8d169a44e55c88d4a9a7f9474241
        e221af44860018ab0856972e194cd934",
            sample: "d1b1c98dd7689fb8ec11d242b123dc9b",
            mask: "437b9aec36",
            masked_header: "c000000001088394c8f03e5157080000449e7b9aec34",
            nonce: None,
            ciphertext: None,
        },
    )
}

// RFC 9001 Appendix A.3.
#[test]
fn published_server_initial_seals_protects_unprotects_and_opens() -> Result<(), Error> {
    let (client, server) = quic::initial_secrets(Version::V1, &hex("8394c8f03e515708")?)?;
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V1, &server)?;
    let _ = client;
    check_packet::<Aes128Gcm>(
        &key,
        &iv,
        &hp,
        &Packet {
            header: "c1000000010008f067a5502a4262b50040750001",
            payload: "02000000000600405a020000560303eefce7f7b37ba1d1632e96677825ddf739
        88cfc79825df566dc5430b9a045a1200130100002e00330024001d00209d3c94
        0d89690b84d08a60993c144eca684d1081287c834d5311bcf32bb9da1a002b00
        020304",
            padded_length: None,
            number: 1,
            number_offset: 18,
            number_length: 2,
            protected: "cf000000010008f067a5502a4262b5004075c0d95a482cd0991cd25b0aac406a
        5816b6394100f37a1c69797554780bb38cc5a99f5ede4cf73c3ec2493a1839b3
        dbcba3f6ea46c5b7684df3548e7ddeb9c3bf9c73cc3f3bded74b562bfb19fb84
        022f8ef4cdd93795d77d06edbb7aaf2f58891850abbdca3d20398c276456cbc4
        2158407dd074ee",
            sample: "2cd0991cd25b0aac406a5816b6394100",
            mask: "2ec0d8356a",
            masked_header: "cf000000010008f067a5502a4262b5004075c0d9",
            nonce: None,
            ciphertext: None,
        },
    )
}

// RFC 9001 Appendix A.4 and section 5.8.
#[test]
fn published_retry_authenticates_the_original_destination() -> Result<(), Error> {
    let retry = hex("ff000000010008f067a5502a4262b5746f6b656e04a265ba2eff4d829058fb3f0f2496ba")?;
    let end = retry.len().checked_sub(16).ok_or(Error::Length)?;
    let body = retry.get(..end).ok_or(Error::Length)?;
    let tag: &[u8; 16] = retry
        .get(end..)
        .ok_or(Error::Length)?
        .try_into()
        .map_err(|_| Error::Length)?;
    let id = hex("8394c8f03e515708")?;
    let mut storage = [0; 29];
    for (byte, value) in storage
        .iter_mut()
        .zip(std::iter::once(&8).chain(&id).chain(body))
    {
        *byte = *value;
    }
    assert_eq!(&quic::retry_tag(Version::V1, &storage)?, tag);
    quic::verify_retry_tag(Version::V1, &storage, tag)?;
    for i in 0..storage.len() {
        let byte = storage.get_mut(i).ok_or(Error::Length)?;
        *byte ^= 1;
        assert!(matches!(
            quic::verify_retry_tag(Version::V1, &storage, tag),
            Err(Error::Tag)
        ));
        *storage.get_mut(i).ok_or(Error::Length)? ^= 1;
    }
    for i in 0..tag.len() {
        let mut corrupted = *tag;
        *corrupted.get_mut(i).ok_or(Error::Length)? ^= 1;
        assert!(matches!(
            quic::verify_retry_tag(Version::V1, &storage, &corrupted),
            Err(Error::Tag)
        ));
    }
    Ok(())
}

// RFC 9001 Appendix A.5.
#[test]
fn published_short_header_packet_and_key_update() -> Result<(), Error> {
    let secret: [u8; 32] = hex("9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b")?
        .try_into()
        .map_err(|_| Error::Length)?;
    let (key, iv, hp) = quic::packet_keys::<Sha256, 32>(Version::V1, &secret)?;
    assert_eq!(
        key.as_ref(),
        hex("c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8")?
    );
    assert_eq!(iv.as_ref(), hex("e0459b3474bdd0e44a41c144")?);
    assert_eq!(
        hp.as_ref(),
        hex("25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4")?
    );
    assert_eq!(
        quic::next_secret::<Sha256>(Version::V1, &secret)?.as_ref(),
        hex("1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9")?
    );
    check_packet::<ChaCha20Poly1305>(
        &key,
        &iv,
        &hp,
        &Packet {
            header: "4200bff4",
            payload: "01",
            padded_length: None,
            number: 654_360_564,
            number_offset: 1,
            number_length: 3,
            protected: "4cfe4189655e5cd55c41f69080575d7999c25a5bfb",
            sample: "5e5cd55c41f69080575d7999c25a5bfb",
            mask: "aefefe7d03",
            masked_header: "4cfe4189",
            nonce: Some("e0459b3474bdd0e46d417eb0"),
            ciphertext: Some("655e5cd55c41f69080575d7999c25a5bfb"),
        },
    )
}

#[test]
fn header_protection_round_trips_all_lengths_and_forms() -> Result<(), Error> {
    for form in [0x40, 0xc0] {
        for length in 1..=4 {
            for offset in 1..=44 {
                for seed in 0..=u8::MAX {
                    let mask = [
                        seed,
                        seed.rotate_left(1),
                        seed.rotate_left(2),
                        seed.rotate_left(3),
                        seed.rotate_left(4),
                    ];
                    let mut packet = [seed; 64];
                    *packet.first_mut().ok_or(Error::Length)? = form | (length - 1);
                    let original = packet;
                    quic::protect_header(&mask, &mut packet, offset)?;
                    assert_eq!(
                        quic::unprotect_header(&mask, &mut packet, offset)?,
                        usize::from(length)
                    );
                    assert_eq!(packet, original);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn header_errors_cover_every_short_packet_and_extreme_offset() -> Result<(), Error> {
    for length in 0..=64 {
        for offset in (0..=65).chain([usize::MAX]) {
            let mut storage = [0; 64];
            let packet = storage.get_mut(..length).ok_or(Error::Length)?;
            let sufficient = offset != 0 && offset.checked_add(20).is_some_and(|end| end <= length);
            let protected = quic::protect_header(&[0xff; 5], packet, offset);
            assert_eq!(protected.is_ok(), sufficient);
            let unprotected = quic::unprotect_header(&[0xff; 5], packet, offset);
            assert_eq!(unprotected.is_ok(), sufficient);
            if let Ok(length) = unprotected {
                assert!((1..=4).contains(&length));
            } else {
                assert!(matches!(protected, Err(Error::Length)));
                assert!(matches!(unprotected, Err(Error::Length)));
                assert!(packet.iter().all(|byte| *byte == 0));
            }
        }
    }
    Ok(())
}

fn updates_separate_generations<H: Hash>() -> Result<(), Error> {
    for seed in 0..=u8::MAX {
        let mut secret = H::ZERO;
        secret.as_mut().fill(seed);
        for version in [Version::V1, Version::V2] {
            let next = quic::next_secret::<H>(version, &secret)?;
            assert_ne!(next.as_ref(), secret.as_ref());
            assert_ne!(
                quic::next_secret::<H>(version, &next)?.as_ref(),
                next.as_ref()
            );
        }
        assert_ne!(
            quic::next_secret::<H>(Version::V1, &secret)?.as_ref(),
            quic::next_secret::<H>(Version::V2, &secret)?.as_ref()
        );
    }
    Ok(())
}

#[test]
fn versions_and_key_generations_are_separated() -> Result<(), Error> {
    updates_separate_generations::<Sha256>()?;
    updates_separate_generations::<Sha384>()?;
    for length in 0..=20 {
        for seed in 0..=u8::MAX {
            let storage = [seed; 20];
            let id = storage.get(..length).ok_or(Error::Length)?;
            let (client_one, server_one) = quic::initial_secrets(Version::V1, id)?;
            let (client_two, server_two) = quic::initial_secrets(Version::V2, id)?;
            assert_ne!(client_one, client_two);
            assert_ne!(server_one, server_two);
            assert_ne!(client_one, server_one);
            assert_ne!(client_two, server_two);
        }
    }
    for version in [Version::V1, Version::V2] {
        assert!(matches!(
            quic::initial_secrets(version, &[0; 21]),
            Err(Error::Length)
        ));
        assert!(matches!(
            quic::packet_keys::<Sha256, 8161>(version, &[0; 32]),
            Err(Error::Length)
        ));
        assert!(matches!(
            quic::packet_keys::<Sha384, 12241>(version, &[0; 48]),
            Err(Error::Length)
        ));
    }
    Ok(())
}

#[test]
fn packet_nonces_preserve_the_prefix_and_recover_the_iv() {
    for seed in 0..=u8::MAX {
        let iv = [seed; 12];
        for number in [
            0,
            1,
            255,
            256,
            u64::from(u32::MAX),
            (1_u64 << 62) - 1,
            u64::MAX,
        ] {
            let nonce = quic::nonce(&iv, number);
            assert_eq!(nonce.get(..4), iv.get(..4));
            assert_eq!(quic::nonce(&nonce, number), iv);
            if number != 0 {
                assert_ne!(nonce, iv);
            }
        }
    }
}

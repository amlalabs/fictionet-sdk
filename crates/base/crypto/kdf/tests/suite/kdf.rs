//! The RFC examples for the key derivations over core's SHA-1. The Lean
//! proofs cover every input; these run the Rust itself.

use fictionet_kdf::{
    IncrementalHash, Refused, Sha1, Sha256, Sha384, Sha512, SshKeyUse, expand_label, hkdf_expand,
    hkdf_extract, hmac, ssh_key, xor_nonce,
};

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn digest_parts<H: IncrementalHash>(parts: &[&[u8]]) -> Vec<u8> {
    let mut state = H::start();
    for part in parts {
        H::update(&mut state, part);
    }
    let mut out = vec![0; H::OUT];
    H::finish(state, &mut out);
    out
}

fn sha1(parts: &[&[u8]]) -> Vec<u8> {
    digest_parts::<Sha1>(parts)
}

#[test]
fn sha256_rfc6234() {
    assert_eq!(
        digest_parts::<Sha256>(&[]),
        hex("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    );
    assert_eq!(
        digest_parts::<Sha256>(&[b"abc"]),
        hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    );
    assert_eq!(
        digest_parts::<Sha256>(&[b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"]),
        hex("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
    );
    let a = [b'a'; 1000];
    let parts: Vec<&[u8]> = (0..1000).map(|_| &a[..]).collect();
    assert_eq!(
        digest_parts::<Sha256>(&parts),
        hex("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
    );
}

#[test]
fn sha384_rfc6234() {
    assert_eq!(
        digest_parts::<Sha384>(&[]),
        hex(
            "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b"
        )
    );
    assert_eq!(
        digest_parts::<Sha384>(&[b"abc"]),
        hex(
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
        )
    );
    assert_eq!(
        digest_parts::<Sha384>(&[
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        ]),
        hex(
            "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712fcc7c71a557e2db966c3e9fa91746039"
        )
    );
    let a = [b'a'; 1000];
    let parts: Vec<&[u8]> = (0..1000).map(|_| &a[..]).collect();
    assert_eq!(
        digest_parts::<Sha384>(&parts),
        hex(
            "9d0e1809716474cb086e834e310a4a1ced149e9c00f248527972cec5704c2a5b07b8b3dc38ecc4ebae97ddd87f3d8985"
        )
    );
}

#[test]
fn sha512_rfc6234() {
    assert_eq!(
        digest_parts::<Sha512>(&[]),
        hex(
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        )
    );
    assert_eq!(
        digest_parts::<Sha512>(&[b"abc"]),
        hex(
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        )
    );
    assert_eq!(
        digest_parts::<Sha512>(&[
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        ]),
        hex(
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
        )
    );
    let a = [b'a'; 1000];
    let parts: Vec<&[u8]> = (0..1000).map(|_| &a[..]).collect();
    assert_eq!(
        digest_parts::<Sha512>(&parts),
        hex(
            "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973ebde0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
        )
    );
}

#[test]
fn sha2_split_and_padding_boundaries() {
    let data: Vec<u8> = (0..320u32).map(|i| (i * 11 + 5).to_le_bytes()[0]).collect();
    let whole256 = digest_parts::<Sha256>(&[&data]);
    let whole384 = digest_parts::<Sha384>(&[&data]);
    let whole512 = digest_parts::<Sha512>(&[&data]);
    for cut in [
        0, 1, 55, 56, 63, 64, 65, 111, 112, 127, 128, 129, 240, 255, 256, 320,
    ] {
        assert_eq!(
            digest_parts::<Sha256>(&[&data[..cut], &data[cut..]]),
            whole256
        );
        assert_eq!(
            digest_parts::<Sha384>(&[&data[..cut], &data[cut..]]),
            whole384
        );
        assert_eq!(
            digest_parts::<Sha512>(&[&data[..cut], &data[cut..]]),
            whole512
        );
    }
    // Check padding boundary lengths directly (55/56/63/64 for SHA-256, 111/112/127/128 for SHA-384/512).
    for len in [55, 56, 63, 64, 65, 111, 112, 127, 128, 129] {
        let prefix = &data[..len];
        let one256 = digest_parts::<Sha256>(&[prefix]);
        let byte_by_byte: Vec<&[u8]> = prefix.chunks(1).collect();
        assert_eq!(digest_parts::<Sha256>(&byte_by_byte), one256);
        assert_eq!(
            digest_parts::<Sha384>(&byte_by_byte),
            digest_parts::<Sha384>(&[prefix])
        );
        assert_eq!(
            digest_parts::<Sha512>(&byte_by_byte),
            digest_parts::<Sha512>(&[prefix])
        );
    }
}

#[test]
fn sha1_rfc6234() {
    // RFC 6234 8.5, TEST1, TEST2_1 and TEST3 (a million "a").
    assert_eq!(
        sha1(&[b"abc"]),
        hex("a9993e364706816aba3e25717850c26c9cd0d89d")
    );
    assert_eq!(
        sha1(&[b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"]),
        hex("84983e441c3bd26ebaae4aa1f95129e5e54670f1")
    );
    let a = [b'a'; 1000];
    let parts: Vec<&[u8]> = (0..1000).map(|_| &a[..]).collect();
    assert_eq!(
        sha1(&parts),
        hex("34aa973cd4c4daa4f61eeb2bdbad27316534016f")
    );
    assert_eq!(sha1(&[]), hex("da39a3ee5e6b4b0d3255bfef95601890afd80709"));
}

#[test]
fn sha1_split_anywhere() {
    let data: Vec<u8> = (0..300u32).map(|i| (i * 7 + 3).to_le_bytes()[0]).collect();
    let whole = sha1(&[&data]);
    for cut in [0, 1, 55, 56, 63, 64, 65, 127, 128, 200, 300] {
        assert_eq!(sha1(&[&data[..cut], &data[cut..]]), whole);
    }
}

#[test]
fn hmac_sha1_rfc2202() {
    let mut out = [0; 20];
    hmac::<Sha1>(&[0x0b; 20], b"Hi There", &mut out);
    assert_eq!(
        out.to_vec(),
        hex("b617318655057264e28bc0b6fb378c8ef146be00")
    );
    hmac::<Sha1>(b"Jefe", b"what do ya want for nothing?", &mut out);
    assert_eq!(
        out.to_vec(),
        hex("effcdf6ae5eb2fa2d27416d5f184df9c259a7c79")
    );
    hmac::<Sha1>(
        &[0xaa; 80],
        b"Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data",
        &mut out,
    );
    assert_eq!(
        out.to_vec(),
        hex("e8e99d0f45237d786d6bbaa7965c7808bbff1a91")
    );
}

#[test]
fn hkdf_sha1_rfc5869() {
    // A.4.
    let mut prk = [0; 20];
    hkdf_extract::<Sha1>(
        Some(&hex("000102030405060708090a0b0c")),
        &[0x0b; 11],
        &mut prk,
    );
    assert_eq!(
        prk.to_vec(),
        hex("9b6c18c432a7bf8f0e71c8eb88f4b30baa2ba243")
    );
    let mut okm = [0; 42];
    hkdf_expand::<Sha1>(&prk, &hex("f0f1f2f3f4f5f6f7f8f9"), &mut okm).unwrap();
    assert_eq!(
        okm.to_vec(),
        hex("085a01ea1b10f36933068b56efa5ad81a4f14b822f5b091568a9cdd4f155fda2c22e422478d305f3f896")
    );
    // A.7: salt not provided.
    hkdf_extract::<Sha1>(None, &[0x0c; 22], &mut prk);
    assert_eq!(
        prk.to_vec(),
        hex("2adccada18779e7c2077ad2eb19d3f3e731385dd")
    );
    hkdf_expand::<Sha1>(&prk, &[], &mut okm).unwrap();
    assert_eq!(
        okm.to_vec(),
        hex("2c91117204d745f3500d636a62f64f0ab3bae548aa53d423b0d1f27ebba6f5e5673a081d70cce7acfc48")
    );
    // RFC 5869 2.3: at most 255 blocks.
    let mut long = vec![0; 255 * 20 + 1];
    assert_eq!(hkdf_expand::<Sha1>(&prk, &[], &mut long), Err(Refused));
    assert_eq!(
        hkdf_expand::<Sha1>(&prk, &[], &mut long[..255 * 20]),
        Ok(())
    );
}

#[test]
fn expand_label_refusals() {
    let secret = [7; 20];
    let mut out = [0; 16];
    // RFC 8446 7.1: Label of 1 to 249 octets, Context of at most 255.
    assert_eq!(
        expand_label::<Sha1>(&secret, b"", &[], &mut out),
        Err(Refused)
    );
    assert_eq!(
        expand_label::<Sha1>(&secret, &[b'a'; 250], &[], &mut out),
        Err(Refused)
    );
    assert_eq!(
        expand_label::<Sha1>(&secret, &[b'a'; 249], &[], &mut out),
        Ok(())
    );
    assert_eq!(
        expand_label::<Sha1>(&secret, b"key", &[0; 256], &mut out),
        Err(Refused)
    );
}

#[test]
fn nonce_rfc9001() {
    let mut out = [0; 12];
    xor_nonce(&hex("e0459b3474bdd0e44a41c144"), 654_360_564, &mut out);
    assert_eq!(out.to_vec(), hex("e0459b3474bdd0e46d417eb0"));
}

#[test]
fn ssh_key_extends() {
    // RFC 4253 7.2: a key longer than the hash is K1 | K2 with
    // K2 = HASH(K | H | K1), and shorter keys are its prefixes.
    let (k, h, sid) = ([1; 5], [2; 20], [3; 20]);
    let mut long = [0; 50];
    ssh_key::<Sha1>(&k, &h, SshKeyUse::EncClientToServer, &sid, &mut long);
    let k1 = sha1(&[&k, &h, b"C", &sid]);
    let k2 = sha1(&[&k, &h, &k1]);
    let k3 = sha1(&[&k, &h, &k1, &k2]);
    assert_eq!(&long[..20], &k1[..]);
    assert_eq!(&long[20..40], &k2[..]);
    assert_eq!(&long[40..], &k3[..10]);
    let mut short = [0; 16];
    ssh_key::<Sha1>(&k, &h, SshKeyUse::EncClientToServer, &sid, &mut short);
    assert_eq!(short, long[..16]);
}

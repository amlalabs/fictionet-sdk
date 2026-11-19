//! The RFC examples for the key derivations over core's SHA-1. The Lean
//! proofs cover every input; these run the Rust itself.

use fictionet_core::crypto::{
    IncrementalHash, Refused, Sha1, SshKeyUse, expand_label, hkdf_expand, hkdf_extract, hmac,
    ssh_key, xor_nonce,
};

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn sha1(parts: &[&[u8]]) -> Vec<u8> {
    let mut state = Sha1::start();
    for part in parts {
        Sha1::update(&mut state, part);
    }
    let mut out = [0; 20];
    Sha1::finish(state, &mut out);
    out.to_vec()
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

//! SHA-256 and SHA-384, their HMAC and HKDF, against published vectors, with
//! streaming, cloning and the HKDF length bounds.

use fictionet_crypto::{Error, Hash, IncrementalHash, Sha256, Sha384};

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn digest<H: Hash>(data: &[u8]) -> H::Out {
    let mut h = H::new();
    h.update(data);
    h.finish()
}

#[test]
fn published_digests_and_macs() {
    // NIST SHA256.pdf and SHA384.pdf, One Block Message Sample ("abc"), for FIPS 180-4.
    assert_eq!(
        digest::<Sha256>(b"abc").as_ref(),
        hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    );
    assert_eq!(
        digest::<Sha384>(b"abc").as_ref(),
        hex(
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
        )
    );
    // RFC 4231 section 4.2, test case one.
    assert_eq!(
        Sha256::hmac(&[0x0b; 20], &[b"Hi ", b"There"]).as_ref(),
        hex("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
    );
    assert_eq!(
        Sha384::hmac(&[0x0b; 20], &[b"Hi ", b"There"]).as_ref(),
        hex(
            "afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6"
        )
    );
    // RFC 4231 section 4.6, test case six, a key longer than the block.
    let message = b"Test Using Larger Than Block-Size Key - Hash Key First";
    assert_eq!(
        Sha256::hmac(&[0xaa; 131], &[message]).as_ref(),
        hex("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
    );
    assert_eq!(
        Sha384::hmac(&[0xaa; 131], &[message]).as_ref(),
        hex(
            "4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952"
        )
    );
}

#[test]
fn published_hkdf() {
    // RFC 5869 Appendix A.1.
    let salt = hex("000102030405060708090a0b0c");
    let prk = Sha256::hkdf_extract(&salt, &[0x0b; 22]);
    assert_eq!(
        prk.as_ref(),
        hex("077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5")
    );
    let mut out = [0; 42];
    Sha256::hkdf_expand(&prk, &[&hex("f0f1f2f3f4"), &hex("f5f6f7f8f9")], &mut out).unwrap();
    assert_eq!(
        out.as_ref(),
        hex("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865")
    );
    // RFC 5869 Appendix A.3, empty salt and info.
    let prk = Sha256::hkdf_extract(&[], &[0x0b; 22]);
    assert_eq!(
        prk.as_ref(),
        hex("19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04")
    );
    Sha256::hkdf_expand(&prk, &[], &mut out).unwrap();
    assert_eq!(
        out.as_ref(),
        hex("8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8")
    );
}

fn properties<H: Hash>() {
    let data: Vec<u8> = (0..=250).cycle().take(521).collect();
    for split in 0..=data.len() {
        let mut h = H::new();
        h.update(&data[..split]);
        let mut cloned = h.clone();
        h.update(&data[split..]);
        cloned.update(&data[split..]);
        assert_eq!(h.finish().as_ref(), digest::<H>(&data).as_ref());
        assert_eq!(cloned.finish().as_ref(), digest::<H>(&data).as_ref());
        assert_eq!(
            H::hmac(&data, &[&data[..split], &data[split..]]).as_ref(),
            H::hmac(&data, &[&data]).as_ref()
        );
        let prk = H::hkdf_extract(&data, &data);
        let mut whole = [0; 71];
        let mut parts = [0; 71];
        H::hkdf_expand(prk.as_ref(), &[&data], &mut whole).unwrap();
        H::hkdf_expand(prk.as_ref(), &[&data[..split], &data[split..]], &mut parts).unwrap();
        assert_eq!(whole, parts);
    }
    for len in [0, H::LEN - 1] {
        assert_eq!(
            H::hkdf_expand(&vec![0; len], &[], &mut [0; 1]),
            Err(Error::Length)
        );
    }
    let prk = H::hkdf_extract(&[], &[]);
    let mut maximum = vec![0; H::LEN * 255];
    H::hkdf_expand(prk.as_ref(), &[], &mut maximum).unwrap();
    assert_eq!(
        H::hkdf_expand(prk.as_ref(), &[], &mut vec![0; H::LEN * 255 + 1]),
        Err(Error::Length)
    );
    H::hkdf_expand(prk.as_ref(), &[], &mut []).unwrap();
    H::hkdf_expand(&vec![0; H::LEN + 1], &[], &mut [0; 1]).unwrap();
    assert_eq!(H::hmac(&[], &[]).as_ref(), H::hmac(&[], &[&[]]).as_ref());
}

#[test]
fn hashes_stream_clone_and_respect_hkdf_bounds() {
    properties::<Sha256>();
    properties::<Sha384>();
}

fn incremental_properties<H: IncrementalHash>(data: &[u8], expected: &[u8])
where
    H::State: Clone,
{
    assert_eq!(H::OUT, expected.len());
    for split in [0, 1, H::BLOCK - 1, H::BLOCK, H::BLOCK + 1, data.len()] {
        let mut state = H::start();
        H::update(&mut state, &data[..split]);
        let mut cloned = state.clone();
        H::update(&mut state, &data[split..]);
        H::update(&mut cloned, &data[split..]);
        let mut out = vec![0; H::OUT];
        let mut cloned_out = vec![0; H::OUT];
        H::finish(state, &mut out);
        H::finish(cloned, &mut cloned_out);
        assert_eq!(out.as_slice(), expected);
        assert_eq!(cloned_out.as_slice(), expected);
    }
}

#[test]
fn incremental_hash_matches_published_digests_and_clones() {
    let data: Vec<u8> = (0..=250).cycle().take(521).collect();
    assert_eq!((Sha256::OUT, Sha256::BLOCK), (32, 64));
    assert_eq!((Sha384::OUT, Sha384::BLOCK), (48, 128));
    incremental_properties::<Sha256>(&data, &digest::<Sha256>(&data));
    incremental_properties::<Sha384>(&data, &digest::<Sha384>(&data));
}

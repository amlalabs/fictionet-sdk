//! SHA-256 and SHA-384 as [`IncrementalHash`] implementations, and their
//! HMAC and HKDF through `fictionet-kdf`, against published vectors, with
//! streaming, cloning and the HKDF length bounds.

use fictionet_crypto::{IncrementalHash, Sha256, Sha384};
use fictionet_kdf::{Refused, hkdf_expand, hkdf_extract, hmac};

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

fn digest<H: IncrementalHash>(data: &[u8]) -> Vec<u8> {
    let mut state = H::start();
    H::update(&mut state, data);
    let mut out = vec![0; H::OUT];
    H::finish(state, &mut out);
    out
}

#[test]
fn published_digests_and_macs() {
    // NIST SHA256.pdf and SHA384.pdf, One Block Message Sample ("abc"), for FIPS 180-4.
    assert_eq!(
        digest::<Sha256>(b"abc"),
        hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    );
    assert_eq!(
        digest::<Sha384>(b"abc"),
        hex(
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
        )
    );
    // RFC 4231 section 4.2, test case one.
    let mut mac256 = [0; 32];
    hmac::<Sha256>(&[0x0b; 20], b"Hi There", &mut mac256);
    assert_eq!(
        mac256.as_ref(),
        hex("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
    );
    let mut mac384 = [0; 48];
    hmac::<Sha384>(&[0x0b; 20], b"Hi There", &mut mac384);
    assert_eq!(
        mac384.as_ref(),
        hex(
            "afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6"
        )
    );
    // RFC 4231 section 4.6, test case six, a key longer than the block.
    let message = b"Test Using Larger Than Block-Size Key - Hash Key First";
    hmac::<Sha256>(&[0xaa; 131], message, &mut mac256);
    assert_eq!(
        mac256.as_ref(),
        hex("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
    );
    hmac::<Sha384>(&[0xaa; 131], message, &mut mac384);
    assert_eq!(
        mac384.as_ref(),
        hex(
            "4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952"
        )
    );
}

#[test]
fn published_hkdf() {
    // RFC 5869 Appendix A.1.
    let salt = hex("000102030405060708090a0b0c");
    let mut prk = [0; 32];
    hkdf_extract::<Sha256>(Some(&salt), &[0x0b; 22], &mut prk);
    assert_eq!(
        prk.as_ref(),
        hex("077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5")
    );
    let mut out = [0; 42];
    hkdf_expand::<Sha256>(&prk, &hex("f0f1f2f3f4f5f6f7f8f9"), &mut out).unwrap();
    assert_eq!(
        out.as_ref(),
        hex("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865")
    );
    // RFC 5869 Appendix A.3, empty salt and info.
    hkdf_extract::<Sha256>(Some(&[]), &[0x0b; 22], &mut prk);
    assert_eq!(
        prk.as_ref(),
        hex("19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04")
    );
    hkdf_expand::<Sha256>(&prk, &[], &mut out).unwrap();
    assert_eq!(
        out.as_ref(),
        hex("8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8")
    );
}

fn properties<H: IncrementalHash>()
where
    H::State: Clone,
{
    let data: Vec<u8> = (0..=250).cycle().take(521).collect();
    let expected = digest::<H>(&data);
    for split in 0..=data.len() {
        let mut state = H::start();
        H::update(&mut state, &data[..split]);
        let mut cloned = state.clone();
        H::update(&mut state, &data[split..]);
        H::update(&mut cloned, &data[split..]);
        let mut out = vec![0; H::OUT];
        let mut cloned_out = vec![0; H::OUT];
        H::finish(state, &mut out);
        H::finish(cloned, &mut cloned_out);
        assert_eq!(out, expected);
        assert_eq!(cloned_out, expected);
    }
    let mut prk = vec![0; H::OUT];
    hkdf_extract::<H>(Some(&[]), &[], &mut prk);
    let mut maximum = vec![0; H::OUT * 255];
    hkdf_expand::<H>(&prk, &[], &mut maximum).unwrap();
    assert_eq!(
        hkdf_expand::<H>(&prk, &[], &mut vec![0; H::OUT * 255 + 1]),
        Err(Refused)
    );
    hkdf_expand::<H>(&prk, &[], &mut []).unwrap();
}

#[test]
fn hashes_stream_clone_and_respect_hkdf_bounds() {
    assert_eq!((Sha256::OUT, Sha256::BLOCK), (32, 64));
    assert_eq!((Sha384::OUT, Sha384::BLOCK), (48, 128));
    properties::<Sha256>();
    properties::<Sha384>();
}

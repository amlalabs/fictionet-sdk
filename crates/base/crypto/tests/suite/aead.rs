//! The AEAD ciphers and their QUIC header masks against published vectors
//! (RFC 8439, the GCM specification, NIST SP 800-38A and RFC 9001), with
//! their tag checks and clones.

use fictionet_crypto::{Aead, Aes128Gcm, Aes256Gcm, ChaCha20Poly1305, Error, HeaderProtection};

#[test]
fn published_chacha_decryption() {
    // RFC 8439 Appendix A.5, including the literal slash bytes around the UTF-8 quotes.
    vector::<ChaCha20Poly1305>(
        &hex("1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0"),
        &hex("000000000102030405060708").try_into().unwrap(),
        &hex("f33388860000000000004e91"),
        &hex("496e7465726e65742d4472616674732061726520647261667420646f63756d656e74732076616c696420666f72206120
        6d6178696d756d206f6620736978206d6f6e74687320616e64206d617920626520757064617465642c207265706c6163
        65642c206f72206f62736f6c65746564206279206f7468657220646f63756d656e747320617420616e792074696d652e
        20497420697320696e617070726f70726961746520746f2075736520496e7465726e65742d4472616674732061732072
        65666572656e6365206d6174657269616c206f7220746f2063697465207468656d206f74686572207468616e20617320
        2fe2809c776f726b20696e2070726f67726573732e2fe2809d"),
        &hex("64a0861575861af460f062c79be643bd5e805cfd345cf389f108670ac76c8cb24c6cfc18755d43eea09ee94e382d26b0
        bdb7b73c321b0100d4f03b7f355894cf332f830e710b97ce98c8a84abd0b948114ad176e008d33bd60f982b1ff37c855
        9797a06ef4f0ef61c186324e2b3506383606907b6a7c02b0f9f6157b53c867e4b9166c767b804d46a59b5216cde7a4e9
        9040c5a40433225ee282a1b0a06c523eaf4534d7f83fa1155b0047718cbc546a0d072b04b3564eea1b422273f548271a
        0bb2316053fa76991955ebd63159434ecebb4e466dae5a1073a6727627097a1049e617d91d361094fa68f0ff77987130
        305beaba2eda04df997b714d6c6f2c29a6ad5cb4022b02709b"),
        &hex("eead9d67890cbb22392336fea1851f38"),
    );
}

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
        .collect()
}

fn vector<A: Aead>(
    key: &[u8],
    nonce: &[u8; 12],
    aad: &[u8],
    plain: &[u8],
    cipher: &[u8],
    expected_tag: &[u8],
) {
    let key = A::new_from_slice(key).unwrap();
    let mut data = plain.to_vec();
    let mut tag = [0; 16];
    key.encrypt_in_place_detached(nonce, aad, &mut data, &mut tag)
        .unwrap();
    assert_eq!(data, cipher);
    assert_eq!(tag.as_ref(), expected_tag);
    let mut data = cipher.to_vec();
    key.decrypt_in_place_detached(nonce, aad, &mut data, &expected_tag.try_into().unwrap())
        .unwrap();
    assert_eq!(data, plain);
}

#[test]
fn published_gcm() {
    // NIST GCM specification, Test Cases 2 and 14, one zero block.
    vector::<Aes128Gcm>(
        &[0; 16],
        &[0; 12],
        &[],
        &[0; 16],
        &hex("0388dace60b6a392f328c2b971b2fe78"),
        &hex("ab6e47d42cec13bdf53a67b21257bddf"),
    );
    vector::<Aes256Gcm>(
        &[0; 32],
        &[0; 12],
        &[],
        &[0; 16],
        &hex("cea7403d4d606b6e074ec5d3baf39d18"),
        &hex("d0d1c8a799996bf0265b98b5d48ab919"),
    );
}

#[test]
fn published_chacha() {
    // RFC 8439 section 2.8.2.
    vector::<ChaCha20Poly1305>(
        &hex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"),
        &hex("070000004041424344454647").try_into().unwrap(),
        &hex("50515253c0c1c2c3c4c5c6c7"),
        b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.",
        &hex("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6
            3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36
            92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc
            3ff4def08e4b7a9de576d26586cec64b6116"),
        &hex("1ae10b594f09e26a7e902ecbd0600691"),
    );
}

#[test]
fn published_header_masks() {
    // NIST SP 800-38A section F.1.5, first AES-256 ECB block, first five bytes.
    assert_eq!(
        Aes256Gcm::header_mask(
            &hex("603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4"),
            &hex("6bc1bee22e409f96e93d7e117393172a").try_into().unwrap(),
        )
        .unwrap()
        .as_ref(),
        hex("f3eed1bdb5"),
    );
    // RFC 9001 Appendix A.2, client Initial header protection.
    assert_eq!(
        Aes128Gcm::header_mask(
            &hex("9f50449e04a0e810283a1e9933adedd2"),
            &hex("d1b1c98dd7689fb8ec11d242b123dc9b").try_into().unwrap()
        )
        .unwrap()
        .as_ref(),
        hex("437b9aec36")
    );
    // RFC 9001 Appendix A.5.
    assert_eq!(
        ChaCha20Poly1305::header_mask(
            &hex("25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"),
            &hex("5e5cd55c41f69080575d7999c25a5bfb").try_into().unwrap()
        )
        .unwrap()
        .as_ref(),
        hex("aefefe7d03")
    );
}

#[test]
fn chacha_header_protection_accepts_every_counter_boundary() {
    // RFC 9001 section 5.4.4 uses the full unsigned 32-bit sample counter.
    for counter in [0u32, 1, u32::MAX - 1, u32::MAX] {
        let mut sample = [0; 16];
        sample[..4].copy_from_slice(&counter.to_le_bytes());
        assert!(ChaCha20Poly1305::header_mask(&[0; 32], &sample).is_ok());
    }
}

fn properties<A: Aead + HeaderProtection + Clone>() {
    for len in [0, A::KEY - 1, A::KEY + 1] {
        assert!(matches!(
            A::new_from_slice(&vec![0; len]),
            Err(Error::Length)
        ));
        assert_eq!(A::header_mask(&vec![0; len], &[0; 16]), Err(Error::Length));
    }
    let key = A::new_from_slice(&vec![1; A::KEY]).unwrap();
    for len in [0, 1, 15, 16, 17, 64, 1350, 16384] {
        let plain = vec![0x5a; len];
        let aad = b"authenticated header";
        let nonce = [0xa5; 12];
        let mut ciphertext = plain.clone();
        let mut tag = [0; 16];
        key.encrypt_in_place_detached(&nonce, aad, &mut ciphertext, &mut tag)
            .unwrap();
        let mut again = plain.clone();
        let mut again_tag = [0; 16];
        key.clone()
            .encrypt_in_place_detached(&nonce, aad, &mut again, &mut again_tag)
            .unwrap();
        assert_eq!((again, again_tag), (ciphertext.clone(), tag));
        let mut opened = ciphertext.clone();
        key.clone()
            .decrypt_in_place_detached(&nonce, aad, &mut opened, &tag)
            .unwrap();
        assert_eq!(opened, plain);
        // Each position in each authenticated input is independently changed.
        for i in 0..ciphertext.len() {
            let mut changed = ciphertext.clone();
            changed[i] ^= 1;
            assert_eq!(
                key.decrypt_in_place_detached(&nonce, aad, &mut changed, &tag),
                Err(Error::Tag)
            );
        }
        for i in 0..tag.len() {
            let mut changed = tag;
            changed[i] ^= 1;
            assert_eq!(
                key.decrypt_in_place_detached(&nonce, aad, &mut ciphertext.clone(), &changed),
                Err(Error::Tag)
            );
        }
        for i in 0..nonce.len() {
            let mut changed = nonce;
            changed[i] ^= 1;
            assert_eq!(
                key.decrypt_in_place_detached(&changed, aad, &mut ciphertext.clone(), &tag),
                Err(Error::Tag)
            );
        }
        for i in 0..aad.len() {
            let mut changed = *aad;
            changed[i] ^= 1;
            assert_eq!(
                key.decrypt_in_place_detached(&nonce, &changed, &mut ciphertext.clone(), &tag),
                Err(Error::Tag)
            );
        }
    }
}

#[test]
fn ciphers_authenticate_every_input_and_clone_independently() {
    properties::<Aes128Gcm>();
    properties::<Aes256Gcm>();
    properties::<ChaCha20Poly1305>();
}

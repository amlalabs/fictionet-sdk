//! The QUIC version 2 key schedule and packet protection against the RFC 9369
//! appendix A examples.

use fictionet_crypto::{
    Aead, Aes128Gcm, ChaCha20Poly1305, Error, Hash, HeaderProtection, Sha256,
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

// RFC 9369 Appendix A.1.
#[test]
fn published_initial_secrets_keys_and_labels() -> Result<(), Error> {
    let id = hex("8394c8f03e515708")?;
    let initial = Sha256::hkdf_extract(&hex("0dede3def700a6db819381be6e269dcbf9bd2ed9")?, &id);
    assert_eq!(
        initial.as_ref(),
        hex("2062e8b3cd8d52092614b8071d0aa1fb7c2e3ac193f78b280e72d8f5751f6aba")?
    );
    let (client, server) = quic::initial_secrets(Version::V2, &id)?;
    assert_eq!(
        client.as_ref(),
        hex("14ec9d6eb9fd7af83bf5a668bc17a7e283766aade7ecd0891f70f9ff7f4bf47b")?
    );
    assert_eq!(
        server.as_ref(),
        hex("0263db1782731bf4588e7e4d93b7463907cb8cd8200b5da55a8bd488eafc37c1")?
    );
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V2, &client)?;
    assert_eq!(key.as_ref(), hex("8b1a0bc121284290a29e0971b5cd045d")?);
    assert_eq!(iv.as_ref(), hex("91f73e2351d8fa91660e909f")?);
    assert_eq!(hp.as_ref(), hex("45b95e15235d6f45a6b19cbcb0294ba9")?);
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V2, &server)?;
    assert_eq!(key.as_ref(), hex("82db637861d55e1d011f19ea71d5d2a7")?);
    assert_eq!(iv.as_ref(), hex("dd13c276499c0249d3310652")?);
    assert_eq!(hp.as_ref(), hex("edf6d05c83121201b436e16877593c3a")?);
    let mut expanded = [0; 32];
    Sha256::hkdf_expand(
        &initial,
        &[&hex("00200f746c73313320636c69656e7420696e00")?],
        &mut expanded,
    )?;
    assert_eq!(
        expanded.as_ref(),
        hex("14ec9d6eb9fd7af83bf5a668bc17a7e283766aade7ecd0891f70f9ff7f4bf47b")?
    );
    let mut expanded = [0; 32];
    Sha256::hkdf_expand(
        &initial,
        &[&hex("00200f746c7331332073657276657220696e00")?],
        &mut expanded,
    )?;
    assert_eq!(
        expanded.as_ref(),
        hex("0263db1782731bf4588e7e4d93b7463907cb8cd8200b5da55a8bd488eafc37c1")?
    );
    let mut expanded = [0; 16];
    Sha256::hkdf_expand(
        &client,
        &[&hex("001010746c73313320717569637632206b657900")?],
        &mut expanded,
    )?;
    assert_eq!(expanded.as_ref(), hex("8b1a0bc121284290a29e0971b5cd045d")?);
    let mut expanded = [0; 12];
    Sha256::hkdf_expand(
        &client,
        &[&hex("000c0f746c7331332071756963763220697600")?],
        &mut expanded,
    )?;
    assert_eq!(expanded.as_ref(), hex("91f73e2351d8fa91660e909f")?);
    let mut expanded = [0; 16];
    Sha256::hkdf_expand(
        &client,
        &[&hex("00100f746c7331332071756963763220687000")?],
        &mut expanded,
    )?;
    assert_eq!(expanded.as_ref(), hex("45b95e15235d6f45a6b19cbcb0294ba9")?);
    Ok(())
}

// RFC 9369 Appendix A.2.
#[test]
fn published_client_initial_seals_protects_unprotects_and_opens() -> Result<(), Error> {
    let (client, server) = quic::initial_secrets(Version::V2, &hex("8394c8f03e515708")?)?;
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V2, &client)?;
    let _ = server;
    check_packet::<Aes128Gcm>(
        &key,
        &iv,
        &hp,
        &Packet {
            header: "d36b3343cf088394c8f03e5157080000449e00000002",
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
            protected: "d76b3343cf088394c8f03e5157080000449ea0c95e82ffe67b6abcdb4298b485
        dd04de806071bf03dceebfa162e75d6c96058bdbfb127cdfcbf903388e99ad04
        9f9a3dd4425ae4d0992cfff18ecf0fdb5a842d09747052f17ac2053d21f57c5d
        250f2c4f0e0202b70785b7946e992e58a59ac52dea6774d4f03b55545243cf1a
        12834e3f249a78d395e0d18f4d766004f1a2674802a747eaa901c3f10cda5500
        cb9122faa9f1df66c392079a1b40f0de1c6054196a11cbea40afb6ef5253cd68
        18f6625efce3b6def6ba7e4b37a40f7732e093daa7d52190935b8da58976ff33
        12ae50b187c1433c0f028edcc4c2838b6a9bfc226ca4b4530e7a4ccee1bfa2a3
        d396ae5a3fb512384b2fdd851f784a65e03f2c4fbe11a53c7777c023462239dd
        6f7521a3f6c7d5dd3ec9b3f233773d4b46d23cc375eb198c63301c21801f6520
        bcfb7966fc49b393f0061d974a2706df8c4a9449f11d7f3d2dcbb90c6b877045
        636e7c0c0fe4eb0f697545460c806910d2c355f1d253bc9d2452aaa549e27a1f
        ac7cf4ed77f322e8fa894b6a83810a34b361901751a6f5eb65a0326e07de7c12
        16ccce2d0193f958bb3850a833f7ae432b65bc5a53975c155aa4bcb4f7b2c4e5
        4df16efaf6ddea94e2c50b4cd1dfe06017e0e9d02900cffe1935e0491d77ffb4
        fdf85290fdd893d577b1131a610ef6a5c32b2ee0293617a37cbb08b847741c3b
        8017c25ca9052ca1079d8b78aebd47876d330a30f6a8c6d61dd1ab5589329de7
        14d19d61370f8149748c72f132f0fc99f34d766c6938597040d8f9e2bb522ff9
        9c63a344d6a2ae8aa8e51b7b90a4a806105fcbca31506c446151adfeceb51b91
        abfe43960977c87471cf9ad4074d30e10d6a7f03c63bd5d4317f68ff325ba3bd
        80bf4dc8b52a0ba031758022eb025cdd770b44d6d6cf0670f4e990b22347a7db
        848265e3e5eb72dfe8299ad7481a408322cac55786e52f633b2fb6b614eaed18
        d703dd84045a274ae8bfa73379661388d6991fe39b0d93debb41700b41f90a15
        c4d526250235ddcd6776fc77bc97e7a417ebcb31600d01e57f32162a8560cacc
        7e27a096d37a1a86952ec71bd89a3e9a30a2a26162984d7740f81193e8238e61
        f6b5b984d4d3dfa033c1bb7e4f0037febf406d91c0dccf32acf423cfa1e70710
        10d3f270121b493ce85054ef58bada42310138fe081adb04e2bd901f2f13458b
        3d6758158197107c14ebb193230cd1157380aa79cae1374a7c1e5bbcb80ee23e
        06ebfde206bfb0fcbc0edc4ebec309661bdd908d532eb0c6adc38b7ca7331dce
        8dfce39ab71e7c32d318d136b6100671a1ae6a6600e3899f31f0eed19e3417d1
        34b90c9058f8632c798d4490da4987307cba922d61c39805d072b589bd52fdf1
        e86215c2d54e6670e07383a27bbffb5addf47d66aa85a0c6f9f32e59d85a44dd
        5d3b22dc2be80919b490437ae4f36a0ae55edf1d0b5cb4e9a3ecabee93dfc6e3
        8d209d0fa6536d27a5d6fbb17641cde27525d61093f1b28072d111b2b4ae5f89
        d5974ee12e5cf7d5da4d6a31123041f33e61407e76cffcdcfd7e19ba58cf4b53
        6f4c4938ae79324dc402894b44faf8afbab35282ab659d13c93f70412e85cb19
        9a37ddec600545473cfb5a05e08d0b209973b2172b4d21fb69745a262ccde96b
        a18b2faa745b6fe189cf772a9f84cbfc",
            sample: "ffe67b6abcdb4298b485dd04de806071",
            mask: "94a0c95e80",
            masked_header: "d76b3343cf088394c8f03e5157080000449ea0c95e82",
            nonce: None,
            ciphertext: None,
        },
    )
}

// RFC 9369 Appendix A.3.
#[test]
fn published_server_initial_seals_protects_unprotects_and_opens() -> Result<(), Error> {
    let (client, server) = quic::initial_secrets(Version::V2, &hex("8394c8f03e515708")?)?;
    let (key, iv, hp) = quic::packet_keys::<Sha256, 16>(Version::V2, &server)?;
    let _ = client;
    check_packet::<Aes128Gcm>(
        &key,
        &iv,
        &hp,
        &Packet {
            header: "d16b3343cf0008f067a5502a4262b50040750001",
            payload: "02000000000600405a020000560303eefce7f7b37ba1d1632e96677825ddf739
        88cfc79825df566dc5430b9a045a1200130100002e00330024001d00209d3c94
        0d89690b84d08a60993c144eca684d1081287c834d5311bcf32bb9da1a002b00
        020304",
            padded_length: None,
            number: 1,
            number_offset: 18,
            number_length: 2,
            protected: "dc6b3343cf0008f067a5502a4262b5004075d92faaf16f05d8a4398c47089698
        baeea26b91eb761d9b89237bbf87263017915358230035f7fd3945d88965cf17
        f9af6e16886c61bfc703106fbaf3cb4cfa52382dd16a393e42757507698075b2
        c984c707f0a0812d8cd5a6881eaf21ceda98f4bd23f6fe1a3e2c43edd9ce7ca8
        4bed8521e2e140",
            sample: "6f05d8a4398c47089698baeea26b91eb",
            mask: "4dd92e91ea",
            masked_header: "dc6b3343cf0008f067a5502a4262b5004075d92f",
            nonce: None,
            ciphertext: None,
        },
    )
}

// RFC 9369 Appendix A.4 and section 3.3.3.
#[test]
fn published_retry_authenticates_the_original_destination() -> Result<(), Error> {
    let retry = hex("cf6b3343cf0008f067a5502a4262b5746f6b656ec8646ce8bfe33952d955543665dcc7b6")?;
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
    assert_eq!(&quic::retry_tag(Version::V2, &storage)?, tag);
    quic::verify_retry_tag(Version::V2, &storage, tag)?;
    for i in 0..storage.len() {
        let byte = storage.get_mut(i).ok_or(Error::Length)?;
        *byte ^= 1;
        assert!(matches!(
            quic::verify_retry_tag(Version::V2, &storage, tag),
            Err(Error::Tag)
        ));
        *storage.get_mut(i).ok_or(Error::Length)? ^= 1;
    }
    for i in 0..tag.len() {
        let mut corrupted = *tag;
        *corrupted.get_mut(i).ok_or(Error::Length)? ^= 1;
        assert!(matches!(
            quic::verify_retry_tag(Version::V2, &storage, &corrupted),
            Err(Error::Tag)
        ));
    }
    Ok(())
}

// RFC 9369 Appendix A.5.
#[test]
fn published_short_header_packet_and_key_update() -> Result<(), Error> {
    let secret: [u8; 32] = hex("9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b")?
        .try_into()
        .map_err(|_| Error::Length)?;
    let (key, iv, hp) = quic::packet_keys::<Sha256, 32>(Version::V2, &secret)?;
    assert_eq!(
        key.as_ref(),
        hex("3bfcddd72bcf02541d7fa0dd1f5f9eeea817e09a6963a0e6c7df0f9a1bab90f2")?
    );
    assert_eq!(iv.as_ref(), hex("a6b5bc6ab7dafce30ffff5dd")?);
    assert_eq!(
        hp.as_ref(),
        hex("d659760d2ba434a226fd37b35c69e2da8211d10c4f12538787d65645d5d1b8e2")?
    );
    assert_eq!(
        quic::next_secret::<Sha256>(Version::V2, &secret)?.as_ref(),
        hex("c69374c49e3d2a9466fa689e49d476db5d0dfbc87d32ceeaa6343fd0ae4c7d88")?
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
            protected: "5558b1c60ae7b6b932bc27d786f4bc2bb20f2162ba",
            sample: "e7b6b932bc27d786f4bc2bb20f2162ba",
            mask: "97580e32bf",
            masked_header: "5558b1c6",
            nonce: Some("a6b5bc6ab7dafce328ff4a29"),
            ciphertext: Some("0ae7b6b932bc27d786f4bc2bb20f2162ba"),
        },
    )
}

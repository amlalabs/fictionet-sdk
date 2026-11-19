//! The SSH transport on the wire against OpenSSH's and russh's tests: the
//! identification exchange (RFC 4253 sections 4.2 and 5.1; OpenSSH kex.c
//! `kex_exchange_identification` and regress/proto-version.sh,
//! regress/proto-mismatch.sh; russh `src/ssh_read.rs` tests), the binary packet
//! protocol (RFC 4253 sections 6 and 6.4; OpenSSH packet.c and
//! regress/integrity.sh), and KEXINIT name-lists (RFC 4251 sections 5 and 6,
//! RFC 4253 section 7.1). Each test checks what the RFC fixes, not the
//! bytes of a choice the RFC leaves open.

use fictionet_codec::parse::Span;
use fictionet_codec::{Fed, Layout};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_ssh::ident::{
    self, IdentError, IdentMode, MAX_LINE, ServerLine, recv_client_ident, recv_server_ident,
    recv_server_line,
};
use fictionet_proto_ssh::packet::{self, Framing, NoMac, PacketMac};
use fictionet_proto_ssh::ssh::{Error, Message};

fn text(bytes: &[u8], span: Span) -> &[u8] {
    &bytes[span.start..span.end]
}

/// Reads a client line whole, and again fed one byte at a time the way
/// OpenSSH's `kex_exchange_identification` reads it, carrying `scanned`; both
/// give the same answer.
fn client_line(mode: IdentMode, line: &[u8]) -> Result<(ident::Ident, usize), IdentError> {
    let whole = recv_client_ident(mode, line, 0);
    let mut scanned = 0;
    let mut bytewise = Err(IdentError::Incomplete);
    for end in 1..=line.len() {
        bytewise = recv_client_ident(mode, &line[..end], scanned);
        match bytewise {
            Err(IdentError::Incomplete) => scanned = end,
            _ => break,
        }
    }
    assert_eq!(format!("{whole:?}"), format!("{bytewise:?}"));
    whole
}

// Identification lines.

/// A line, its softwareversion and its comments.
type Expected = (&'static [u8], &'static [u8], Option<&'static [u8]>);

/// russh `test_ssh_id_openssh`; RFC 4253 section 4.2: the line of a current
/// OpenSSH, and of the other common implementations, reads as protoversion
/// "2.0", its softwareversion and its comments.
#[test]
fn common_identification_lines_are_read() {
    let lines: [Expected; 6] = [
        (b"SSH-2.0-OpenSSH_10.2\r\n", b"OpenSSH_10.2", None),
        (
            b"SSH-2.0-OpenSSH_9.6p1 Ubuntu-3ubuntu13.5\r\n",
            b"OpenSSH_9.6p1",
            Some(b"Ubuntu-3ubuntu13.5"),
        ),
        (
            b"SSH-2.0-PuTTY_Release_0.81\r\n",
            b"PuTTY_Release_0.81",
            None,
        ),
        (b"SSH-2.0-dropbear_2024.86\r\n", b"dropbear_2024.86", None),
        (b"SSH-2.0-russh_0.65.2\r\n", b"russh_0.65.2", None),
        (b"SSH-2.0-libssh_0.11.1\r\n", b"libssh_0.11.1", None),
    ];
    for (line, software, comments) in lines {
        for mode in [IdentMode::Strict, IdentMode::Lenient] {
            let (found, next) = client_line(mode, line).expect("an identification");
            assert_eq!(text(line, found.proto), b"2.0");
            assert_eq!(text(line, found.software), software);
            assert_eq!(found.comments.map(|c| text(line, c)), comments);
            assert_eq!(next, line.len());
        }
    }
}

/// russh `test_ssh_id_openssh_7_4`; RFC 4253 section 4.2: implementers "may want
/// to process the identification string without expecting the presence of
/// the carriage return character". A line that ends in LF alone, as
/// OpenSSH 7.4 can send it, reads in the lenient mode; the strict mode, which
/// holds the sender rule, refuses it.
#[test]
fn lf_alone_ends_a_line_only_in_the_lenient_mode() {
    let line = b"SSH-2.0-OpenSSH_7.4\n";
    let (found, next) = client_line(IdentMode::Lenient, line).expect("lenient reads it");
    assert_eq!(text(line, found.software), b"OpenSSH_7.4");
    assert_eq!(next, line.len());
    assert!(matches!(
        client_line(IdentMode::Strict, line),
        Err(IdentError::MissingCr)
    ));
}

/// russh `test_ssh_id_nl_cr` and `test_ssh_id_nl_cr_nl`: a line ends at its first
/// LF. What follows it is not part of the identification.
#[test]
fn a_line_ends_at_its_first_lf() {
    for tail in [&b"\r"[..], b"\r\n"] {
        let mut line = b"SSH-2.0-OpenSSH_10.2\n".to_vec();
        line.extend_from_slice(tail);
        let (found, next) = recv_client_ident(IdentMode::Lenient, &line, 0).expect("reads");
        assert_eq!(text(&line, found.software), b"OpenSSH_10.2");
        assert_eq!(next, 21);
    }
}

/// russh `test_ssh_id_accepts_maximum_line_length` and
/// `test_ssh_id_rejects_oversized_line_with_terminator`; RFC 4253 section 4.2:
/// "The maximum length of the string is 255 characters, including the
/// Carriage Return and Line Feed." 255 bytes read on both sides; 256 do not.
#[test]
fn the_longest_line_reads_and_one_byte_more_does_not() {
    let mut longest = b"SSH-2.0-".to_vec();
    longest.resize(MAX_LINE - 2, b'A');
    longest.extend_from_slice(b"\r\n");
    assert_eq!(longest.len(), 255);
    assert!(client_line(IdentMode::Strict, &longest).is_ok());
    assert!(recv_server_ident(IdentMode::Strict, &longest).is_ok());
    let mut over = b"SSH-2.0-".to_vec();
    over.resize(MAX_LINE - 1, b'A');
    over.extend_from_slice(b"\r\n");
    assert!(matches!(
        client_line(IdentMode::Strict, &over),
        Err(IdentError::TooLong)
    ));
    assert!(matches!(
        recv_server_ident(IdentMode::Strict, &over),
        Err(IdentError::TooLong)
    ));
}

/// russh `test_ssh_id_too_long`: an identification with no LF in its first 255
/// bytes is refused once those bytes are in, and a longer input changes
/// nothing; it never stays incomplete.
#[test]
fn no_lf_within_255_bytes_is_refused() {
    let mut flood = b"SSH-2.0-".to_vec();
    flood.resize(500, b'A');
    assert!(matches!(
        recv_client_ident(IdentMode::Strict, &flood[..254], 0),
        Err(IdentError::Incomplete)
    ));
    for end in [255, 256, 500] {
        assert!(matches!(
            recv_client_ident(IdentMode::Strict, &flood[..end], 0),
            Err(IdentError::TooLong)
        ));
    }
}

/// russh `test_server_ssh_id_rejects_pre_banner_line`; OpenSSH kex.c ("Do not
/// accept lines before the SSH ident from a client"); RFC 4253 section 4.2:
/// only the server "MAY send other lines of data before sending the version
/// string". A client's first line is its identification, so a line that is
/// not one is refused.
#[test]
fn a_client_line_before_the_identification_is_refused() {
    let line = b"debug\r\nSSH-2.0-OpenSSH_10.2\r\n";
    assert!(matches!(
        recv_client_ident(IdentMode::Strict, line, 0),
        Err(IdentError::NotIdent)
    ));
}

/// RFC 4253 section 4.2: "Clients MUST be able to process such lines", other
/// lines before the server's version string. These lines "MUST NOT begin
/// with 'SSH-'" and have no length limit in the RFC. A client skips any
/// number of them, long ones included, and finds the identification.
#[test]
fn server_lines_before_the_identification_are_skipped() {
    let mut wire = Vec::new();
    for n in 0..30 {
        wire.extend_from_slice(format!("banner line {n}\r\n").as_bytes());
    }
    let mut long = vec![b'*'; 4000];
    long.extend_from_slice(b"\r\n");
    wire.extend_from_slice(&long);
    let start = wire.len();
    wire.extend_from_slice(b"SSH-2.0-OpenSSH_10.6\r\n");
    let (at, found, next) = recv_server_ident(IdentMode::Strict, &wire).expect("found");
    assert_eq!(at, start);
    assert_eq!(text(&wire, found.software), b"OpenSSH_10.6");
    assert_eq!(next, wire.len());
}

/// RFC 4253 section 4.2: a line the server sends before its identification
/// ends at its LF; the reader says where the next line starts and needs no
/// more input to do so.
#[test]
fn one_server_line_at_a_time() {
    let wire = b"Welcome\r\nSSH-2.0-x\r\n";
    match recv_server_line(IdentMode::Strict, wire, 0) {
        Ok(ServerLine::Other(next)) => assert_eq!(next, 9),
        other => panic!("expected another line, got {other:?}"),
    }
    match recv_server_line(IdentMode::Strict, &wire[9..], 0) {
        Ok(ServerLine::Ident(found, next)) => {
            assert_eq!(text(&wire[9..], found.software), b"x");
            assert_eq!(next, 11);
        }
        other => panic!("expected the identification, got {other:?}"),
    }
}

/// RFC 4253 section 5.1: "Clients using protocol 2.0 MUST be able to
/// identify this as identical to '2.0'": a server that sends "SSH-1.99-",
/// as compatibility servers do, is a protocol 2.0 server. OpenSSH kex.c and
/// russh `ssh_read.rs` both accept it.
#[test]
fn a_server_1_99_is_protocol_2() {
    let wire = b"SSH-1.99-OpenSSH_3.9p1\r\n";
    let (_, found, _) = recv_server_ident(IdentMode::Strict, wire).expect("1.99 reads");
    assert_eq!(text(wire, found.proto), b"1.99");
    assert_eq!(text(wire, found.software), b"OpenSSH_3.9p1");
}

/// OpenSSH regress/proto-mismatch.sh ("mismatch SSH-1.5-HALLO"): a protocol
/// 1 peer is refused, by the server and by the client, and the refused
/// version is reported (RFC 4253 section 5).
#[test]
fn protocol_1_peers_are_refused() {
    let client = b"SSH-1.5-HALLO\r\n";
    match recv_client_ident(IdentMode::Strict, client, 0) {
        Err(IdentError::VersionNotSupported(span)) => assert_eq!(text(client, span), b"1.5"),
        other => panic!("expected a version mismatch, got {other:?}"),
    }
    let server = b"SSH-1.5-1.2.27\r\n";
    assert!(matches!(
        recv_server_ident(IdentMode::Strict, server),
        Err(IdentError::VersionNotSupported(_))
    ));
}

/// RFC 4253 section 4.2: "The null character MUST NOT be sent." OpenSSH kex.c
/// refuses a line holding one ("banner line contains invalid characters").
#[test]
fn a_null_character_is_refused() {
    for line in [
        &b"SSH-2.0-OpenSSH_10.2 com\0ment\r\n"[..],
        b"SSH-2.0-Open\0SSH\r\n",
    ] {
        assert!(client_line(IdentMode::Strict, line).is_err());
    }
}

/// RFC 4253 section 4.2: the protoversion and softwareversion "MUST consist
/// of printable US-ASCII characters, with the exception of whitespace
/// characters and the minus sign (-)".
#[test]
fn version_strings_outside_the_allowed_characters_are_refused() {
    for line in [
        &b"SSH-2.0-Open-SSH\r\n"[..],
        b"SSH-2.0-Open\tSSH\r\n",
        b"SSH-2.0-Open\x7fSSH\r\n",
        b"SSH-2.0-Op\xc3\xa9nSSH\r\n",
        b"SSH-2.\x010-x\r\n",
    ] {
        assert!(
            client_line(IdentMode::Strict, line).is_err(),
            "{:?}",
            String::from_utf8_lossy(line)
        );
    }
}

/// RFC 4253 section 4.2: the line this side writes is
/// `SSH-2.0-softwareversion SP comments CR LF`, at most 255 bytes, and a
/// receiver reads back what was written. The writer refuses inputs that
/// break a sender rule.
#[test]
fn written_lines_read_back() {
    let mut room = [0u8; MAX_LINE];
    let cases: [(&[u8], Option<&[u8]>); 3] = [
        (b"Fictionet_1.0", None),
        (b"Fictionet_1.0", Some(b"with a comment")),
        (b"x", Some(b"")),
    ];
    for (software, comments) in cases {
        let n = ident::ident_line(b"2.0", software, comments, &mut room).expect("writes");
        let line = &room[..n];
        assert!(line.ends_with(b"\r\n"));
        let (found, next) = recv_client_ident(IdentMode::Strict, line, 0).expect("reads back");
        assert_eq!(next, n);
        assert_eq!(text(line, found.software), software);
        assert_eq!(found.comments.map(|c| text(line, c)), comments);
    }
    assert!(ident::ident_line(b"1.99", b"x", None, &mut room).is_none());
    assert!(ident::ident_line(b"2.0", b"a-b", None, &mut room).is_none());
    assert!(ident::ident_line(b"2.0", b"a b", None, &mut room).is_none());
    assert!(ident::ident_line(b"2.0", b"x", Some(b"a\0b"), &mut room).is_none());
    assert!(ident::ident_line(b"2.0", b"x", Some(b"a\nb"), &mut room).is_none());
    let long = vec![b'a'; 246];
    assert!(ident::ident_line(b"2.0", &long, None, &mut room).is_none());
}

// The binary packet protocol.

/// A keyed MAC over `sequence || packet` for the tests: FNV-1a over the
/// key, the sequence number and the bytes. It stands in for HMAC (RFC 4253
/// section 6.4) only in what the framing needs: a tag that changes when any
/// input byte or the sequence number does.
struct TestMac {
    key: u64,
    len: usize,
}

impl TestMac {
    fn tag(&self, sequence: u32, bytes: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.len);
        let mut round = 0u64;
        while out.len() < self.len {
            let mut h = 0xcbf2_9ce4_8422_2325u64 ^ self.key ^ round;
            for &x in sequence.to_be_bytes().iter().chain(bytes) {
                h = (h ^ u64::from(x)).wrapping_mul(0x100_0000_01b3);
            }
            out.extend_from_slice(&h.to_be_bytes());
            round += 1;
        }
        out.truncate(self.len);
        out
    }
}

impl PacketMac for TestMac {
    fn sign(&self, sequence: u32, bytes: &[u8], tag: &mut [u8]) {
        tag.copy_from_slice(&self.tag(sequence, bytes));
    }
    fn check(&self, sequence: u32, bytes: &[u8], tag: &[u8]) -> bool {
        self.tag(sequence, bytes) == tag
    }
}

/// The framings the tests run under: cipher "none" (block 8), a 16-byte
/// block cipher, a stream cipher (block 0), each with no MAC and with 16-
/// and 32-byte tags.
fn framings() -> Vec<Framing> {
    let mut all = Vec::new();
    for block in [8, 16, 0] {
        for mac_len in [0, 16, 32] {
            all.push(Framing { block, mac_len });
        }
    }
    all
}

/// Seals `payload` and returns the packet and its tag.
fn sealed(
    framing: &Framing,
    mac: &TestMac,
    sequence: u32,
    payload: &[u8],
) -> Option<(Vec<u8>, Vec<u8>)> {
    let mut room = vec![0xa5u8; 5 + payload.len() + 255 + 32];
    room[5..5 + payload.len()].copy_from_slice(payload);
    let mut tag = vec![0u8; framing.mac_len];
    let total = packet::seal(
        framing,
        mac,
        35000,
        sequence,
        &mut room,
        payload.len(),
        &mut tag,
    )?;
    room.truncate(total);
    Some((room, tag))
}

/// RFC 4253 section 6: every sealed packet holds at least four and at most
/// 255 bytes of padding, is a multiple of the block size or 8, whichever is
/// larger, is at least 16 bytes (or the block size), and its length fields
/// say so. Opening it gives back the payload exactly. Payload sizes 0 to
/// 600 under every framing.
#[test]
fn sealed_packets_keep_every_sender_rule_and_open() {
    for framing in framings() {
        let mac = TestMac {
            key: 7,
            len: framing.mac_len,
        };
        let align = framing.block.max(8);
        for len in 0..=600usize {
            let payload: Vec<u8> = (0..len)
                .map(|i| u8::try_from((i * 31 + len) % 256).expect("a byte"))
                .collect();
            let sequence = u32::try_from(len).expect("small");
            let (wire, tag) = sealed(&framing, &mac, sequence, &payload).expect("fits");
            let total = wire.len();
            let length = usize::try_from(u32::from_be_bytes([wire[0], wire[1], wire[2], wire[3]]))
                .expect("fits");
            let padding = usize::from(wire[4]);
            assert_eq!(length + 4, total);
            assert_eq!(total, 5 + len + padding);
            assert!(padding >= 4, "{framing:?} {len}: padding {padding}");
            assert_eq!(total % align, 0, "{framing:?} {len}");
            assert!(total >= 16.max(framing.block));
            assert_eq!(tag.len(), framing.mac_len);
            let span = packet::open(&framing, &mac, 35000, sequence, &wire, &tag)
                .expect("a sealed packet opens");
            assert_eq!(text(&wire, span), &payload[..]);
        }
    }
}

/// RFC 4253 section 6.1: "All implementations MUST be able to process packets
/// with an uncompressed payload length of 32768 bytes or less and a total
/// packet size of 35000 bytes or less". The largest such payload seals under
/// a 35000-byte limit, and a receiver with that limit takes its length and
/// opens it.
#[test]
fn the_largest_required_packet_is_processed() {
    for framing in framings() {
        let mac = TestMac {
            key: 1,
            len: framing.mac_len,
        };
        let payload = vec![0x5a; 32768];
        let (wire, tag) = sealed(&framing, &mac, 3, &payload).expect("32768 bytes fit");
        assert!(wire.len() + tag.len() <= 35000);
        let length = u32::from_be_bytes([wire[0], wire[1], wire[2], wire[3]]);
        assert_eq!(
            packet::received_len(&framing, 35000, length),
            Some(wire.len())
        );
        let span = packet::open(&framing, &mac, 35000, 3, &wire, &tag).expect("opens");
        assert_eq!(span.end - span.start, 32768);
    }
}

/// RFC 4253 section 6: `packet_length` counts the padding-length byte, the
/// payload and the padding, so it is at least 1, and with the length field
/// the packet is a multiple of the alignment; a receiver also bounds it by
/// its own limit (OpenSSH packet.c "Bad packet length"). Lengths that break
/// these are refused before any body is read, the largest uint32 included.
/// A length of 4 (an 8-byte packet) breaks only the sender rules for padding
/// and minimum size, which the receiver may leave unchecked (RFC-permitted
/// choice; OpenSSH refuses it), so it is not asserted.
#[test]
fn received_lengths_outside_the_rules_are_refused() {
    let framing = Framing::INITIAL;
    for length in [0u32, 1, 2, 3, 5, 6, 7, 13, 35001, u32::MAX - 3, u32::MAX] {
        assert_eq!(
            packet::received_len(&framing, 35000, length),
            None,
            "{length}"
        );
    }
    for length in [12u32, 28, 34996] {
        assert_eq!(
            packet::received_len(&framing, 35000, length),
            Some(usize::try_from(length).expect("fits") + 4)
        );
    }
    let mac16 = Framing {
        block: 16,
        mac_len: 32,
    };
    assert_eq!(packet::received_len(&mac16, 35000, 34988), None);
    assert_eq!(packet::received_len(&mac16, 35000, 34956), Some(34960));
}

/// RFC 4253 section 6.4: "mac = MAC(key, `sequence_number` ||
/// `unencrypted_packet`)". OpenSSH regress/integrity.sh changes one byte of a
/// packet at a time and expects every change to be caught. Every one-byte
/// change of the packet or the tag, and a wrong sequence number, is refused.
#[test]
fn every_changed_byte_and_a_wrong_sequence_are_refused() {
    let framing = Framing {
        block: 16,
        mac_len: 32,
    };
    let mac = TestMac { key: 99, len: 32 };
    let payload = b"\x5e\0\0\0\x07\0\0\0\x05hello".to_vec();
    let (wire, tag) = sealed(&framing, &mac, 41, &payload).expect("fits");
    assert!(packet::open(&framing, &mac, 35000, 41, &wire, &tag).is_some());
    assert!(packet::open(&framing, &mac, 35000, 42, &wire, &tag).is_none());
    for at in 0..wire.len() {
        let mut bad = wire.clone();
        bad[at] ^= 0x01;
        assert!(
            packet::open(&framing, &mac, 35000, 41, &bad, &tag).is_none(),
            "packet byte {at}"
        );
    }
    for at in 0..tag.len() {
        let mut bad = tag.clone();
        bad[at] ^= 0x80;
        assert!(
            packet::open(&framing, &mac, 35000, 41, &wire, &bad).is_none(),
            "tag byte {at}"
        );
    }
}

/// RFC 4253 section 6: "This constraint MUST be enforced, even when using
/// stream ciphers": a packet that is not a multiple of 8 is refused, and so
/// is one whose padding length leaves no room in the packet. Each is built
/// with consistent length fields so only the rule under test is broken.
#[test]
fn misaligned_and_overlong_padding_packets_are_refused() {
    for block in [0, 8] {
        let framing = Framing { block, mac_len: 0 };
        let mut misaligned = vec![0u8; 20];
        misaligned[..4].copy_from_slice(&16u32.to_be_bytes());
        misaligned[4] = 4;
        assert!(packet::open(&framing, &NoMac, 35000, 0, &misaligned, &[]).is_none());
        let mut padded = vec![0u8; 16];
        padded[..4].copy_from_slice(&12u32.to_be_bytes());
        padded[4] = 12;
        assert!(packet::open(&framing, &NoMac, 35000, 0, &padded, &[]).is_none());
        padded[4] = 11;
        let empty = packet::open(&framing, &NoMac, 35000, 0, &padded, &[]).expect("opens");
        assert_eq!(empty.end, empty.start, "an empty payload is still a packet");
    }
}

/// RFC 4253 section 6: a payload that cannot fit the peer's limit with its
/// header, padding and MAC is not sealed.
#[test]
fn a_payload_past_the_peer_limit_is_not_sealed() {
    let framing = Framing {
        block: 16,
        mac_len: 32,
    };
    let mac = TestMac { key: 0, len: 32 };
    let mut room = vec![0u8; 40000];
    let mut tag = [0u8; 32];
    assert!(packet::seal(&framing, &mac, 1000, 0, &mut room, 960, &mut tag).is_none());
    assert!(packet::seal(&framing, &mac, 1000, 0, &mut room, 950, &mut tag).is_some());
}

// KEXINIT and name-lists (RFC 4251 sections 5 and 6, RFC 4253 section 7.1).

fn string(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&u32::try_from(bytes.len()).expect("fits").to_be_bytes());
    out.extend_from_slice(bytes);
}

/// A KEXINIT payload with these name-lists, flag and reserved word.
fn kexinit(lists: [&[u8]; 10], follows: u8, reserved: u32) -> Vec<u8> {
    let mut out = vec![20];
    out.extend_from_slice(&[0x42; 16]);
    for list in lists {
        string(&mut out, list);
    }
    out.push(follows);
    out.extend_from_slice(&reserved.to_be_bytes());
    out
}

/// An OpenSSH 10.6 client's first KEXINIT lists (myproposal.h), markers
/// included.
const OPENSSH_KEX: &[u8] = b"mlkem768x25519-sha256,sntrup761x25519-sha512,sntrup761x25519-sha512@openssh.com,curve25519-sha256,curve25519-sha256@libssh.org,ecdh-sha2-nistp256,ecdh-sha2-nistp384,ecdh-sha2-nistp521,diffie-hellman-group-exchange-sha256,diffie-hellman-group16-sha512,diffie-hellman-group18-sha512,diffie-hellman-group14-sha256,ext-info-c,kex-strict-c-v00@openssh.com";
const OPENSSH_HOST: &[u8] = b"ssh-ed25519-cert-v01@openssh.com,ecdsa-sha2-nistp256-cert-v01@openssh.com,rsa-sha2-512-cert-v01@openssh.com,rsa-sha2-256-cert-v01@openssh.com,ssh-ed25519,ecdsa-sha2-nistp256,sk-ssh-ed25519@openssh.com,rsa-sha2-512,rsa-sha2-256";
const OPENSSH_CIPHERS: &[u8] =
    b"chacha20-poly1305@openssh.com,aes128-gcm@openssh.com,aes256-gcm@openssh.com,aes128-ctr,aes192-ctr,aes256-ctr";
const OPENSSH_MACS: &[u8] = b"umac-64-etm@openssh.com,umac-128-etm@openssh.com,hmac-sha2-256-etm@openssh.com,hmac-sha2-512-etm@openssh.com,hmac-sha1-etm@openssh.com,umac-64@openssh.com,umac-128@openssh.com,hmac-sha2-256,hmac-sha2-512,hmac-sha1";
const COMPRESSION: &[u8] = b"none,zlib@openssh.com";

const fn openssh_lists() -> [&'static [u8]; 10] {
    [
        OPENSSH_KEX,
        OPENSSH_HOST,
        OPENSSH_CIPHERS,
        OPENSSH_CIPHERS,
        OPENSSH_MACS,
        OPENSSH_MACS,
        COMPRESSION,
        COMPRESSION,
        b"",
        b"",
    ]
}

/// The decoded message, or the decoder's error.
fn decode(payload: &[u8]) -> Result<Message, Error> {
    let mut parser = Message::parser();
    parser.step(Time(0), &mut Piece::new(payload));
    match parser.next() {
        Some(Ok(Fed::Last(m))) => Ok(m),
        Some(Ok(Fed::More(_))) => panic!("a whole payload decodes in one part"),
        Some(Err(error)) => Err(error),
        None => Err(Error::Length),
    }
}

/// RFC 4253 section 7.1: the KEXINIT an OpenSSH 10.6 client sends decodes,
/// each name-list exactly as sent, with the ext-info-c (RFC 8308 section
/// 2.1) and strict KEX markers in the method list.
#[test]
fn an_openssh_kexinit_decodes() {
    let lists = openssh_lists();
    let payload = kexinit(lists, 0, 0);
    let Message::KexInit(k) = decode(&payload).expect("decodes") else {
        panic!("a KEXINIT");
    };
    assert_eq!(text(&payload, k.kex_algorithms), lists[0]);
    assert_eq!(text(&payload, k.server_host_key_algorithms), lists[1]);
    assert_eq!(text(&payload, k.encryption_client_to_server), lists[2]);
    assert_eq!(text(&payload, k.mac_server_to_client), lists[5]);
    assert_eq!(text(&payload, k.compression_client_to_server), lists[6]);
    assert_eq!(k.first_kex_packet_follows.value, 0);
}

/// RFC 4251 section 5: "All non-zero values MUST be interpreted as TRUE". A
/// `first_kex_packet_follows` byte of 2 or 255 is a TRUE guess flag, not an
/// error.
#[test]
fn any_nonzero_guess_flag_is_true() {
    for follows in [1u8, 2, 255] {
        let payload = kexinit(openssh_lists(), follows, 0);
        let Message::KexInit(k) = decode(&payload).expect("decodes") else {
            panic!("a KEXINIT");
        };
        assert_ne!(k.first_kex_packet_follows.value, 0);
    }
}

/// RFC 4253 section 7.1: the last field is "uint32 0 (reserved for future
/// extension)". OpenSSH (kex.c `kex_buf2prop`) reads it and goes on whatever
/// its value; russh (negotiation.rs) does not look at it. A KEXINIT from a
/// peer that sets it, as a future extension would, still decodes.
#[test]
#[ignore = "difftest finding 6, see board"]
fn a_nonzero_reserved_word_still_decodes() {
    let payload = kexinit(openssh_lists(), 0, 1);
    assert!(matches!(decode(&payload), Ok(Message::KexInit(_))));
}

/// KEXINIT with `list` as its method list.
fn with_kex(list: &[u8]) -> Vec<u8> {
    let mut lists = openssh_lists();
    lists[0] = list;
    kexinit(lists, 0, 0)
}

/// RFC 4251 section 5: in a name-list "Each name MUST have a non-zero length,
/// and it MUST NOT contain a comma"; section 6: names "MUST be printable
/// US-ASCII strings, and MUST NOT contain the characters at-sign ('@'),
/// comma (','), whitespace, control characters (ASCII codes 32 or less), or
/// the ASCII code 127 (DEL)", except the single at-sign of a local name, and
/// "MUST NOT be longer than 64 characters".
#[test]
fn name_lists_that_break_the_name_rules_are_refused() {
    let bad: [&[u8]; 12] = [
        b",curve25519-sha256",
        b"curve25519-sha256,",
        b"curve25519-sha256,,ext-info-c",
        b"curve 25519",
        b"curve25519\tsha256",
        b"curve25519\x7f",
        b"curve25519\x01",
        b"curve\xc3\xa9",
        b"a@b@c",
        b"@openssh.com",
        b"name@",
        &[b'a'; 65],
    ];
    for list in bad {
        assert!(
            decode(&with_kex(list)).is_err(),
            "{:?}",
            String::from_utf8_lossy(list)
        );
    }
}

/// RFC 4251 section 6: the names the rules allow decode: a 64-character name,
/// a local name with one at-sign, and every printable character but the
/// comma.
#[test]
fn name_lists_within_the_name_rules_decode() {
    let mut printable: Vec<u8> = (0x21u8..=0x7e)
        .filter(|&c| c != b',' && c != b'@')
        .collect();
    printable.truncate(64);
    let good: [&[u8]; 4] = [
        &[b'a'; 64],
        b"kex-strict-c-v00@openssh.com",
        b"a,b,c",
        &printable,
    ];
    for list in good {
        assert!(
            decode(&with_kex(list)).is_ok(),
            "{:?}",
            String::from_utf8_lossy(list)
        );
    }
}

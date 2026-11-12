//! Kani proofs on the SSH transport's codecs and arithmetic for the key
//! exchange methods, ciphers and MACs added for parity with OpenSSH.
//! Compiled only under `cargo kani`, as a child module of
//! src/stdlib/protocols/ssh/transport.rs, so they call the production
//! functions. Every input is symbolic within the bound each harness
//! names; no function is stubbed.

use super::*;

/// A group exchange request is refused, or brought within 2048..8192
/// bits with its bounds in order, for every three 32-bit values; it is
/// refused exactly when RFC 4419's order fails, the largest size is
/// under 2048, or clamping leaves the bounds out of order. A request
/// already within the limits comes back as it was.
#[kani::proof]
fn group_requests_are_clamped_within_the_limits() {
    let request = GroupRequest {
        min: kani::any(),
        preferred: kani::any(),
        max: kani::any(),
    };
    let ordered = request.min <= request.preferred && request.preferred <= request.max;
    match request.clamped() {
        Some(clamped) => {
            assert!(ordered && request.max >= MIN_GROUP_BITS);
            assert!(MIN_GROUP_BITS <= clamped.min);
            assert!(clamped.min <= clamped.preferred);
            assert!(clamped.preferred <= clamped.max);
            assert!(clamped.max <= MAX_GROUP_BITS);
            if request.min >= MIN_GROUP_BITS && request.max <= MAX_GROUP_BITS {
                assert!(clamped == request);
            }
        }
        None => assert!(!ordered || request.max < MIN_GROUP_BITS || request.min > MAX_GROUP_BITS),
    }
}

/// A KEX_DH_GEX_REQUEST reads only as its number and three bounds,
/// whatever its length up to one byte too many, and reads back what was
/// written.
#[kani::proof]
#[kani::unwind(16)]
fn group_requests_read_exactly_three_bounds() {
    let len: usize = kani::any();
    kani::assume(len <= 14);
    let bytes: [u8; 14] = kani::any();
    let payload = &bytes[..len];
    match group_request(payload) {
        Ok(request) => {
            assert!(len == 13);
            let read = |at: usize| u32::from_be_bytes(payload[at..at + 4].try_into().unwrap());
            assert!(request.min == read(1));
            assert!(request.preferred == read(5));
            assert!(request.max == read(9));
        }
        Err(_) => assert!(len != 13),
    }
}

/// An unsigned magnitude written as an mpint reads back as itself
/// without its leading zeros, for every magnitude of up to four bytes;
/// the length stated is the bytes written.
#[kani::proof]
#[kani::unwind(10)]
fn magnitudes_round_trip_as_mpints() {
    let len: usize = kani::any();
    kani::assume(len <= 4);
    let bytes: [u8; 4] = kani::any();
    let magnitude = &bytes[..len];
    let mut out = Vec::with_capacity(9);
    put_mpint(&mut out, magnitude);
    let body_len = u32::from_be_bytes(out[..4].try_into().unwrap()) as usize;
    assert!(body_len == out.len() - 4);
    assert!(body_len == mpint_len(magnitude));
    let start = magnitude.iter().position(|&b| b != 0).unwrap_or(len);
    let read = positive_mpint(&out[4..]).unwrap();
    assert!(read == &magnitude[start..]);
}

/// The padding of any payload up to the largest compressed one, under
/// any of the transport's block sizes with the length field kept apart
/// or not, is four bytes or more, fits its byte, and makes whole blocks;
/// so a packet written is one the reader takes.
#[kani::proof]
fn packets_pad_to_whole_blocks() {
    let len: usize = kani::any();
    kani::assume(len >= 1 && len <= MAX_PAYLOAD + zlib::MAX_GROWTH);
    let apart: bool = kani::any();
    let block: usize = if kani::any() { 8 } else { 16 };
    let padding = packet::padding(apart, len, block);
    assert!(padding >= 4 && padding < 4 + block && padding <= 255);
    let covered = 1 + len + padding + if apart { 0 } else { 4 };
    assert!(covered % block == 0);
}

/// Control: a writer that pads as if the length field were kept apart
/// when it is not, or the other way round, as confusing encrypt-then-MAC
/// with MAC-then-encrypt would, leaves some packet short of whole blocks;
/// the property above must fail for it, and does.
#[kani::proof]
#[kani::should_panic]
fn control_padding_with_the_wrong_length_rule_is_caught() {
    let len: usize = kani::any();
    kani::assume(len >= 1 && len <= MAX_PAYLOAD + zlib::MAX_GROWTH);
    let apart: bool = kani::any();
    let block: usize = if kani::any() { 8 } else { 16 };
    let padding = packet::padding(!apart, len, block);
    let covered = 1 + len + padding + if apart { 0 } else { 4 };
    assert!(covered % block == 0);
}

/// A version line is read into parts that give back its text exactly,
/// as the exchange hash needs, for every text of up to three bytes after
/// `SSH-`: the text the reader keeps is the line, and its parts put back
/// together with the minus sign and the space between them are the line
/// too, so the split loses, adds or moves no byte. Lines it takes, with
/// and without comments, are reached.
#[kani::proof]
#[kani::unwind(9)]
fn version_lines_read_back_as_their_text() {
    let len: usize = kani::any();
    kani::assume(len <= 3);
    let mut line: [u8; 7] = kani::any();
    line[..4].copy_from_slice(b"SSH-");
    let line = &line[..4 + len];
    if let Ok(version) = Identification::parse_text(line) {
        kani::cover!(version.comments().is_some());
        assert!(version.text() == line);
        let mut text = b"SSH-"
            .iter()
            .chain(version.proto())
            .chain(b"-")
            .chain(version.software())
            .chain(version.comments().map_or(&b""[..], |_| b" "))
            .chain(version.comments().unwrap_or_default());
        for &byte in line {
            assert!(text.next() == Some(&byte));
        }
        assert!(text.next().is_none());
    }
}

/// Control: text put back together without the space before the
/// comments must fail the property above, and does.
#[kani::proof]
#[kani::unwind(9)]
#[kani::should_panic]
fn control_text_without_the_space_is_caught() {
    let len: usize = kani::any();
    kani::assume(len <= 3);
    let mut line: [u8; 7] = kani::any();
    line[..4].copy_from_slice(b"SSH-");
    let line = &line[..4 + len];
    if let Ok(version) = Identification::parse_text(line) {
        let mut text = b"SSH-"
            .iter()
            .chain(version.proto())
            .chain(b"-")
            .chain(version.software())
            .chain(version.comments().unwrap_or_default());
        for &byte in line {
            assert!(text.next() == Some(&byte));
        }
    }
}

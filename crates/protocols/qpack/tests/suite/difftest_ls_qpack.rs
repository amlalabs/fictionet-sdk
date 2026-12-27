//! Differential test: ls-qpack's encoder stream tests
//! (test/test_read_enc_stream.c at 1aeb4f2c, its 13 cases in order), on our decoder. Each input is
//! fed in chunks of every size from one octet to the whole; the dynamic
//! table after it must hold the entries ls-qpack expects (RFC 9204 sections
//! 3.2 and 4.3).
//!
//! ls-qpack's decoder starts its table at the maximum capacity, as drafts
//! did. RFC 9204 section 3.2.3 starts it at zero, so each input here
//! follows a Set Dynamic Table Capacity of 4096, ls-qpack's maximum.

use crate::memory;

use fictionet_proto_qpack::decoder::{Excess, Limits};

const LIMITS: Limits = Limits {
    octets_max: 9,
    string_max: 4096,
};

/// Set Dynamic Table Capacity 4096 (section 4.3.1).
const SET_4096: [u8; 3] = [0x3f, 0xe1, 0x1f];

/// The table, oldest entry first.
fn table(decoder: &memory::VecDecoder) -> Vec<(String, String)> {
    let table = decoder.table();
    let mut entries: Vec<_> = (0..table.len())
        .map(|index| {
            let row = table.row(index).expect("entry");
            let mut name = vec![0; row.name];
            table.read(row.start, &mut name);
            let mut value = vec![0; row.value];
            table.read(table.value_start(row), &mut value);
            (
                String::from_utf8(name).expect("name"),
                String::from_utf8(value).expect("value"),
            )
        })
        .collect();
    entries.reverse();
    entries
}

/// Feeds `input` in chunks of `chunk` octets, keeping what an instruction
/// was cut inside; gives the octets left over.
fn feed(decoder: &mut memory::VecDecoder, input: &[u8], chunk: usize) -> usize {
    let mut pending = Vec::new();
    for part in input.chunks(chunk) {
        pending.extend_from_slice(part);
        let used = decoder.encoder_stream(&pending).expect("encoder stream");
        pending.drain(..used);
    }
    pending.len()
}

fn check(case: u32, input: &[u8], want: &[(&str, &str)]) {
    let want: Vec<(String, String)> = want
        .iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
        .collect();
    for chunk in 1..=input.len() {
        let mut decoder = memory::decoder(4096, 100, 8, LIMITS, Excess::Reject).expect("decoder");
        assert_eq!(decoder.encoder_stream(&SET_4096), Ok(3));
        assert_eq!(
            feed(&mut decoder, input, chunk),
            0,
            "case {case}, chunk {chunk}"
        );
        assert_eq!(table(&decoder), want, "case {case}, chunk {chunk}");
    }
}

#[test]
fn ls_qpack_read_encoder_stream() {
    let netbsd = b"\xc0\x8b\xf1\xe3\xc2\xf5\x15\x31\xa2\x45\xcf\x64\xdf";
    // Insert with static name ref :authority, Huffman value.
    check(1, netbsd, &[(":authority", "www.netbsd.org")]);
    check(2, b"\xc0\x00", &[(":authority", "")]);
    // Then Duplicate 0.
    let mut duplicated = netbsd.to_vec();
    duplicated.push(0x00);
    check(
        3,
        &duplicated,
        &[
            (":authority", "www.netbsd.org"),
            (":authority", "www.netbsd.org"),
        ],
    );
    // Then Set Dynamic Table Capacity 0, which evicts both (section 3.2.2).
    let mut cleared = duplicated.clone();
    cleared.push(0x20);
    check(4, &cleared, &[]);
    check(
        5,
        b"\xc0\x15Respect my authorata!",
        &[(":authority", "Respect my authorata!")],
    );
    // Insert with Literal Name, Huffman name and value.
    check(
        6,
        b"\x63\x92\xd9\x0b\x8c\xe5\x39\x6c\x2a\x86\x42\x94\xfa\x50\x83\xb3\xfc",
        &[("dude", "Where is my car?")],
    );
    check(7, b"\x63\x92\xd9\x0b\x03\x61\x61\x7a", &[("dude", "aaz")]);
    check(
        8,
        b"\x43\x7a\x7a\x7a\x88\xcc\x6a\x0d\x48\xea\xe8\x3b\x0f",
        &[("zzz", "Kilimanjaro")],
    );
    check(9, b"\x43\x7a\x7a\x7a\x03\x61\x61\x7a", &[("zzz", "aaz")]);
    // Then Insert with dynamic Name Reference 0 (the newest entry).
    check(
        10,
        b"\x43\x7a\x7a\x7a\x03\x61\x61\x61\x80\x03\x61\x61\x7a",
        &[("zzz", "aaa"), ("zzz", "aaz")],
    );
    // Empty names (section 4.1.2 allows a zero-length string).
    check(
        11,
        b"\x40\x88\xcc\x6a\x0d\x48\xea\xe8\x3b\x0f",
        &[("", "Kilimanjaro")],
    );
    check(12, b"\x43\x7a\x7a\x7a\x00", &[("zzz", "")]);
    check(13, b"\x40\x00", &[("", "")]);
}

// test_winr_dynamic_ref_cleanup: after an insert, Insert with dynamic Name
// Reference 0 whose value length is 4095, with no value octets. The entry
// would be 2 + 4095 + 32 octets, past the capacity of 4096 (section 3.2.2:
// QPACK_ENCODER_STREAM_ERROR). ls-qpack refuses it at the length; a decoder
// may also wait for the value, which never comes, and then the encoder
// stream ends inside an instruction (section 4.2: H3_CLOSED_CRITICAL_STREAM).
// Either way the instruction is never applied.
#[test]
fn ls_qpack_oversized_insert_is_never_applied() {
    let mut decoder = memory::decoder(4096, 100, 8, LIMITS, Excess::Reject).expect("decoder");
    assert_eq!(decoder.encoder_stream(&SET_4096), Ok(3));
    let insert = b"\x42OK\x01a";
    assert_eq!(decoder.encoder_stream(insert), Ok(insert.len()));
    let bad = b"\x80\x7f\x80\x1f";
    match decoder.encoder_stream(bad) {
        Err(_) => {}
        Ok(used) => assert_eq!(used, 0, "part of the instruction was applied"),
    }
    assert_eq!(decoder.insert_count(), 1);
    assert_eq!(table(&decoder), [("OK".to_owned(), "a".to_owned())]);
}

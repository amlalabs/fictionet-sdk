//! The decoder against RFC 9204 Appendix B, and inputs it must reject.

use crate::memory;

use fictionet_proto_qpack::decoder::{
    EncoderStreamError, Excess, Fail, Feedback, Held, Instruction, Limits, Outcome, Scope,
    read_feedback,
};

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(u8::is_ascii_hexdigit)
        .map(|digit| match digit {
            b'0'..=b'9' => digit - b'0',
            b'a'..=b'f' => digit - b'a' + 10,
            _ => digit - b'A' + 10,
        })
        .collect();
    digits
        .chunks(2)
        .map(|pair| pair[0] * 16 + pair[1])
        .collect()
}

const LIMITS: Limits = Limits {
    octets_max: 9,
    string_max: 4096,
};

fn decoder(max_capacity: usize, blocked_streams: usize) -> memory::VecDecoder {
    memory::decoder(max_capacity, blocked_streams, 8, LIMITS, Excess::Reject).expect("decoder")
}

fn lines(out: &memory::VecLines) -> Vec<(String, String, bool)> {
    (0..out.len())
        .map(|index| {
            let row = out.row(index).expect("row");
            let octets = out.octets(index);
            (
                String::from_utf8(octets[..row.name].to_vec()).expect("name"),
                String::from_utf8(octets[row.name..].to_vec()).expect("value"),
                row.never,
            )
        })
        .collect()
}

/// The dynamic table, newest entry first.
fn table(decoder: &memory::VecDecoder) -> Vec<(String, String)> {
    let table = decoder.table();
    (0..table.len())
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
        .collect()
}

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
        .collect()
}

fn plain(list: &[(&str, &str)]) -> Vec<(String, String, bool)> {
    list.iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).to_owned(), false))
        .collect()
}

/// Applies a whole encoder stream chunk, which must end on an instruction.
fn encoder(decoder: &mut memory::VecDecoder, wire: &str) {
    let bytes = hex(wire);
    assert_eq!(decoder.encoder_stream(&bytes), Ok(bytes.len()));
}

const B2_ENCODER: &str = "3fbd01 c00f7777772e6578616d706c652e636f6d c10c2f73616d706c652f70617468";
const B3_ENCODER: &str = "4a637573746f6d2d6b65790c637573746f6d2d76616c7565";
const B4_ENCODER: &str = "02";
const B5_ENCODER: &str = "810d637573746f6d2d76616c756532";

#[test]
fn appendix_b1_literal_with_static_name() {
    let mut decoder = decoder(0, 0);
    let mut out = memory::lines(4096);
    let section = hex("0000 510b 2f69 6e64 6578 2e68 746d 6c");
    assert_eq!(
        decoder.decode_section(0, &section, &mut out),
        Outcome::Decoded { required: 0 }
    );
    assert_eq!(lines(&out), plain(&[(":path", "/index.html")]));
    assert!(table(&decoder).is_empty());
}

#[test]
fn appendix_b2_to_b5_dynamic_table() {
    let mut decoder = decoder(220, 0);
    let mut out = memory::lines(4096);

    encoder(&mut decoder, B2_ENCODER);
    assert_eq!(decoder.capacity(), 220);
    assert_eq!(decoder.insert_count(), 2);
    assert_eq!(
        table(&decoder),
        pairs(&[(":path", "/sample/path"), (":authority", "www.example.com")])
    );
    assert_eq!(decoder.table().size(), 106);
    let section = hex("0381 10 11");
    assert_eq!(
        decoder.decode_section(4, &section, &mut out),
        Outcome::Decoded { required: 2 }
    );
    assert_eq!(
        lines(&out),
        plain(&[(":authority", "www.example.com"), (":path", "/sample/path")])
    );

    encoder(&mut decoder, B3_ENCODER);
    assert_eq!(
        table(&decoder),
        pairs(&[
            ("custom-key", "custom-value"),
            (":path", "/sample/path"),
            (":authority", "www.example.com"),
        ])
    );
    assert_eq!(decoder.table().size(), 160);

    encoder(&mut decoder, B4_ENCODER);
    assert_eq!(
        table(&decoder),
        pairs(&[
            (":authority", "www.example.com"),
            ("custom-key", "custom-value"),
            (":path", "/sample/path"),
            (":authority", "www.example.com"),
        ])
    );
    assert_eq!(decoder.table().size(), 217);
    let section = hex("0500 80 c1 81");
    assert_eq!(
        decoder.decode_section(8, &section, &mut out),
        Outcome::Decoded { required: 4 }
    );
    assert_eq!(
        lines(&out),
        plain(&[
            (":authority", "www.example.com"),
            (":path", "/"),
            ("custom-key", "custom-value"),
        ])
    );

    encoder(&mut decoder, B5_ENCODER);
    assert_eq!(decoder.insert_count(), 5);
    assert_eq!(
        table(&decoder),
        pairs(&[
            ("custom-key", "custom-value2"),
            (":authority", "www.example.com"),
            ("custom-key", "custom-value"),
            (":path", "/sample/path"),
        ])
    );
    assert_eq!(decoder.table().size(), 215);
}

#[test]
fn appendix_b_decoder_instructions() {
    assert_eq!(
        read_feedback(&[0x84], 0, LIMITS),
        Ok((Feedback::SectionAck(4), 1))
    );
    assert_eq!(
        read_feedback(&[0x01], 0, LIMITS),
        Ok((Feedback::Increment(1), 1))
    );
    assert_eq!(
        read_feedback(&[0x48], 0, LIMITS),
        Ok((Feedback::StreamCancel(8), 1))
    );
}

#[test]
fn a_partial_instruction_waits() {
    let mut decoder = decoder(220, 0);
    let bytes = hex("3fbd01 c00f7777772e6578");
    assert_eq!(decoder.encoder_stream(&bytes), Ok(3));
    assert_eq!(decoder.capacity(), 220);
    assert!(table(&decoder).is_empty());
}

#[test]
fn an_integer_at_the_octet_limit_waits_and_one_past_it_fails() {
    let mut decoder = decoder(220, 0);
    // Nine continuation octets with the flag set: a tenth could still end it.
    assert_eq!(decoder.encoder_stream(&hex("3f 808080808080808080")), Ok(0));
    // A tenth continuation octet is past the limit, whatever it is.
    assert_eq!(
        decoder.encoder_stream(&hex("3f 80808080808080808000")),
        Err(EncoderStreamError)
    );
    // Nine octets ending the integer are within it.
    assert_eq!(
        decoder.encoder_stream(&hex("3f 8080808080808080 00")),
        Ok(10)
    );
}

#[test]
fn a_blocked_section_is_held_and_resumed() {
    let mut decoder = decoder(220, 1);
    let mut out = memory::lines(4096);
    let section = hex("0381 10 11");
    assert_eq!(
        decoder.decode_section(4, &section, &mut out),
        Outcome::Blocked {
            required: 2,
            base: 0,
            at: 2
        }
    );
    assert_eq!(
        decoder.held(0),
        Some(Held {
            stream: 4,
            required: 2,
            base: 0
        })
    );
    // A later section on the same stream waits behind it.
    assert_eq!(
        decoder.decode_section(4, &hex("0000 d1"), &mut out),
        Outcome::Blocked {
            required: 0,
            base: 0,
            at: 2
        }
    );
    // The same section on another stream decodes at once.
    assert_eq!(
        decoder.decode_section(8, &hex("0000 d1"), &mut out),
        Outcome::Decoded { required: 0 }
    );
    assert_eq!(lines(&out), plain(&[(":method", "GET")]));
    // A second blocked stream is one more than SETTINGS_QPACK_BLOCKED_STREAMS.
    assert_eq!(
        decoder.decode_section(12, &section, &mut out),
        Outcome::Failed(Scope::Connection)
    );
    assert_eq!(decoder.resume(4, &section[2..], &mut out), None);
    encoder(&mut decoder, B2_ENCODER);
    assert_eq!(
        decoder.resume(4, &section[2..], &mut out),
        Some(Outcome::Decoded { required: 2 })
    );
    assert_eq!(
        lines(&out),
        plain(&[(":authority", "www.example.com"), (":path", "/sample/path")])
    );
    assert_eq!(
        decoder.resume(4, &hex("d1"), &mut out),
        Some(Outcome::Decoded { required: 0 })
    );
    assert_eq!(decoder.held(0), None);
    assert_eq!(decoder.resume(4, &hex("d1"), &mut out), None);
}

#[test]
fn abandoning_a_stream_drops_its_sections() {
    let mut decoder = decoder(220, 2);
    let mut out = memory::lines(4096);
    let section = hex("0381 10 11");
    assert!(matches!(
        decoder.decode_section(4, &section, &mut out),
        Outcome::Blocked { .. }
    ));
    assert!(matches!(
        decoder.decode_section(8, &section, &mut out),
        Outcome::Blocked { .. }
    ));
    decoder.abandon(4);
    assert_eq!(decoder.held(0).map(|held| held.stream), Some(8));
    assert_eq!(decoder.held(1), None);
}

#[test]
fn rejects_an_index_past_the_table() {
    let mut decoder = decoder(220, 0);
    let mut out = memory::lines(4096);
    encoder(&mut decoder, B2_ENCODER);
    // Required Insert Count 2, Base 2, relative index 2: absolute -1.
    assert_eq!(
        decoder.decode_section(0, &hex("0300 82"), &mut out),
        Outcome::Failed(Scope::Either)
    );
    // Post-Base index 0 with Base 2: absolute 2, at the Required Insert Count.
    assert_eq!(
        decoder.decode_section(0, &hex("0300 10"), &mut out),
        Outcome::Failed(Scope::Connection)
    );
    // Static index 99 does not exist.
    assert_eq!(
        decoder.decode_section(0, &hex("0000 ff24"), &mut out),
        Outcome::Failed(Scope::Connection)
    );
    // Duplicate of the third newest entry: there are two.
    assert_eq!(decoder.encoder_stream(&hex("02")), Err(EncoderStreamError));
}

#[test]
fn one_instruction_at_a_time_matches_the_stream() {
    let mut whole = decoder(220, 0);
    encoder(&mut whole, B2_ENCODER);
    let mut single = decoder(220, 0);
    let bytes = hex(B2_ENCODER);
    let mut at = 0;
    let mut kinds = Vec::new();
    while at < bytes.len() {
        let (parsed, next) = single.read(&bytes, at).expect("instruction");
        kinds.push(matches!(parsed.instruction(), Instruction::SetCapacity(_)));
        assert_eq!(single.apply(parsed), Ok(()));
        assert!(next > at);
        at = next;
    }
    assert_eq!(kinds, [true, false, false]);
    assert_eq!(table(&single), table(&whole));
    assert_eq!(single.insert_count(), whole.insert_count());
    assert_eq!(single.capacity(), whole.capacity());
    assert!(matches!(
        single.read(&bytes, bytes.len()),
        Err(Fail::Truncated)
    ));
    assert!(matches!(single.read(&bytes[..3], 1), Err(Fail::Truncated)));
}

#[test]
fn a_refused_instruction_leaves_the_decoder() {
    let mut decoder = decoder(220, 0);
    encoder(&mut decoder, B2_ENCODER);
    let before = table(&decoder);
    // Duplicate of relative index 2: only two entries exist.
    let duplicate = hex("02");
    let (parsed, _) = decoder.read(&duplicate, 0).expect("instruction");
    assert_eq!(decoder.apply(parsed), Err(EncoderStreamError));
    // Set Dynamic Table Capacity 221, past the maximum of 220.
    let capacity = hex("3fbe01");
    let (parsed, _) = decoder.read(&capacity, 0).expect("instruction");
    assert_eq!(decoder.apply(parsed), Err(EncoderStreamError));
    assert_eq!(table(&decoder), before);
    assert_eq!(decoder.insert_count(), 2);
    assert_eq!(decoder.capacity(), 220);
}

#[test]
fn rejects_an_evicted_entry() {
    let mut decoder = decoder(220, 0);
    let mut out = memory::lines(4096);
    encoder(&mut decoder, B2_ENCODER);
    encoder(&mut decoder, B3_ENCODER);
    encoder(&mut decoder, B4_ENCODER);
    encoder(&mut decoder, B5_ENCODER);
    // Required Insert Count 5, Base 5, relative index 4: absolute 0, evicted.
    assert_eq!(
        decoder.decode_section(0, &hex("0600 84"), &mut out),
        Outcome::Failed(Scope::Connection)
    );
}

#[test]
fn rejects_a_bad_huffman_eos() {
    let mut decoder = decoder(220, 0);
    let mut out = memory::lines(4096);
    // :path with a Huffman value of four octets of ones: EOS in the data.
    assert_eq!(
        decoder.decode_section(0, &hex("0000 5184 ffffffff"), &mut out),
        Outcome::Failed(Scope::Either)
    );
    // Padding that is not all ones.
    assert_eq!(
        decoder.decode_section(0, &hex("0000 5186 a8eb10649cbe"), &mut out),
        Outcome::Failed(Scope::Either)
    );
    assert_eq!(
        decoder.encoder_stream(&hex("3fbd01 c084ffffffff")),
        Err(EncoderStreamError)
    );
}

#[test]
fn rejects_an_integer_overflow() {
    let mut decoder = decoder(220, 0);
    let mut out = memory::lines(4096);
    let section = hex("0000 ff 80808080808080808001");
    assert_eq!(
        decoder.decode_section(0, &section, &mut out),
        Outcome::Failed(Scope::Stream)
    );
    assert_eq!(
        decoder.decode_section(3, &section, &mut out),
        Outcome::Failed(Scope::Either)
    );
    // 2^62 as a capacity: past the 62-bit limit.
    assert_eq!(
        decoder.encoder_stream(&hex("3fe1ffffffffffffff3f")),
        Err(EncoderStreamError)
    );
}

#[test]
fn rejects_a_capacity_above_the_maximum() {
    let mut decoder = decoder(100, 0);
    assert_eq!(
        decoder.encoder_stream(&hex("3fbd01")),
        Err(EncoderStreamError)
    );
    // RFC 9204 section 4.3.1: under a maximum of zero, a capacity of zero
    // does not exceed it; one does.
    let mut zero = decoder_zero();
    assert_eq!(zero.encoder_stream(&hex("20")), Ok(1));
    let mut zero = decoder_zero();
    assert_eq!(zero.encoder_stream(&hex("21")), Err(EncoderStreamError));
    // Section 3.2.2: the capacity stays zero, so no entry fits.
    let mut zero = decoder_zero();
    assert_eq!(zero.encoder_stream(&hex("c000")), Err(EncoderStreamError));
}

fn decoder_zero() -> memory::VecDecoder {
    decoder(0, 0)
}

#[test]
fn rejects_an_entry_larger_than_the_capacity() {
    let mut decoder = decoder(220, 0);
    // Capacity 40, then a 9-octet value for :authority (10 octets): 51 > 40.
    assert_eq!(
        decoder.encoder_stream(&hex("3f09 c009 7777772e6578616d70")),
        Err(EncoderStreamError)
    );
}

#[test]
fn rejects_a_required_insert_count_that_is_too_high() {
    let mut out = memory::lines(4096);
    // 2 * MaxEntries is 12 for a maximum of 220; 13 is no count.
    let mut decoder = decoder(220, 0);
    assert_eq!(
        decoder.decode_section(0, &hex("0d00"), &mut out),
        Outcome::Failed(Scope::Connection)
    );
    // Any non-zero count with a maximum of 0.
    let mut zero = decoder_zero();
    assert_eq!(
        zero.decode_section(0, &hex("0100"), &mut out),
        Outcome::Failed(Scope::Connection)
    );
    // A count above what the section needs, under the strict policy.
    encoder(&mut decoder, B2_ENCODER);
    assert_eq!(
        decoder.decode_section(0, &hex("0300 d1"), &mut out),
        Outcome::Failed(Scope::Connection)
    );
    let mut lenient = memory::decoder(220, 0, 8, LIMITS, Excess::Accept).expect("decoder");
    encoder(&mut lenient, B2_ENCODER);
    assert_eq!(
        lenient.decode_section(0, &hex("0300 d1"), &mut out),
        Outcome::Decoded { required: 2 }
    );
}

#[test]
fn truncated_sections_fail() {
    let mut decoder = decoder(220, 0);
    let mut out = memory::lines(4096);
    assert_eq!(
        decoder.decode_section(0, &[], &mut out),
        Outcome::Failed(Scope::Either)
    );
    assert_eq!(
        decoder.decode_section(0, &hex("00"), &mut out),
        Outcome::Failed(Scope::Either)
    );
    assert_eq!(
        decoder.decode_section(0, &hex("0000 510b 2f69"), &mut out),
        Outcome::Failed(Scope::Either)
    );
}

#[test]
fn the_budget_bounds_the_decoded_size() {
    let mut decoder = decoder(0, 0);
    let section = hex("0000 510b 2f69 6e64 6578 2e68 746d 6c");
    // :path=/index.html is 5 + 11 + 32 = 48.
    let mut small = memory::lines(47);
    assert_eq!(
        decoder.decode_section(0, &section, &mut small),
        Outcome::TooLarge
    );
    let mut exact = memory::lines(48);
    assert_eq!(
        decoder.decode_section(0, &section, &mut exact),
        Outcome::Decoded { required: 0 }
    );
    assert_eq!(exact.charged(), 48);
}

#![allow(
    clippy::cast_possible_truncation,
    reason = "the wire built here is small: lengths, offsets and counts fit their fields"
)]
//! Differential tests of the DNS wire codec against hickory-proto 0.26.3.
//!
//! The scenarios are ported from hickory-proto's own tests (named at each
//! test) and from RFC 1035, RFC 2181, RFC 3596, RFC 3597 and RFC 6891. Each
//! test checks what the RFC fixes: whether a message is accepted, and what
//! it means (the labels of every name after decompression, the fixed
//! fields, and RDATA with its names expanded). Where the RFC lets a writer
//! choose, as with name compression, only the meaning is compared, never
//! the bytes.

#[path = "../../../base/codec/tests/drive/mod.rs"]
mod drive;

use std::net::{Ipv4Addr, Ipv6Addr};
use std::vec::Vec;

use drive::{emit_in, same_however_cut};
use fictionet_codec::parse::Span;
use fictionet_codec::{Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_dns::dns_framing::StreamMessage;
use fictionet_proto_dns::dns_message::{
    Error, Event, Message, Name, Question, Record, Scratch, Section, SenderFault,
};
use fictionet_proto_dns::dns_options::{EdnsOption, options};
use hickory_proto::op::{Header as OtherHeader, Message as OtherMessage, Query};
use hickory_proto::rr::rdata::opt::EdnsOption as OtherOption;
use hickory_proto::rr::rdata::{A, AAAA, CNAME, HINFO, MX, NS, NULL, PTR, SOA, SRV, TXT};
use hickory_proto::rr::{Name as OtherName, RData, Record as OtherRecord, RecordType};
use hickory_proto::serialize::binary::{
    BinDecodable, BinDecoder, BinEncodable, BinEncoder, NameEncoding,
};

type Labels = Vec<Vec<u8>>;

/// A resource record by what it means: its section (0 answer, 1 authority,
/// 2 additional), owner labels, TYPE, CLASS, TTL, and RDATA with every
/// embedded name written out in full.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rr {
    section: u8,
    name: Labels,
    kind: u16,
    class: u16,
    ttl: u32,
    data: Vec<u8>,
}

/// A message by what it means (RFC 1035 section 4.1).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Meaning {
    id: u16,
    flags: u16,
    questions: Vec<(Labels, u16, u16)>,
    records: Vec<Rr>,
}

// ---------------------------------------------------------------- ours

/// Reads one message from the start of `wire` with our reader. Gives the
/// events and how many octets the message took.
fn read_ours(wire: &[u8]) -> Result<(Vec<Event>, usize), Error> {
    let mut parser = Message::parser();
    let mut piece = Piece::new(wire);
    let mut events = Vec::new();
    loop {
        let before = piece.len();
        parser.step(Time(0), &mut piece);
        match parser.next() {
            Some(out) => {
                let fed = out?;
                let last = fed.is_last();
                events.push(fed.found());
                if last {
                    return Ok((events, wire.len() - piece.len()));
                }
            }
            None if piece.is_empty() => {
                parser.end()?;
                // An empty input ends cleanly, but it holds no message.
                return Err(Error::Shape(Flaw::Cut));
            }
            None => assert!(piece.len() < before, "the reader stalled"),
        }
    }
}

fn labels_of(name: Name, bytes: &[u8]) -> Result<Labels, Error> {
    Ok(name.labels(bytes)?.map(<[u8]>::to_vec).collect())
}

/// Where the name field that starts at `at` ends: after its root label or
/// its pointer (RFC 1035 section 4.1.4).
fn field_end(bytes: &[u8], mut at: usize) -> usize {
    loop {
        let tag = bytes[at];
        if tag == 0 {
            return at + 1;
        }
        if tag & 0xc0 == 0xc0 {
            return at + 2;
        }
        at += usize::from(tag) + 1;
    }
}

/// The fixed octets before the names, the number of adjacent names, and
/// the fixed octets after them, for the types whose RDATA holds names in a
/// form every receiver knows: RFC 1035 section 3.3 (NS, MD, MF, CNAME,
/// SOA, MB, MG, MR, PTR, MINFO, MX), RFC 1183 (RP, AFSDB, RT), RFC 2163 (PX)
/// and RFC 2782 (SRV).
const fn names_in(kind: u16) -> Option<(usize, usize, usize)> {
    match kind {
        2 | 3 | 4 | 5 | 7 | 8 | 9 | 12 => Some((0, 1, 0)),
        6 => Some((0, 2, 20)),
        14 | 17 => Some((0, 2, 0)),
        15 | 18 | 21 => Some((2, 1, 0)),
        26 => Some((2, 2, 0)),
        33 => Some((6, 1, 0)),
        _ => None,
    }
}

/// RDATA with its names written out in full: what it means apart from how
/// the writer chose to compress it.
fn expanded(bytes: &[u8], record: &Record) -> Result<Vec<u8>, Error> {
    let data = record.data.of(bytes).ok_or(Flaw::Span)?;
    let Some((before, names, after)) = names_in(record.kind) else {
        return Ok(data.to_vec());
    };
    let mut out = data[..before].to_vec();
    let mut at = record.data.start + before;
    for _ in 0..names {
        let end = field_end(bytes, at);
        let name = Name {
            wire: Span { start: at, end },
        };
        for label in name.labels(bytes)? {
            out.push(label.len() as u8);
            out.extend_from_slice(label);
        }
        out.push(0);
        at = end;
    }
    out.extend_from_slice(&bytes[at..at + after]);
    assert_eq!(at + after, record.data.end, "the reader checked RDLENGTH");
    Ok(out)
}

const fn section_number(section: Section) -> u8 {
    match section {
        Section::Answer => 0,
        Section::Authority => 1,
        Section::Additional => 2,
    }
}

fn meaning_of(events: &[Event], bytes: &[u8]) -> Result<Meaning, Error> {
    let mut meaning = Meaning {
        id: 0,
        flags: 0,
        questions: Vec::new(),
        records: Vec::new(),
    };
    for event in events {
        match *event {
            Event::Header(header) => {
                meaning.id = header.id.get();
                meaning.flags = header.flags.get();
            }
            Event::Question(question) => meaning.questions.push((
                labels_of(question.name, bytes)?,
                question.kind,
                question.class,
            )),
            Event::Record(section, record) => meaning.records.push(Rr {
                section: section_number(section),
                name: labels_of(record.name, bytes)?,
                kind: record.kind,
                class: record.class,
                ttl: record.ttl,
                data: expanded(bytes, &record)?,
            }),
        }
    }
    Ok(meaning)
}

/// Our reading of a whole datagram.
fn ours(wire: &[u8]) -> Result<Meaning, Error> {
    let (events, used) = read_ours(wire)?;
    assert_eq!(used, wire.len(), "the datagram holds one message");
    meaning_of(&events, wire)
}

/// What our writer makes of a message our reader took from `wire`.
fn rewrite(wire: &[u8]) -> Result<Vec<u8>, Error> {
    rewrite_in(wire, 4096)
}

/// The same, written into output pieces of `room` octets.
fn rewrite_in(wire: &[u8], room: usize) -> Result<Vec<u8>, Error> {
    let (events, _) = read_ours(wire)?;
    let mut id = 0;
    let mut flags = 0;
    let mut questions: Vec<Question> = Vec::new();
    let mut sections: [Vec<Record>; 3] = Default::default();
    for event in events {
        match event {
            Event::Header(header) => {
                id = header.id.get();
                flags = header.flags.get();
            }
            Event::Question(question) => questions.push(question),
            Event::Record(section, record) => {
                sections[usize::from(section_number(section))].push(record);
            }
        }
    }
    let [answers, authorities, additionals] = &sections;
    let message = Message {
        id,
        flags,
        questions: &questions,
        answers,
        authorities,
        additionals,
    };
    let mut scratch = Scratch::new();
    Ok(emit_in(message.emitter(wire, &mut scratch)?, room))
}

/// Reads the name at `at` in `buf` with our name reader, the octets before
/// it as its prefix. Gives the labels and where the name field ends.
fn our_name(buf: &[u8], at: usize) -> Result<(Labels, usize), Error> {
    let mut parser = Name::parser(&buf[..at]);
    let mut piece = Piece::new(&buf[at..]);
    loop {
        let before = piece.len();
        parser.step(Time(0), &mut piece);
        match parser.next() {
            Some(out) => {
                let name = out?.found();
                return Ok((labels_of(name, buf)?, name.wire.end));
            }
            None if piece.is_empty() => {
                parser.end()?;
                return Err(Error::Shape(Flaw::Cut));
            }
            None => assert!(piece.len() < before, "the reader stalled"),
        }
    }
}

// ------------------------------------------------------------ hickory

fn other_labels(name: &OtherName) -> Labels {
    name.iter().map(<[u8]>::to_vec).collect()
}

fn other_flags(header: &OtherHeader) -> u16 {
    let mut bytes = Vec::new();
    header
        .emit(&mut BinEncoder::new(&mut bytes))
        .expect("a header hickory read writes back");
    u16::from_be_bytes([bytes[2], bytes[3]])
}

fn other_rdata(data: &RData) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut encoder = BinEncoder::new(&mut bytes);
    encoder.set_name_encoding(NameEncoding::Uncompressed);
    data.emit(&mut encoder)
        .expect("RDATA hickory read writes back");
    bytes
}

/// hickory's reading of a datagram, record by record, so that OPT stays a
/// record as it is on the wire (hickory's `Message` lifts it out).
fn theirs(wire: &[u8]) -> Result<Meaning, String> {
    let mut decoder = BinDecoder::new(wire);
    let header = OtherHeader::read(&mut decoder).map_err(|e| e.to_string())?;
    let mut meaning = Meaning {
        id: header.metadata.id,
        flags: other_flags(&header),
        questions: Vec::new(),
        records: Vec::new(),
    };
    for _ in 0..header.counts.queries {
        let query = Query::read(&mut decoder).map_err(|e| e.to_string())?;
        meaning.questions.push((
            other_labels(query.name()),
            u16::from(query.query_type()),
            u16::from(query.query_class()),
        ));
    }
    let sections = [
        (0, header.counts.answers),
        (1, header.counts.authorities),
        (2, header.counts.additionals),
    ];
    for (section, count) in sections {
        for _ in 0..count {
            let record = OtherRecord::read(&mut decoder).map_err(|e| e.to_string())?;
            meaning.records.push(Rr {
                section,
                name: other_labels(&record.name),
                kind: u16::from(record.record_type()),
                class: u16::from(record.dns_class),
                ttl: record.ttl,
                data: other_rdata(&record.data),
            });
        }
    }
    if decoder.index() != wire.len() {
        return Err(format!(
            "{} octets after the message",
            wire.len() - decoder.index()
        ));
    }
    Ok(meaning)
}

/// Both readers take `wire` and agree on what it means; our writer's
/// rewrite of it means the same to both, and its length can be framed.
fn agree(wire: &[u8]) -> Meaning {
    let mine = ours(wire).expect("our reader takes it");
    let other = theirs(wire).expect("hickory takes it");
    assert_eq!(mine, other, "the readers disagree");
    let rewritten = rewrite(wire).expect("our writer takes what our reader took");
    assert_eq!(ours(&rewritten).expect("we read our own message"), mine);
    assert_eq!(
        theirs(&rewritten).expect("hickory reads our message"),
        mine,
        "our message means something else to hickory"
    );
    mine
}

/// Both readers take `wire` and agree on what it means, and our writer
/// refuses to send it again: it breaks `fault`, a rule that binds senders
/// only (the spec's `SenderRules`).
fn agree_unsendable(wire: &[u8], fault: SenderFault) -> Meaning {
    let mine = ours(wire).expect("our reader takes it");
    let other = theirs(wire).expect("hickory takes it");
    assert_eq!(mine, other, "the readers disagree");
    assert_eq!(rewrite(wire), Err(Error::Sender(fault)));
    mine
}

/// Both readers refuse `wire`.
fn both_refuse(wire: &[u8]) {
    assert!(ours(wire).is_err(), "our reader took {wire:02x?}");
    assert!(theirs(wire).is_err(), "hickory took {wire:02x?}");
}

fn name(text: &str) -> OtherName {
    OtherName::from_ascii(text).expect("a valid name")
}

fn response(id: u16) -> OtherMessage {
    let mut message = OtherMessage::new(
        id,
        hickory_proto::op::MessageType::Response,
        hickory_proto::op::OpCode::Query,
    );
    message.metadata.recursion_desired = true;
    message.metadata.recursion_available = true;
    message
}

fn header(id: u16, flags: u16, counts: [u16; 4]) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend(id.to_be_bytes());
    bytes.extend(flags.to_be_bytes());
    for count in counts {
        bytes.extend(count.to_be_bytes());
    }
    bytes
}

/// A response with one question for `www.example.com A IN`, then `rest`
/// as its answer records, counted in ANCOUNT.
fn with_answers(count: u16, rest: &[u8]) -> Vec<u8> {
    let mut bytes = header(0x1234, 0x8180, [1, count, 0, 0]);
    bytes.extend(b"\x03www\x07example\x03com\x00\x00\x01\x00\x01");
    bytes.extend(rest);
    bytes
}

/// One record owned by the question name (a pointer to offset 12), with
/// `kind`, `class` and `data` under an RDLENGTH of `length`.
fn record(kind: u16, class: u16, length: u16, data: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0xc0, 0x0c];
    bytes.extend(kind.to_be_bytes());
    bytes.extend(class.to_be_bytes());
    bytes.extend(300u32.to_be_bytes());
    bytes.extend(length.to_be_bytes());
    bytes.extend(data);
    bytes
}

fn exact(kind: u16, class: u16, data: &[u8]) -> Vec<u8> {
    record(kind, class, data.len() as u16, data)
}

// ------------------------------------------------------------- names

/// Names after a twelve-octet header, so that every name sits where a
/// message would have it (RFC 1035 section 4.1.4: offsets count from the
/// start of the message).
fn after_header(names: &[OtherName]) -> (Vec<u8>, Vec<usize>) {
    let mut bytes = Vec::new();
    let mut starts = Vec::new();
    {
        let mut encoder = BinEncoder::new(&mut bytes);
        encoder.emit_vec(&[0; 12]).unwrap();
        for name in names {
            starts.push(encoder.offset());
            name.emit(&mut encoder).unwrap();
        }
    }
    (bytes, starts)
}

fn their_name(buf: &[u8], at: usize) -> Result<(Labels, usize), String> {
    let mut decoder = BinDecoder::new(buf);
    decoder.read_slice(at).map_err(|e| e.to_string())?;
    let name = OtherName::read(&mut decoder).map_err(|e| e.to_string())?;
    Ok((other_labels(&name), decoder.index()))
}

fn names_agree(buf: &[u8], starts: &[usize]) {
    for &at in starts {
        let mine = our_name(buf, at).expect("our name reader takes it");
        assert_eq!(Ok(mine), their_name(buf, at), "the name at {at}");
    }
}

fn names_refused(buf: &[u8], at: usize) {
    assert!(our_name(buf, at).is_err(), "our name reader took it");
    assert!(their_name(buf, at).is_err(), "hickory took it");
}

#[test]
fn suffix_pointers_read_as_their_names() {
    // hickory-proto name.rs test_pointer; RFC 1035 section 4.1.4.
    let names = ["ra.rb.rc.", "rb.rc.", "rc.", "z.ra.rb.rc."].map(name);
    let (bytes, starts) = after_header(&names);
    assert!(
        bytes.len() < 12 + names.iter().map(|n| n.len() + 1).sum::<usize>(),
        "hickory compressed the later names"
    );
    names_agree(&bytes, &starts);
    for (at, expected) in starts.iter().zip(&names) {
        assert_eq!(our_name(&bytes, *at).unwrap().0, other_labels(expected));
    }
}

#[test]
fn pointers_after_new_labels_read_as_their_names() {
    // hickory-proto name.rs test_pointer_with_pointer_ending_labels.
    let names = ["ra.rb.rc.", "ra.rc.", "ra.rc."].map(name);
    let (bytes, starts) = after_header(&names);
    names_agree(&bytes, &starts);
    for (at, expected) in starts.iter().zip(&names) {
        assert_eq!(our_name(&bytes, *at).unwrap().0, other_labels(expected));
    }
}

#[test]
fn pointer_loops_and_forward_pointers_are_refused() {
    // hickory-proto name.rs test_recursive_pointer, with its offsets moved
    // past a header; RFC 1035 section 4.1.4 allows pointers only to a prior
    // occurrence of a name.
    for name in [
        // To its own second octet, which starts no label.
        &[0xc0, 0x0d][..],
        // To itself.
        &[0xc0, 0x0c],
        // To the start of the name it ends.
        &[0x01, 0x41, 0xc0, 0x0c],
        // Forward, then back to the start.
        &[0xc0, 0x0e, 0xc0, 0x0c],
    ] {
        let mut bytes = vec![0; 12];
        bytes.extend(name);
        names_refused(&bytes, 12);
    }
}

#[test]
fn long_pointer_chains_read_to_their_end() {
    // hickory-proto name.rs test_long_pointer_chain_small_stack: 8000
    // pointers, each to the one before, ending at a root label.
    let mut bytes = vec![0; 12];
    bytes.push(0);
    let mut last = 12u16;
    for _ in 0..8000 {
        let at = bytes.len() as u16;
        bytes.extend((0xc000 | last).to_be_bytes());
        last = at;
    }
    let at = usize::from(last);
    let mine = our_name(&bytes, at).expect("every pointer is to a prior name");
    assert_eq!(Ok(mine.clone()), their_name(&bytes, at));
    assert!(mine.0.is_empty(), "the chain names the root");
}

#[test]
fn pointers_into_overlapping_labels_are_refused() {
    // hickory-proto name.rs test_bin_overlap_enforced, offsets moved past a
    // header: the labels found by following the pointers run past 255
    // octets (RFC 1035 sections 2.3.4 and 3.1).
    let n: u8 = 31;
    let mut bytes = vec![0; 12];
    for _ in 0..=5 {
        bytes.extend(core::iter::repeat_n(n, usize::from(n)));
    }
    bytes.push(n + 1);
    for b in 0..n {
        bytes.push(1 + n + b);
    }
    bytes.extend([1, 0]);
    for b in 0..n {
        bytes.extend([0xc0, 12 + b]);
    }
    names_refused(&bytes, 12 + usize::from(n));
}

#[test]
fn names_over_255_octets_are_refused() {
    // hickory-proto name.rs test_bin_max_octets: 256 one-octet labels.
    let mut bytes = vec![0; 12];
    for _ in 0..256 {
        bytes.extend([1, b'a']);
    }
    bytes.push(0);
    names_refused(&bytes, 12);
}

#[test]
fn the_255_octet_limit_counts_expanded_names() {
    // RFC 1035 sections 2.3.4 and 3.1: 255 octets is the limit of the
    // name, counted after its pointers are followed.
    let mut bytes = vec![0; 12];
    for length in [63u8, 63, 63, 61] {
        bytes.push(length);
        bytes.extend(core::iter::repeat_n(b'a', usize::from(length)));
    }
    bytes.push(0);
    let full = 12;
    let second = full + 64;
    assert_eq!(our_name(&bytes, full).unwrap().0.len(), 4);
    assert_eq!(
        Ok(our_name(&bytes, full).unwrap()),
        their_name(&bytes, full)
    );

    // 64 literal octets and the 191-octet suffix: exactly 255.
    let at = bytes.len();
    bytes.push(63);
    bytes.extend([b'b'; 63]);
    bytes.extend((0xc000 | second as u16).to_be_bytes());
    let mine = our_name(&bytes, at).expect("255 octets fit");
    assert_eq!(Ok(mine), their_name(&bytes, at));

    // Two literal octets and the 255-octet name: 257.
    let at = bytes.len();
    bytes.extend([1, b'c']);
    bytes.extend((0xc000 | full as u16).to_be_bytes());
    names_refused(&bytes, at);
}

#[test]
fn reserved_label_types_are_refused() {
    // RFC 1035 section 3.1 and RFC 6891 section 5: 01 and 10 in the top
    // bits are not label lengths a receiver can read.
    for tag in [0x41u8, 0x80, 0xbf] {
        let mut bytes = vec![0; 12];
        bytes.extend([tag, b'a', 0]);
        names_refused(&bytes, 12);
    }
}

#[test]
fn every_octet_is_a_label_octet() {
    // RFC 2181 section 11: any binary string is a label; hickory-proto
    // label.rs test_encoding through the raw label path.
    let mut bytes = vec![0; 12];
    let mut starts = Vec::new();
    for octet in 0..=255u8 {
        starts.push(bytes.len());
        bytes.extend([1, octet, 0]);
    }
    names_agree(&bytes, &starts);
}

#[test]
fn case_is_kept_through_pointers() {
    // RFC 1035 section 2.3.3 and RFC 4343 section 4.1: a name is read
    // with the case it was written in, including the case of the suffix a
    // pointer names.
    let names = ["ExAmPlE.CoM.", "WwW.ExAmPlE.CoM."].map(name);
    let (bytes, starts) = after_header(&names);
    names_agree(&bytes, &starts);
    assert_eq!(
        our_name(&bytes, starts[1]).unwrap().0,
        [b"WwW".to_vec(), b"ExAmPlE".to_vec(), b"CoM".to_vec()]
    );
}

// ---------------------------------------------------------- messages

#[test]
fn hickorys_legit_message_means_the_same() {
    // hickory-proto message.rs test_legit_message.
    #[rustfmt::skip]
    let wire: Vec<u8> = vec![
        0x10, 0x00, 0x81, 0x80,
        0x00, 0x01, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x00,
        0x03, b'w', b'w', b'w',
        0x07, b'e', b'x', b'a', b'm', b'p', b'l', b'e',
        0x03, b'c', b'o', b'm',
        0x00,
        0x00, 0x01, 0x00, 0x01,
        0xc0, 0x0c,
        0x00, 0x01, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x02,
        0x00, 0x04,
        0x5d, 0xb8, 0xd7, 0x0e,
    ];
    let meaning = agree(&wire);
    assert_eq!(meaning.id, 4096);
    assert_eq!(meaning.records[0].data, [0x5d, 0xb8, 0xd7, 0x0e]);
    // The same at every cut of the input.
    same_however_cut(Message::parser, &wire).unwrap();
}

#[test]
fn header_fields_mean_the_same() {
    // hickory-proto header.rs test_parse and test_write, then every flag
    // and code alone: RFC 1035 section 4.1.1, RFC 2535 section 6.1 (AD
    // and CD). Bit 6 is Z, which `z_bit_is_read` covers: hickory drops it.
    let mut flags = vec![0xaa83u16, 0x0000, 0xffbf];
    for bit in 0..16 {
        if bit != 6 {
            flags.push(1 << bit);
        }
    }
    for opcode in 0..16u16 {
        flags.push(opcode << 11);
    }
    for value in flags {
        let wire = header(0x0110, value, [0, 0, 0, 0]);
        // RCODE is 0 in a query, and 0 to 6 or 9 in a response without
        // OPT (RFC 1035 4.1.1, RFC 6672 3.2, RFC 8945 5.2).
        let rcode = value & 0xf;
        let sendable = if value & 0x8000 == 0 {
            rcode == 0
        } else {
            rcode <= 6 || rcode == 9
        };
        let meaning = if sendable {
            agree(&wire)
        } else {
            agree_unsendable(&wire, SenderFault::Rcode)
        };
        assert_eq!(meaning.flags, value);
    }
}

#[test]
fn questions_mean_the_same() {
    // hickory-proto query.rs test_read_and_emit and message.rs
    // test_emit_and_read_query; RFC 1035 section 4.1.2 and RFC 3596
    // section 2.1 (QTYPE 28).
    let mut message = OtherMessage::new(
        0xbeef,
        hickory_proto::op::MessageType::Query,
        hickory_proto::op::OpCode::Query,
    );
    for (text, kind) in [
        ("www.example.com.", RecordType::A),
        ("www.example.com.", RecordType::AAAA),
        ("example.com.", RecordType::MX),
        (".", RecordType::NS),
        ("_sip._udp.example.com.", RecordType::SRV),
    ] {
        message.add_query(Query::query(name(text), kind));
        let mut one = OtherMessage::new(
            0xbeef,
            hickory_proto::op::MessageType::Query,
            hickory_proto::op::OpCode::Query,
        );
        one.add_query(Query::query(name(text), kind));
        agree(&one.to_vec().unwrap());
    }
    // RFC 9619 section 4: with OPCODE 0, one question at most is sent.
    agree_unsendable(&message.to_vec().unwrap(), SenderFault::Questions);
}

fn records() -> Vec<OtherRecord> {
    let owner = name("www.example.com.");
    let zone = name("example.com.");
    let v6: Ipv6Addr = "2001:db8::1".parse().unwrap();
    let mut txt = vec![String::new(), "a".into(), "x".repeat(255)];
    txt.push("v=spf1 -all".into());
    vec![
        OtherRecord::from_rdata(owner.clone(), 300, RData::A(A(Ipv4Addr::new(192, 0, 2, 1)))),
        OtherRecord::from_rdata(owner.clone(), 300, RData::AAAA(AAAA(v6))),
        OtherRecord::from_rdata(
            name("alias.example.com."),
            60,
            RData::CNAME(CNAME(owner.clone())),
        ),
        OtherRecord::from_rdata(zone.clone(), 86400, RData::NS(NS(name("ns1.example.com.")))),
        OtherRecord::from_rdata(
            zone.clone(),
            3600,
            RData::MX(MX::new(10, name("mail.example.com."))),
        ),
        OtherRecord::from_rdata(
            zone.clone(),
            0,
            RData::SOA(SOA::new(
                name("ns1.example.com."),
                name("hostmaster.example.com."),
                2_026_111_901,
                7200,
                3600,
                1_209_600,
                300,
            )),
        ),
        OtherRecord::from_rdata(zone, 300, RData::TXT(TXT::new(txt))),
        OtherRecord::from_rdata(
            name("1.2.0.192.in-addr.arpa."),
            300,
            RData::PTR(PTR(owner.clone())),
        ),
        OtherRecord::from_rdata(
            name("_sip._udp.example.com."),
            300,
            RData::SRV(SRV::new(10, 60, 5060, name("sip.example.com."))),
        ),
        OtherRecord::from_rdata(
            owner.clone(),
            300,
            RData::HINFO(HINFO::new("RISC-V".into(), "Fictionet".into())),
        ),
        OtherRecord::from_rdata(
            owner.clone(),
            300,
            RData::Unknown {
                code: RecordType::Unknown(65280),
                rdata: NULL::with(vec![0xc0, 0x0c, 0x00, 0xff, 0x3f]),
            },
        ),
        OtherRecord::from_rdata(owner, 300, RData::NULL(NULL::with(vec![0xc0, 0x00, 0x01]))),
    ]
}

#[test]
fn records_of_every_common_type_mean_the_same() {
    // hickory-proto message.rs test_emit_and_read_records and
    // test_read_records_unsigned, record_data.rs test_write_to, and each
    // rdata module's test; hickory compresses every name it may (RFC 1035
    // sections 3.3, 3.4.1, 4.1.4; RFC 2782; RFC 3596 section 2.2; RFC 3597
    // section 5 for the unknown type).
    let mut message = response(0x4242);
    message.add_query(Query::query(name("www.example.com."), RecordType::A));
    let all = records();
    let (answers, rest) = all.split_at(4);
    let (authorities, additionals) = rest.split_at(4);
    message.add_answers(answers.iter().cloned());
    message.add_authorities(authorities.iter().cloned());
    message.add_additionals(additionals.iter().cloned());
    let wire = message.to_vec().unwrap();
    let meaning = agree(&wire);
    assert_eq!(meaning.records.len(), all.len());
    same_however_cut(Message::parser, &wire).unwrap();
    // The writer's output does not depend on the room it is given.
    let whole = rewrite(&wire).unwrap();
    for room in 1..=whole.len() + 1 {
        assert_eq!(rewrite_in(&wire, room).unwrap(), whole, "room {room}");
    }
}

#[test]
fn many_compressed_records_mean_the_same() {
    // hickory-proto encoder.rs test_label_compression_regression and
    // test_target_compression at message scale: 200 names under one zone,
    // each compressed against the ones before.
    let mut message = response(7);
    message.add_query(Query::query(name("example.com."), RecordType::NS));
    for i in 0..200u8 {
        message.add_answer(OtherRecord::from_rdata(
            name(&format!("host{i}.sub{}.example.com.", i % 7)),
            300,
            RData::CNAME(CNAME(name(&format!(
                "target{}.sub{}.example.com.",
                i,
                i % 5
            )))),
        ));
    }
    agree(&message.to_vec().unwrap());
}

#[test]
fn type_zero_record_is_opaque() {
    // hickory-proto message.rs rdata_zero_roundtrip: one answer of TYPE 0,
    // CLASS IN, TTL 1, and one octet of RDATA after a header with RCODE 13.
    // hickory refuses TYPE 0; RFC 6895 section 3.1 reserves it and RFC 3597
    // section 5 has a receiver keep RDATA of a type it does not know as
    // octets, so either reading is permitted (difftest RFC-choice fix 1:
    // the test checked that ours refuses).
    let wire = [
        160, 160, 0, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0,
    ];
    let meaning = ours(&wire).expect("our reader keeps TYPE 0 as octets");
    assert_eq!(meaning.records.len(), 1);
    assert_eq!(
        (meaning.records[0].kind, meaning.records[0].data.clone()),
        (0, vec![0])
    );
    // A query carries RCODE 0 (RFC 1035 4.1.1): our writer does not send
    // this one again, but sends it with RCODE 0.
    assert_eq!(rewrite(&wire), Err(Error::Sender(SenderFault::Rcode)));
    let mut query = wire;
    query[3] = 0;
    let meaning = ours(&query).unwrap();
    assert_eq!(ours(&rewrite(&query).unwrap()).unwrap(), meaning);
}

#[test]
fn every_proper_prefix_is_refused() {
    // RFC 1035 section 4.1: the header counts the entries of each
    // section, so a message cut anywhere is incomplete.
    let mut message = response(9);
    message.add_query(Query::query(name("www.example.com."), RecordType::A));
    message.add_answers(records().into_iter().take(6));
    let wire = message.to_vec().unwrap();
    for end in 0..wire.len() {
        both_refuse(&wire[..end]);
    }
}

#[test]
fn rdlength_past_the_message_is_refused() {
    // RFC 1035 section 4.1.3: RDLENGTH counts octets that follow.
    both_refuse(&with_answers(1, &record(1, 1, 4, &[192, 0, 2])));
    both_refuse(&with_answers(1, &record(65280, 1, 9, &[1, 2, 3])));
}

#[test]
fn internet_addresses_have_their_lengths() {
    // RFC 1035 section 3.4.1 (32 bits) and RFC 3596 section 2.2 (128 bits).
    for length in [3usize, 5] {
        both_refuse(&with_answers(1, &exact(1, 1, &vec![1; length])));
    }
    for length in [15usize, 17] {
        both_refuse(&with_answers(1, &exact(28, 1, &vec![1; length])));
    }
    agree(&with_answers(1, &exact(1, 1, &[192, 0, 2, 7])));
    agree(&with_answers(1, &exact(28, 1, &[0x20; 16])));
}

#[test]
fn empty_internet_address_is_refused() {
    // RFC 1035 section 3.4.1: an IN A record holds 32 bits. hickory reads
    // any RDLENGTH 0 record as an RFC 2136 prerequisite, whatever its
    // class and opcode (difftest finding 4, class d); RFC 2136 sections
    // 2.4 and 2.5 give RDLENGTH 0 only to CLASS ANY and NONE.
    assert!(ours(&with_answers(1, &exact(1, 1, &[]))).is_err());
    assert!(ours(&with_answers(1, &exact(28, 1, &[]))).is_err());
}

#[test]
fn name_rdata_fills_rdlength_exactly() {
    // RFC 1035 section 4.1.3: RDATA is RDLENGTH octets, and an NS RDATA is
    // one domain name (section 3.3.11).
    let mut data = b"\x03ns1\xc0\x10".to_vec();
    data.push(0);
    assert!(ours(&with_answers(1, &exact(2, 1, &data))).is_err());
    // The name runs past RDLENGTH into the next field.
    both_refuse(&with_answers(1, &record(2, 1, 3, b"\x03ns1\xc0\x10")));
}

#[test]
fn names_in_rdata_may_point_anywhere_before() {
    // RFC 1035 section 4.1.4: MX and SOA RDATA compress against the
    // question and against each other.
    let mut answers = exact(15, 1, b"\x00\x0a\x04mail\xc0\x10");
    // SOA: MNAME points at the MX exchange name (after the record's 12
    // octets of owner and fixed fields, and the preference), RNAME at the
    // question.
    let mx_name = with_answers(0, &[]).len() + 12 + 2;
    let mut soa = (0xc000u16 | mx_name as u16).to_be_bytes().to_vec();
    soa.extend(b"\x0ahostmaster\xc0\x0c");
    soa.extend([0; 20]);
    answers.extend(exact(6, 1, &soa));
    agree(&with_answers(2, &answers));
}

#[test]
fn character_strings_are_bounded_by_rdlength() {
    // RFC 1035 sections 3.3 and 3.3.14: a character-string is a length
    // octet and that many octets, inside RDATA.
    agree(&with_answers(1, &exact(16, 1, b"\x00")));
    agree(&with_answers(1, &exact(16, 1, b"\x03abc\x00\x01z")));
    both_refuse(&with_answers(1, &exact(16, 1, b"\x04abc")));
    agree(&with_answers(1, &exact(13, 1, b"\x03cpu\x02os")));
    both_refuse(&with_answers(1, &exact(13, 1, b"\x03cpu\x05os")));
}

#[test]
fn hinfo_holds_two_strings() {
    // RFC 1035 section 3.3.2: CPU and OS. hickory-proto hinfo.rs
    // test_parsing_fails reads text; here the wire.
    assert!(ours(&with_answers(1, &exact(13, 1, b"\x03cpu"))).is_err());
    assert!(ours(&with_answers(1, &exact(13, 1, b"\x01a\x01b\x01c"))).is_err());
}

#[test]
fn soa_has_its_twenty_fixed_octets() {
    // RFC 1035 section 3.3.13: two names and five 32-bit fields.
    let mut soa = b"\xc0\x0c\xc0\x0c".to_vec();
    soa.extend([0; 19]);
    both_refuse(&with_answers(1, &exact(6, 1, &soa)));
}

#[test]
fn unknown_types_are_opaque() {
    // RFC 3597 sections 4 and 5: RDATA of an unknown type is octets, even
    // where they look like a pointer or a label.
    for kind in [65280u16, 65535, 99] {
        agree(&with_answers(1, &exact(kind, 1, &[0xc0, 0x0c, 0x3f, 0x00])));
        // CLASS ANY in an answer is read, but not sent (RFC 1035 3.2.5).
        agree_unsendable(
            &with_answers(1, &exact(kind, 255, &[])),
            SenderFault::AnyClass,
        );
    }
}

#[test]
fn class_specific_types_in_other_classes_are_opaque() {
    // RFC 3597 section 3 and RFC 1035 section 3.4: A, WKS and AAAA have
    // their layouts in class IN only.
    for (kind, data) in [(1u16, &[1u8, 2][..]), (28, &[1; 4]), (11, &[1])] {
        assert!(
            ours(&with_answers(1, &exact(kind, 3, data))).is_ok(),
            "TYPE {kind} in CLASS CH"
        );
    }
}

#[test]
fn pointers_to_names_in_dname_rdata_are_followed() {
    // RFC 1035 section 4.1.4: a pointer names a prior occurrence of a
    // name, and the DNAME target is one (RFC 6672 section 2.1). The SDK's
    // protocol spec reads DNAME RDATA as a name field (`rdataFormat` 39 is
    // `.dname`) and takes pointers to it (`decode`). A CNAME owner points
    // at the DNAME target here (difftest finding 1).
    let dname = exact(39, 1, b"\x07example\x03net\x00");
    let target = with_answers(0, &[]).len() + 12;
    let mut cname = (0xc000u16 | target as u16).to_be_bytes().to_vec();
    cname.extend(5u16.to_be_bytes());
    cname.extend(1u16.to_be_bytes());
    cname.extend(300u32.to_be_bytes());
    cname.extend(2u16.to_be_bytes());
    cname.extend([0xc0, 0x0c]);
    let mut both = dname;
    both.extend(cname);
    let wire = with_answers(2, &both);
    let other = theirs(&wire).expect("hickory takes it");
    assert_eq!(
        other.records[1].name,
        [b"example".to_vec(), b"net".to_vec()]
    );
    assert_eq!(ours(&wire), Ok(other));
}

#[test]
fn pointers_to_names_in_rrsig_nsec_and_kx_rdata_are_followed() {
    // The same rule for the RRSIG signer (RFC 4034 section 3.1.7), the
    // NSEC next name (4.1.1) and the KX exchanger (RFC 2230 section 3.1),
    // which the protocol spec's `rdataFormat` reads as names.
    let mut rrsig = vec![0, 1, 8, 2, 0, 0, 1, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    rrsig.extend(b"\x05zone1\x00");
    rrsig.extend([0xaa; 8]);
    let mut nsec = b"\x05zone2\x00".to_vec();
    nsec.extend([0, 1, 0x40]);
    let kx = b"\x00\x05\x05zone3\x00".to_vec();
    for (kind, data, name_at) in [(46u16, rrsig, 18usize), (47, nsec, 0), (36, kx, 2)] {
        let first = exact(kind, 1, &data);
        let target = with_answers(0, &[]).len() + 12 + name_at;
        let mut second = (0xc000u16 | target as u16).to_be_bytes().to_vec();
        second.extend(1u16.to_be_bytes());
        second.extend(1u16.to_be_bytes());
        second.extend(300u32.to_be_bytes());
        second.extend(4u16.to_be_bytes());
        second.extend([192, 0, 2, 1]);
        let mut both = first;
        both.extend(second);
        let wire = with_answers(2, &both);
        let mine = ours(&wire).unwrap_or_else(|e| panic!("TYPE {kind}: {e:?}"));
        assert_eq!(mine.records[1].name.len(), 1, "TYPE {kind}");
    }
}

#[test]
fn opt_is_read_as_a_record() {
    // hickory-proto message.rs test_read_records_edns and edns.rs
    // test_encode_decode; RFC 6891 section 6.1.2: root owner, CLASS is the
    // payload size, TTL holds the extended RCODE, version and flags.
    let mut message = response(5);
    message.add_query(Query::query(name("www.example.com."), RecordType::A));
    message.add_answer(records().remove(0));
    let mut edns = hickory_proto::op::Edns::new();
    edns.set_max_payload(1232);
    edns.set_dnssec_ok(true);
    edns.options_mut()
        .insert(OtherOption::Unknown(10, vec![1, 2, 3, 4, 5, 6, 7, 8]));
    message.set_edns(edns);
    let meaning = agree(&message.to_vec().unwrap());
    let opt = meaning.records.last().unwrap();
    assert_eq!((opt.section, opt.kind, opt.class), (2, 41, 1232));
    assert_eq!(opt.name, Labels::new());
    assert_eq!(opt.ttl & 0x8000, 0x8000, "DO is the top flag bit");
}

// ----------------------------------------------------------- options

fn our_options(
    rdata: &[u8],
) -> Result<Vec<(u16, Vec<u8>)>, fictionet_proto_dns::dns_options::Error> {
    let mut out = Vec::new();
    for option in options(rdata) {
        let option: EdnsOption<'_> = option?;
        out.push((option.code, option.data.to_vec()));
    }
    Ok(out)
}

fn their_options(rdata: &[u8]) -> Result<Vec<(u16, Vec<u8>)>, String> {
    let mut wire = vec![0, 0, 41, 0x04, 0xd0, 0, 0, 0, 0];
    wire.extend((rdata.len() as u16).to_be_bytes());
    wire.extend(rdata);
    let record = OtherRecord::read(&mut BinDecoder::new(&wire)).map_err(|e| e.to_string())?;
    let RData::OPT(opt) = record.data else {
        return Err("not OPT".into());
    };
    Ok(opt
        .as_ref()
        .iter()
        .map(|(code, option)| {
            let mut bytes = Vec::new();
            option.emit(&mut BinEncoder::new(&mut bytes)).unwrap();
            (u16::from(*code), bytes)
        })
        .collect())
}

#[test]
fn empty_option_at_the_end_is_read() {
    // hickory-proto opt.rs test_read_empty_option_at_end_of_opt; RFC 6891
    // section 6.1.2: OPTION-LENGTH may be zero.
    let rdata = [
        0x00, 0x0a, 0x00, 0x08, 1, 2, 3, 4, 5, 6, 7, 8, 0x00, 0x03, 0x00, 0x00,
    ];
    let mine = our_options(&rdata).unwrap();
    assert_eq!(mine, [(10, vec![1, 2, 3, 4, 5, 6, 7, 8]), (3, vec![])]);
    assert_eq!(Ok(mine), their_options(&rdata));
}

#[test]
fn repeated_option_codes_are_all_read() {
    // hickory-proto opt.rs test_multiple_options_with_same_code; RFC 6891
    // section 6.1.2 sets no limit of one per code.
    let rdata = [
        0x00, 0x03, 0x00, 0x01, 0xaa, 0x00, 0x03, 0x00, 0x02, 0xbb, 0xcc,
    ];
    let mine = our_options(&rdata).unwrap();
    assert_eq!(mine, [(3, vec![0xaa]), (3, vec![0xbb, 0xcc])]);
    assert_eq!(Ok(mine), their_options(&rdata));
}

#[test]
fn option_past_rdata_is_refused() {
    // RFC 6891 section 6.1.2: OPTION-LENGTH counts the OPTION-DATA octets.
    // hickory takes this OPT and drops every option in it (opt.rs read_data,
    // "incomplete or poorly formatted EDNS options"); RFC 6891 section 7
    // makes it a FORMERR (difftest finding 8, class d).
    let rdata = [0x00, 0x03, 0x00, 0x04, 0xaa, 0xbb];
    assert!(our_options(&rdata).is_err());
    assert!(our_options(&[0x00, 0x03, 0x00]).is_err());
}

#[test]
fn nsid_payloads_roundtrip() {
    // hickory-proto opt.rs test_nsid_payload_roundtrip; RFC 5001 section
    // 2.3: the NSID payload is opaque.
    let mut rdata = vec![0x00, 0x03];
    let payload: Vec<u8> = (0..=255).collect();
    rdata.extend((payload.len() as u16).to_be_bytes());
    rdata.extend(&payload);
    let mine = our_options(&rdata).unwrap();
    assert_eq!(mine, [(3, payload)]);
    assert_eq!(Ok(mine), their_options(&rdata));
}

// ----------------------------------------------------------- framing

#[test]
fn stream_frames_carry_whole_messages() {
    // RFC 1035 section 4.2.2 and RFC 7766 section 8: a two-octet length,
    // excluding itself, before each message; several may follow one
    // another on a connection.
    let mut first = response(1);
    first.add_query(Query::query(name("a.example."), RecordType::A));
    let mut second = response(2);
    second.add_query(Query::query(name("b.example."), RecordType::AAAA));
    second.add_answer(records().remove(1));
    let messages = [first.to_vec().unwrap(), second.to_vec().unwrap()];
    let mut stream = Vec::new();
    for message in &messages {
        stream.extend((message.len() as u16).to_be_bytes());
        stream.extend(message);
    }
    let mut rest = stream.as_slice();
    for message in &messages {
        let (frame, after) = StreamMessage::parse(rest).unwrap();
        rest = after;
        let body = frame.message;
        assert_eq!(body, message.as_slice());
        assert_eq!(ours(body).unwrap(), theirs(body).unwrap());
        let mut written = vec![0; body.len() + 2];
        frame.write_to_prefix(&mut written).unwrap();
        assert_eq!(&written[2..], message.as_slice());
        assert_eq!(
            usize::from(u16::from_be_bytes([written[0], written[1]])),
            message.len()
        );
    }
    assert_eq!(rest, &[] as &[u8]);
}

#[test]
fn frames_over_65535_octets_are_refused() {
    // RFC 1035 section 4.2.2: the length field is sixteen bits.
    let backing = vec![0; 65536];
    let mut out = vec![0; 65538];
    let message = StreamMessage { message: &backing };
    assert!(message.write_to_prefix(&mut out).is_err());
    let message = StreamMessage {
        message: &backing[1..],
    };
    assert!(message.write_to_prefix(&mut out).is_ok());
}

// ------------------------------------------------- whole-message rules

/// A whole resource record: `owner` as wire octets, then the fixed fields
/// and `data` under its own RDLENGTH.
fn full_record(owner: &[u8], kind: u16, class: u16, ttl: u32, data: &[u8]) -> Vec<u8> {
    let mut bytes = owner.to_vec();
    bytes.extend(kind.to_be_bytes());
    bytes.extend(class.to_be_bytes());
    bytes.extend(ttl.to_be_bytes());
    bytes.extend((data.len() as u16).to_be_bytes());
    bytes.extend(data);
    bytes
}

/// A response with the question `www.example.com A IN` and the given
/// records in the answer, authority and additional sections.
fn sections(answers: &[Vec<u8>], authorities: &[Vec<u8>], additionals: &[Vec<u8>]) -> Vec<u8> {
    let mut bytes = header(
        0x2468,
        0x8180,
        [
            1,
            answers.len() as u16,
            authorities.len() as u16,
            additionals.len() as u16,
        ],
    );
    bytes.extend(b"\x03www\x07example\x03com\x00\x00\x01\x00\x01");
    for record in answers.iter().chain(authorities).chain(additionals) {
        bytes.extend(record);
    }
    bytes
}

/// An OPT pseudo-RR with root owner, a 1232-octet payload and `rdata`.
fn opt(rdata: &[u8]) -> Vec<u8> {
    full_record(&[0], 41, 1232, 0, rdata)
}

fn an_a() -> Vec<u8> {
    full_record(&[0xc0, 0x0c], 1, 1, 300, &[192, 0, 2, 1])
}

/// hickory's whole-message reader, which applies its section rules.
fn their_message(wire: &[u8]) -> Result<OtherMessage, String> {
    OtherMessage::from_vec(wire).map_err(|e| e.to_string())
}

#[test]
fn one_opt_in_additional_is_read() {
    // RFC 6891 section 6.1.1: OPT belongs to the additional section, at
    // most one per message.
    let wire = sections(&[an_a()], &[], &[opt(&[0xfd, 0xe9, 0, 2, 0xab, 0xcd])]);
    agree(&wire);
    assert!(their_message(&wire).unwrap().edns.is_some());
}

#[test]
fn opt_outside_additional_is_refused() {
    // RFC 6891 section 6.1.1; hickory-proto message.rs
    // test_read_records_opt_not_additional. The spec's decodeWith refuses
    // it (plainRRs, optOutsideAdditional).
    for wire in [
        sections(&[opt(&[])], &[], &[]),
        sections(&[an_a()], &[opt(&[])], &[]),
    ] {
        assert!(their_message(&wire).is_err());
        assert!(
            ours(&wire).is_err(),
            "our reader took OPT outside additional"
        );
    }
}

#[test]
fn second_opt_is_refused() {
    // RFC 6891 section 6.1.1: "If a query message with more than one OPT RR
    // is received, a FORMERR (RCODE=1) MUST be returned"; hickory-proto
    // message.rs test_read_records_unsigned_multiple_edns. The spec's
    // decodeWith refuses it (multipleOpt).
    let wire = sections(&[], &[], &[opt(&[]), an_a(), opt(&[])]);
    assert!(their_message(&wire).is_err());
    assert!(ours(&wire).is_err(), "our reader took two OPT records");
}

#[test]
fn opt_owner_is_the_root() {
    // RFC 6891 section 6.1.2: NAME "MUST be 0 (root domain)". The spec's
    // decodeRecord refuses any other owner (optNameNotRoot).
    let wire = sections(&[], &[], &[full_record(&[0xc0, 0x0c], 41, 1232, 0, &[])]);
    assert!(ours(&wire).is_err(), "our reader took OPT owned by a name");
}

#[test]
fn opt_options_fill_rdata() {
    // RFC 6891 section 6.1.2 and section 7: OPTION-LENGTH counts the
    // option's octets inside RDATA. The spec's decodeOptions refuses an
    // option that runs past RDATA (optionPastEnd); hickory drops the options instead (finding 8).
    for rdata in [&[0, 10, 0, 4, 1, 2][..], &[0, 10, 0], &[0]] {
        let wire = sections(&[], &[], &[opt(rdata)]);
        assert!(ours(&wire).is_err(), "our reader took OPT RDATA {rdata:?}");
    }
}

#[test]
fn z_bit_is_read() {
    // RFC 1035 section 4.1.1 and RFC 6895 section 2: Z "must be zero" binds
    // senders. The spec's decodeWith reads a message with header bit 9 set
    // (Header.zBit; SenderRules is where Z = 0 is required), and so does
    // hickory.
    for flags in [0x0040u16, 0x8140, 0x8170] {
        let wire = header(0x0110, flags, [0, 0, 0, 0]);
        assert!(theirs(&wire).is_ok());
        assert!(ours(&wire).is_ok(), "our reader refused flags {flags:04x}");
    }
}

#[test]
fn z_bit_is_never_written() {
    // RFC 1035 section 4.1.1: a sender keeps Z zero.
    let message = Message {
        id: 1,
        flags: 0x0040,
        questions: &[],
        answers: &[],
        authorities: &[],
        additionals: &[],
    };
    let mut scratch = Scratch::new();
    assert!(message.emitter(&[], &mut scratch).is_err());
}

// --------------------------------------------- pointer target rules

#[test]
fn pointers_into_the_header_are_refused() {
    // RFC 1035 section 4.1.4: a pointer names a prior occurrence of a name,
    // and the twelve header octets hold none. hickory follows it to
    // whatever octets are there (difftest finding 7, class d).
    let mut wire = header(0x0000, 0x0100, [1, 0, 0, 0]);
    wire.extend([0xc0, 0x03, 0, 1, 0, 1]);
    assert!(ours(&wire).is_err());
}

#[test]
fn pointers_into_a_label_are_refused() {
    // RFC 1035 section 4.1.4: the target is the start of a name or of a
    // suffix of one, never the middle of a label. The label "\x01a\x00z"
    // holds octets that read as a name from its second octet; hickory
    // follows the pointer there (difftest finding 7, class d).
    let mut wire = header(0x0000, 0x8100, [1, 1, 0, 0]);
    wire.extend(b"\x04\x01a\x00z\x00\x00\x01\x00\x01");
    wire.extend(full_record(&[0xc0, 0x0d], 1, 1, 0, &[192, 0, 2, 1]));
    assert!(ours(&wire).is_err());
    // A pointer to the label's start is a prior occurrence.
    let at = wire.len() - 16;
    wire[at + 1] = 0x0c;
    assert!(ours(&wire).is_ok());
    agree(&wire);
}

#[test]
fn pointers_into_opaque_rdata_are_refused() {
    // RFC 3597 section 4 and RFC 1035 section 4.1.4: RDATA of an unknown
    // type is not a name, so a pointer into it names no prior occurrence
    // (the spec's Table has entries only from name fields). hickory follows
    // it (difftest finding 7, class d).
    let unknown = full_record(&[0xc0, 0x0c], 65280, 1, 0, b"\x05inner\x00");
    let target = sections(&[], &[], &[]).len() + 12;
    let pointer = [0xc0 | (target >> 8) as u8, target as u8];
    let wire = sections(
        &[unknown, full_record(&pointer, 1, 1, 0, &[192, 0, 2, 1])],
        &[],
        &[],
    );
    assert!(ours(&wire).is_err());
}

#[test]
fn the_most_labels_a_name_can_hold_are_read() {
    // RFC 1035 sections 2.3.4 and 3.1: 127 one-octet labels and the root
    // are 255 octets; one more label is 257.
    for (labels, fits) in [(127usize, true), (128, false)] {
        let mut owner = Vec::new();
        for _ in 0..labels {
            owner.extend([1, b'x']);
        }
        owner.push(0);
        let wire = sections(&[full_record(&owner, 1, 1, 0, &[192, 0, 2, 1])], &[], &[]);
        if fits {
            assert_eq!(agree(&wire).records[0].name.len(), 127);
        } else {
            both_refuse(&wire);
        }
    }
}

#[test]
fn names_past_the_pointer_window_still_point_back() {
    // RFC 1035 section 4.1.4 and RFC 7766 section 8: a message on TCP may
    // exceed 16384 octets; names there cannot be targets, but may still
    // point at earlier ones. One name straddles offset 16384 and a later
    // pointer names its first label.
    let mut records = Vec::new();
    let mut length = sections(&[], &[], &[]).len();
    while length < 16384 - 300 {
        let record = full_record(&[0xc0, 0x0c], 16, 1, 0, &[254; 255]);
        length += record.len();
        records.push(record);
    }
    // Pad so that the straddling owner starts 20 octets before 16384.
    let pad = 16384 - 20 - length - 12;
    let mut data = vec![u8::try_from(pad - 1).unwrap()];
    data.resize(pad, b'p');
    let record = full_record(&[0xc0, 0x0c], 16, 1, 0, &data);
    length += record.len();
    records.push(record);
    assert_eq!(length, 16384 - 20);
    let straddle = b"\x0fsixteen-fifteen\x0ftwenty-three-ab\x07example\x00";
    records.push(full_record(straddle, 1, 1, 0, &[192, 0, 2, 1]));
    let target: usize = 16384 - 20;
    let pointer = [0xc0 | (target >> 8) as u8, target as u8];
    records.push(full_record(&pointer, 1, 1, 0, &[192, 0, 2, 2]));
    records.push(full_record(&[0xc0, 0x0c], 1, 1, 0, &[192, 0, 2, 3]));
    let wire = sections(&records, &[], &[]);
    assert!(wire.len() > 16384);
    let meaning = agree(&wire);
    let n = meaning.records.len();
    assert_eq!(meaning.records[n - 2].name, meaning.records[n - 3].name);
}

#[test]
fn compressed_srv_and_rp_targets_mean_the_same() {
    // RFC 3597 section 4: a receiver SHOULD decompress RP, AFSDB, RT, PX and
    // SRV; hickory decompresses SRV. The spec's decodeLenient (the profile
    // the engine uses) expands them.
    let mut srv = vec![0, 10, 0, 5, 0x13, 0xc4];
    srv.extend([0xc0, 0x0c]);
    let meaning = agree(&sections(&[exact(33, 1, &srv)], &[], &[]));
    assert_eq!(
        meaning.records[0].data[6..],
        *b"\x03www\x07example\x03com\x00"
    );
    // hickory keeps RP as octets, so only our reading is checked: both
    // names written out, the mailbox `example.com.` and `www.example.com.`.
    let rp = [0xc0, 0x10, 0xc0, 0x0c];
    let wire = sections(&[exact(17, 1, &rp)], &[], &[]);
    let mine = ours(&wire).unwrap();
    assert_eq!(
        mine.records[0].data,
        b"\x07example\x03com\x00\x03www\x07example\x03com\x00"
    );
    let rewritten = rewrite(&wire).unwrap();
    assert_eq!(ours(&rewritten).unwrap().records, mine.records);
}

/// The wire with a record whose RDATA is `data` of `kind`, as the only
/// answer.
fn one_answer(kind: u16, class: u16, data: &[u8]) -> Vec<u8> {
    sections(
        &[full_record(&[0xc0, 0x0c], kind, class, 300, data)],
        &[],
        &[],
    )
}

/// A response whose second answer is owned by a pointer to octet `name_at`
/// of the first answer's RDATA, which is `data` of `kind`.
fn pointing_into(kind: u16, data: &[u8], name_at: usize) -> Vec<u8> {
    let first = full_record(&[0xc0, 0x0c], kind, 1, 300, data);
    let target = sections(&[], &[], &[]).len() + 12 + name_at;
    let pointer = [0xc0 | (target >> 8) as u8, target as u8];
    sections(
        &[first, full_record(&pointer, 1, 1, 0, &[192, 0, 2, 1])],
        &[],
        &[],
    )
}

#[test]
fn malformed_dname_is_refused() {
    // RFC 6672 section 2.1: DNAME RDATA is one domain name. The spec reads
    // it as a name field filling RDLENGTH (rdataFormat 39 = .dname,
    // extensionLayout (0, 1), expectEnd).
    for data in [&b"\x03abc"[..], b"\x03abc\x00\x01", b"", b"\x80"] {
        assert!(ours(&one_answer(39, 1, data)).is_err(), "DNAME {data:02x?}");
    }
}

#[test]
fn names_in_tsig_and_svcb_rdata_are_prior_occurrences() {
    // RFC 8945 section 4.2 (TSIG algorithm name) and RFC 9460 section 2.2
    // (SVCB target): uncompressed names the spec's extensionLayout reads
    // (TSIG (0, 1), SVCB (2, 1)), so later pointers may name them (RFC 1035
    // section 4.1.4, decodeRDataNames adds their entries).
    let mut tsig = b"\x04hmac\x00".to_vec();
    tsig.extend([0, 0, 0, 0, 0, 0, 1, 44, 0, 0, 0x12, 0x34, 0, 0, 0, 0]);
    let svcb = b"\x00\x01\x03svc\x00".to_vec();
    for (kind, data, name_at) in [(250u16, tsig, 0usize), (64, svcb, 2)] {
        let wire = pointing_into(kind, &data, name_at);
        let mine = ours(&wire).unwrap_or_else(|e| panic!("TYPE {kind}: {e:?}"));
        assert_eq!(mine.records[1].name.len(), 1, "TYPE {kind}");
    }
}

#[test]
fn legacy_compressed_names_are_expanded() {
    // RFC 3597 section 4: a receiver SHOULD decompress SIG, NXT and NAPTR
    // names, as for SRV; the spec's decodeLenient does (RDataFormat.legacy).
    // Our reader keeps their RDATA as octets, so our writer copies the
    // pointer to wherever its rewrite moves things. Each record follows a
    // CNAME whose owner is a pointer (two octets, written out as 17) and
    // points at the CNAME target, which the rewrite moves.
    let cname_target = sections(&[], &[], &[]).len() + 12;
    let p = [0xc0 | (cname_target >> 8) as u8, cname_target as u8];
    let mut sig = vec![0, 1, 8, 2, 0, 0, 1, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    sig.extend(p);
    sig.extend([0xaa; 8]);
    let mut nxt = p.to_vec();
    nxt.extend([0x40, 0, 0, 0x02]);
    let mut naptr = vec![0, 10, 0, 20, 1, b'S', 0, 0];
    naptr.extend(p);
    for (kind, data, name_at) in [(24u16, sig, 18usize), (30, nxt, 0), (35, naptr, 8)] {
        let cname = exact(5, 1, b"\x05alias\xc0\x10");
        let wire = sections(&[cname, exact(kind, 1, &data)], &[], &[]);
        let before = legacy_name(&wire, name_at);
        assert_eq!(
            before,
            [b"alias".to_vec(), b"example".to_vec(), b"com".to_vec()],
            "TYPE {kind}"
        );
        let rewritten = rewrite(&wire).unwrap_or_else(|e| panic!("TYPE {kind}: {e:?}"));
        assert_eq!(
            legacy_name(&rewritten, name_at),
            before,
            "TYPE {kind} names something else once rewritten"
        );
    }
}

/// The name `name_at` octets into the RDATA of the second answer, its
/// pointers followed.
fn legacy_name(wire: &[u8], name_at: usize) -> Labels {
    let (events, _) = read_ours(wire).expect("our reader takes it");
    let records: Vec<Record> = events
        .into_iter()
        .filter_map(|event| match event {
            Event::Record(_, record) => Some(record),
            _ => None,
        })
        .collect();
    let at = records[1].data.start + name_at;
    let name = Name {
        wire: Span {
            start: at,
            end: field_end(wire, at),
        },
    };
    labels_of(name, wire).expect("the name reads")
}

#[test]
fn malformed_extension_rdata_is_refused() {
    // The spec's extensionLayout and decodeExtension check the fixed fields
    // of the extension formats it reads: RFC 4034 section 5.1 (DS: key tag,
    // algorithm, digest type), 2.1 (DNSKEY: flags, protocol, algorithm),
    // 4.1.2 (NSEC bitmap windows of 1 to 32 octets, no trailing zero),
    // RFC 8659 section 4.1 (CAA tag of nonzero length, letters and
    // digits), RFC 2874 section 3.1.1 (A6 prefix length at most 128),
    // RFC 8945 section 4.2 (TSIG fields after the algorithm name) and
    // RFC 9460 section 2.2 (SVCB keys strictly increasing).
    let cases: [(u16, &[u8]); 9] = [
        (43, &[0, 1, 8]),
        (48, &[1, 0, 3]),
        (47, b"\x01a\x00\x00\x00"),
        (47, b"\x01a\x00\x00\x02\x40\x00"),
        (257, b"\x00\x00"),
        (257, b"\x00\x05iss-e;"),
        (38, &[129]),
        (250, b"\x04hmac\x00\x00\x00"),
        (64, b"\x00\x01\x00\x00\x03\x00\x00\x00\x01\x00\x00"),
    ];
    for (kind, data) in cases {
        assert!(
            ours(&one_answer(kind, 1, data)).is_err(),
            "TYPE {kind} {data:02x?}"
        );
    }
}

#[test]
fn well_formed_extension_rdata_is_read() {
    // The same formats, well formed: our reader and hickory agree on them
    // (hickory parses DS, NSEC, CAA and SVCB).
    let mut ds = vec![0x30, 0x39, 8, 2];
    ds.extend([0x5a; 32]);
    let nsec = b"\x01a\x07example\x00\x00\x06\x40\x01\x00\x00\x00\x03".to_vec();
    let caa = b"\x00\x05issueca.example".to_vec();
    let svcb = b"\x00\x01\x03svc\x00\x00\x03\x00\x02\x01\xbb".to_vec();
    for (kind, data) in [(43u16, ds), (47, nsec), (257, caa), (64, svcb)] {
        let wire = one_answer(kind, 1, &data);
        assert!(their_message(&wire).is_ok(), "hickory refused TYPE {kind}");
        agree(&wire);
    }
}

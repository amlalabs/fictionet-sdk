#![allow(
    clippy::cast_possible_truncation,
    reason = "the wire built here is small: lengths, offsets and counts fit their fields"
)]
//! The DNS codec against hickory-proto 0.26.3 on the same messages.
//!
//! Each workload is a pair: our codec and hickory-proto do the same useful
//! work on the same octets. Before timing, each pair is checked to agree:
//! the same header, the same records in the same sections, the same names
//! once pointers are followed. Inside the timed call each side gives back a
//! value that depends on all of its work, so that nothing is dropped.
//!
//! Build at x86-64-v3 and pin to a core:
//! `RUSTFLAGS="-C target-cpu=x86-64-v3" taskset -c 2 cargo bench -p
//! fictionet-proto-dns --bench reference`.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_dns::dns_message::{
    Event, Message as Wire, Name as WireName, Question, ReadMessage, Record, Scratch, Section,
};
use hickory_proto::op::{Edns, Message, MessageType, OpCode, Query};
use hickory_proto::rr::rdata::{A, AAAA, CNAME, MX, NS, SOA, TXT};
use hickory_proto::rr::{Name, RData, Record as OtherRecord, RecordType};
use hickory_proto::serialize::binary::{BinDecodable, BinDecoder};

fn main() {
    fictionet_bench_support::main();
}

fn name(text: &str) -> Name {
    Name::from_ascii(text).expect("a valid name")
}

/// A stub resolver's query: one question and an OPT offering 1232 octets.
fn query_message(id: u16) -> Message {
    let mut message = Message::new(id, MessageType::Query, OpCode::Query);
    message.metadata.recursion_desired = true;
    message.add_query(Query::query(name("www.example.com."), RecordType::A));
    let mut edns = Edns::new();
    edns.set_max_payload(1232);
    message.set_edns(edns);
    message
}

/// A typical answer: the question, a CNAME, two A and one AAAA records,
/// the zone's NS in authority, glue and OPT in additional.
fn reply_message() -> Message {
    let mut message = Message::new(0x4242, MessageType::Response, OpCode::Query);
    message.metadata.recursion_desired = true;
    message.metadata.recursion_available = true;
    message.add_query(Query::query(name("www.example.com."), RecordType::A));
    let edge = name("edge.cdn.example.net.");
    message.add_answer(OtherRecord::from_rdata(
        name("www.example.com."),
        300,
        RData::CNAME(CNAME(edge.clone())),
    ));
    for last in [7, 8] {
        message.add_answer(OtherRecord::from_rdata(
            edge.clone(),
            60,
            RData::A(A::new(192, 0, 2, last)),
        ));
    }
    message.add_answer(OtherRecord::from_rdata(
        edge,
        60,
        RData::AAAA(AAAA("2001:db8::7".parse().unwrap())),
    ));
    message.add_authority(OtherRecord::from_rdata(
        name("example.net."),
        86400,
        RData::NS(NS(name("ns1.example.net."))),
    ));
    message.add_additional(OtherRecord::from_rdata(
        name("ns1.example.net."),
        86400,
        RData::A(A::new(192, 0, 2, 53)),
    ));
    let mut edns = Edns::new();
    edns.set_max_payload(1232);
    message.set_edns(edns);
    message
}

/// A large TCP answer: 200 records under one zone, every name compressed
/// against the ones before (MX, SOA, TXT and CNAME).
fn large_message() -> Message {
    let mut message = Message::new(7, MessageType::Response, OpCode::Query);
    message.add_query(Query::query(name("example.com."), RecordType::ANY));
    for i in 0..200u32 {
        let owner = name(&format!("host{i}.sub{}.example.com.", i % 7));
        let data = match i % 4 {
            0 => RData::CNAME(CNAME(name(&format!("target{i}.sub{}.example.com.", i % 5)))),
            1 => RData::MX(MX::new(10, name(&format!("mx{}.example.com.", i % 3)))),
            2 => RData::TXT(TXT::new(vec![format!(
                "v=spf1 ip4:192.0.2.{} -all",
                i % 250
            )])),
            _ => RData::SOA(SOA::new(
                name("ns1.example.com."),
                name("hostmaster.example.com."),
                i,
                7200,
                3600,
                1_209_600,
                300,
            )),
        };
        message.add_answer(OtherRecord::from_rdata(owner, 300, data));
    }
    message
}

/// Our codec's reading: the kept reader, reset, over the message whole.
/// Returns a sum over everything found, so the call depends on all of it.
fn decode(parser: &mut ReadMessage, wire: &[u8], found: &mut Vec<Event>) -> u64 {
    parser.reset();
    found.clear();
    let mut piece = Piece::new(wire);
    let mut sum = 0u64;
    loop {
        parser.step(Time(0), &mut piece);
        match parser.next() {
            Some(Ok(fed)) => {
                let last = fed.is_last();
                let event = fed.found();
                sum += match event {
                    Event::Header(header) => u64::from(header.id.get()),
                    Event::Question(question) => {
                        u64::from(question.kind) + question.name.wire.end as u64
                    }
                    Event::Record(_, record) => {
                        u64::from(record.kind) + u64::from(record.ttl) + record.data.end as u64
                    }
                };
                found.push(event);
                if last {
                    return sum;
                }
            }
            Some(Err(error)) => panic!("our codec refused it: {error:?}"),
            None => assert!(!piece.is_empty(), "the message ended early"),
        }
    }
}

fn hickory_decode(wire: &[u8]) -> u64 {
    let message = Message::from_vec(wire).expect("hickory reads it");
    let mut sum = u64::from(message.metadata.id);
    for query in &message.queries {
        sum += u64::from(u16::from(query.query_type())) + u64::from(query.name().num_labels());
    }
    for record in message
        .answers
        .iter()
        .chain(&message.authorities)
        .chain(&message.additionals)
    {
        sum += u64::from(u16::from(record.record_type())) + u64::from(record.ttl);
    }
    sum + u64::from(message.edns.is_some())
}

fn labels(name: WireName, wire: &[u8]) -> Vec<Vec<u8>> {
    name.labels(wire).unwrap().map(<[u8]>::to_vec).collect()
}

/// Both readers take `wire` and agree on the header, the owner names, the
/// fixed fields and the sections.
fn check_decode(wire: &[u8]) {
    let mut parser = Wire::parser();
    let mut found = Vec::new();
    decode(&mut parser, wire, &mut found);
    let theirs = Message::from_vec(wire).unwrap();
    let mut mine = Vec::new();
    let mut opt = None;
    for event in &found {
        match *event {
            Event::Header(header) => assert_eq!(header.id.get(), theirs.metadata.id),
            Event::Question(question) => mine.push((
                3,
                labels(question.name, wire),
                question.kind,
                question.class,
                0,
            )),
            Event::Record(_, record) if record.kind == 41 => opt = Some(record.class),
            Event::Record(section, record) => mine.push((
                section as u8,
                labels(record.name, wire),
                record.kind,
                record.class,
                record.ttl,
            )),
        }
    }
    let mut other: Vec<_> = theirs
        .queries
        .iter()
        .map(|q| {
            let n: Vec<Vec<u8>> = q.name().iter().map(<[u8]>::to_vec).collect();
            (
                3,
                n,
                u16::from(q.query_type()),
                u16::from(q.query_class()),
                0,
            )
        })
        .collect();
    for (section, records) in [
        (Section::Answer as u8, &theirs.answers),
        (Section::Authority as u8, &theirs.authorities),
        (Section::Additional as u8, &theirs.additionals),
    ] {
        for r in records {
            let n: Vec<Vec<u8>> = r.name.iter().map(<[u8]>::to_vec).collect();
            other.push((
                section,
                n,
                u16::from(r.record_type()),
                u16::from(r.dns_class),
                r.ttl,
            ));
        }
    }
    assert_eq!(mine, other, "the readers disagree");
    assert_eq!(opt, theirs.edns.map(|edns| edns.max_payload()));
    // A kept reader reads the next message the same.
    let mut again = Vec::new();
    decode(&mut parser, wire, &mut again);
    assert_eq!(again, found);
}

fn decode_pair(bencher: Bencher<'_, '_>, wire: &[u8], ours: bool) {
    check_decode(wire);
    if ours {
        let mut parser = Wire::parser();
        let mut found = Vec::with_capacity(256);
        Bench::new(bencher)
            .bytes(wire.len())
            .run(|| decode(&mut parser, black_box(wire), &mut found));
    } else {
        Bench::new(bencher)
            .bytes(wire.len())
            .run(|| hickory_decode(black_box(wire)));
    }
}

#[divan::bench(args = [true, false])]
fn decode_query(bencher: Bencher<'_, '_>, ours: bool) {
    decode_pair(bencher, &query_message(42).to_vec().unwrap(), ours);
}

#[divan::bench(args = [true, false])]
fn decode_reply(bencher: Bencher<'_, '_>, ours: bool) {
    decode_pair(bencher, &reply_message().to_vec().unwrap(), ours);
}

#[divan::bench(args = [true, false])]
fn decode_large(bencher: Bencher<'_, '_>, ours: bool) {
    decode_pair(bencher, &large_message().to_vec().unwrap(), ours);
}

/// Our query: the name and the OPT owner (a root octet) in one buffer.
const QUERY_NAME: &[u8] = b"\x03www\x07example\x03com\x00\x00";

fn encode_query_ours(id: u16, out: &mut [u8], scratch: &mut Scratch) -> usize {
    let questions = [Question {
        name: WireName {
            wire: Span { start: 0, end: 17 },
        },
        kind: 1,
        class: 1,
    }];
    let opt = [Record {
        name: WireName {
            wire: Span { start: 17, end: 18 },
        },
        kind: 41,
        class: 1232,
        ttl: 0,
        data: Span::EMPTY,
    }];
    let message = Wire {
        id,
        flags: 0x0100,
        questions: &questions,
        answers: &[],
        authorities: &[],
        additionals: &opt,
    };
    let (written, done) = message
        .emitter(black_box(QUERY_NAME), scratch)
        .expect("a valid query")
        .emit(out);
    assert!(done);
    written
}

#[divan::bench(args = [true, false])]
fn encode_query(bencher: Bencher<'_, '_>, ours: bool) {
    let mut out = [0u8; 512];
    let mut scratch = Scratch::new();
    let written = encode_query_ours(42, &mut out, &mut scratch);
    assert_eq!(
        &out[..written],
        query_message(42).to_vec().unwrap().as_slice()
    );
    let mut id = 0u16;
    if ours {
        Bench::new(bencher).bytes(written).run(|| {
            id = id.wrapping_add(1);
            let n = encode_query_ours(black_box(id), &mut out, &mut scratch);
            black_box(&out);
            n
        });
    } else {
        Bench::new(bencher).bytes(written).run(|| {
            id = id.wrapping_add(1);
            query_message(black_box(id)).to_vec().unwrap().len()
        });
    }
}

/// A server's work to send a reply: from the records as it holds them to
/// octets. hickory holds owned records and compresses; we hold spans in a
/// received message and write every name in full (RFC 1035 section 4.1.4
/// lets a writer choose).
fn reencode_pair(bencher: Bencher<'_, '_>, message: &Message, ours: bool) {
    let wire = message.to_vec().unwrap();
    let mut parser = Wire::parser();
    let mut found = Vec::new();
    decode(&mut parser, &wire, &mut found);
    let mut id = 0;
    let mut flags = 0;
    let mut questions = Vec::new();
    let mut sections: [Vec<Record>; 3] = Default::default();
    for event in &found {
        match *event {
            Event::Header(header) => {
                id = header.id.get();
                flags = header.flags.get();
            }
            Event::Question(question) => questions.push(question),
            Event::Record(section, record) => sections[section as usize].push(record),
        }
    }
    let [answers, authorities, additionals] = &sections;
    let reply = Wire {
        id,
        flags,
        questions: &questions,
        answers,
        authorities,
        additionals,
    };
    let mut out = vec![0u8; 65535];
    let mut scratch = Scratch::new();
    let (written, done) = reply.emitter(&wire, &mut scratch).unwrap().emit(&mut out);
    assert!(done);
    // What we wrote means what hickory wrote.
    let mine = Message::from_vec(&out[..written]).unwrap();
    assert_eq!(mine.answers, message.answers);
    assert_eq!(mine.authorities, message.authorities);
    assert_eq!(mine.additionals, message.additionals);
    if ours {
        Bench::new(bencher).bytes(written).run(|| {
            let (n, done) = reply
                .emitter(black_box(&wire), &mut scratch)
                .unwrap()
                .emit(&mut out);
            black_box(&out);
            n + usize::from(done)
        });
    } else {
        Bench::new(bencher)
            .bytes(wire.len())
            .run(|| black_box(message).to_vec().unwrap().len());
    }
}

#[divan::bench(args = [true, false])]
fn encode_reply(bencher: Bencher<'_, '_>, ours: bool) {
    reencode_pair(bencher, &reply_message(), ours);
}

#[divan::bench(args = [true, false])]
fn encode_large(bencher: Bencher<'_, '_>, ours: bool) {
    reencode_pair(bencher, &large_message(), ours);
}

/// One compressed name after a reply's question: our name reader over the
/// prefix it may point into, against hickory's name decoder.
#[divan::bench(args = [true, false])]
fn decode_name(bencher: Bencher<'_, '_>, ours: bool) {
    let mut wire = reply_message().to_vec().unwrap();
    wire.truncate(33);
    let at = wire.len();
    wire.extend(b"\x04mail\xc0\x10");
    let read_ours = |wire: &[u8]| {
        let mut parser = WireName::parser(&wire[..at]);
        let mut piece = Piece::new(&wire[at..]);
        parser.step(Time(0), &mut piece);
        let name = parser.next().unwrap().unwrap().found();
        name.wire.end
    };
    let read_theirs = |wire: &[u8]| {
        let mut decoder = BinDecoder::new(wire);
        decoder.read_slice(at).unwrap();
        let name = Name::read(&mut decoder).unwrap();
        name.num_labels() as usize + decoder.index()
    };
    assert_eq!(read_ours(&wire), wire.len());
    assert_eq!(read_theirs(&wire), wire.len() + 3);
    if ours {
        Bench::new(bencher).run(|| read_ours(black_box(&wire)));
    } else {
        Bench::new(bencher).run(|| read_theirs(black_box(&wire)));
    }
}

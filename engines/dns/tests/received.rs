//! The engine's reading of received messages against hickory-proto 0.26.3.
//!
//! hickory-proto builds each message; the SDK's codec decodes it, and the
//! records it finds fill the engine's `message::Message`, as a driver will.
//! The checks are the RFC's: names compared without ASCII case (RFC 1035
//! section 2.3.3, RFC 4343 section 3), a referral told from a negative
//! answer by its authority section (RFC 1034 section 4.3.1, RFC 2308
//! section 2), the 12-bit RCODE (RFC 6891 section 6.1.3), and the errors a
//! server returns before it reads a zone (RFC 1035 section 4.1.1, RFC 6891
//! sections 6.1.1 and 6.1.3, RFC 9619 section 4).

use fictionet_codec::Parse;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_engine_dns::message::{Message, Octets, Record};
use fictionet_engine_dns::{Address, Config, Dns, Endpoint, Input, Name, Origin, Output, Route};
use fictionet_proto_dns::dns_message::{Error, Event, Message as Wire, OptFault};
use hickory_proto::op::{Edns, Message as OtherMessage, MessageType, OpCode, Query, ResponseCode};
use hickory_proto::rr::rdata::{A, NS, SOA};
use hickory_proto::rr::{Name as OtherName, RData, Record as OtherRecord, RecordType};

struct Received(Vec<u8>);

impl Octets for Received {
    fn octets(&self) -> &[u8] {
        &self.0
    }
}

const ROWS: usize = 64;

/// The engine's view of `wire`, filled from what our codec decoded.
fn decoded(wire: Vec<u8>) -> Message<Received, ROWS> {
    let mut message = Message {
        octets: Received(Vec::new()),
        question_at: 12,
        question_end: 12,
        records: [Record::ZERO; ROWS],
        answers: 0,
        authorities: 0,
        additionals: 0,
    };
    let mut parser = Wire::parser();
    let mut piece = Piece::new(&wire);
    let mut rows = 0;
    let mut first_question = true;
    loop {
        parser.step(Time(0), &mut piece);
        let Some(out) = parser.next() else {
            assert!(!piece.is_empty(), "the codec ended before the message");
            continue;
        };
        let fed = out.expect("the codec decodes the message");
        let last = fed.is_last();
        match fed.found() {
            Event::Header(header) => {
                message.answers = header.answers.get();
                message.authorities = header.authorities.get();
                message.additionals = header.additionals.get();
            }
            Event::Question(question) => {
                if first_question {
                    message.question_at = question.name.wire.start as u16;
                    first_question = false;
                }
                message.question_end = question.name.wire.end as u16 + 4;
            }
            Event::Record(_, record) => {
                message.records[rows] = Record {
                    name_at: record.name.wire.start as u16,
                    kind: record.kind,
                    class: record.class,
                    ttl: record.ttl,
                    data_start: record.data.start as u16,
                    data_end: record.data.end as u16,
                };
                rows += 1;
            }
        }
        if last {
            break;
        }
    }
    parser.end().expect("the message ends");
    assert!(piece.is_empty(), "one message per datagram");
    message.octets = Received(wire);
    message
}

fn other(text: &str) -> OtherName {
    OtherName::from_ascii(text).expect("a valid name")
}

fn ours(wire: &[u8]) -> Name {
    Name::from_wire(wire).expect("a name that fits")
}

fn response(query: &str, kind: RecordType) -> OtherMessage {
    let mut message = OtherMessage::new(0x3344, MessageType::Response, OpCode::Query);
    message.add_query(Query::query(other(query), kind));
    message
}

#[test]
fn questions_match_without_ascii_case() {
    // RFC 1035 section 2.3.3 and RFC 4343 section 3: A to Z match a to z,
    // and no other octets fold. hickory-proto name.rs test_cmp_ignore_case.
    let message = decoded(
        response("WwW.ExAmPlE.CoM.", RecordType::A)
            .to_vec()
            .unwrap(),
    );
    let name = ours(b"\x03www\x07example\x03com\x00");
    assert_eq!(other("WwW.ExAmPlE.CoM."), other("www.example.com."));
    assert!(message.question_is(&name, 1, 1));
    assert!(!message.question_is(&name, 28, 1), "QTYPE is exact");
    assert!(!message.question_is(&name, 1, 3), "QCLASS is exact");
    assert!(!message.question_is(&ours(b"\x03www\x07example\x03org\x00"), 1, 1));
    assert!(!message.question_is(&ours(b"\x03www\x07example\x00"), 1, 1));
    assert!(!message.question_is(&ours(b"\x07example\x03com\x00"), 1, 1));

    // '[' (0x5b) and '{' (0x7b) differ by the case bit but are not letters.
    let bracket = OtherName::from_labels([b"a[b".as_slice(), b"example"]).unwrap();
    let brace = OtherName::from_labels([b"a{b".as_slice(), b"example"]).unwrap();
    assert_ne!(bracket, brace);
    let mut query = OtherMessage::new(1, MessageType::Response, OpCode::Query);
    query.add_query(Query::query(bracket, RecordType::A));
    let message = decoded(query.to_vec().unwrap());
    assert!(message.question_is(&ours(b"\x03a[b\x07example\x00"), 1, 1));
    assert!(message.question_is(&ours(b"\x03A[B\x07EXAMPLE\x00"), 1, 1));
    assert!(!message.question_is(&ours(b"\x03a{b\x07example\x00"), 1, 1));
}

#[test]
fn compressed_owners_match_their_names() {
    // RFC 1035 section 4.1.4: an owner that is a pointer, or labels then a
    // pointer, names the name it points to.
    let mut message = response("www.example.com.", RecordType::A);
    message.add_answer(OtherRecord::from_rdata(
        other("www.example.com."),
        300,
        RData::A(A::new(192, 0, 2, 1)),
    ));
    message.add_answer(OtherRecord::from_rdata(
        other("mail.example.com."),
        300,
        RData::A(A::new(192, 0, 2, 2)),
    ));
    let wire = message.to_vec().unwrap();
    assert!(
        wire.len() < 12 + 21 + 2 * (17 + 14),
        "hickory compressed the owners"
    );
    let message = decoded(wire);
    let www = ours(b"\x03WWW\x07Example\x03com\x00");
    let mail = ours(b"\x04MAIL\x07example\x03COM\x00");
    assert!(message.name_is(message.records[0].name_at as usize, &www));
    assert!(message.name_is(message.records[1].name_at as usize, &mail));
    assert!(!message.name_is(message.records[1].name_at as usize, &www));
}

fn delegation(authoritative: bool, soa: bool) -> OtherMessage {
    let mut message = response("www.example.com.", RecordType::A);
    message.metadata.authoritative = authoritative;
    message.add_authority(OtherRecord::from_rdata(
        other("example.com."),
        86400,
        RData::NS(NS(other("ns1.example.com."))),
    ));
    if soa {
        message.add_authority(OtherRecord::from_rdata(
            other("example.com."),
            300,
            RData::SOA(SOA::new(
                other("ns1.example.com."),
                other("hostmaster.example.com."),
                1,
                7200,
                3600,
                1209600,
                300,
            )),
        ));
    }
    message.add_additional(OtherRecord::from_rdata(
        other("ns1.example.com."),
        86400,
        RData::A(A::new(192, 0, 2, 53)),
    ));
    message
}

#[test]
fn referrals_are_told_from_negative_answers() {
    // RFC 1034 section 4.3.1 and RFC 2308 section 2.2: a referral has NS in
    // the authority section, no SOA there, and AA clear; NODATA and
    // NXDOMAIN carry the SOA instead.
    assert!(decoded(delegation(false, false).to_vec().unwrap()).referral());
    assert!(!decoded(delegation(false, true).to_vec().unwrap()).referral());
    assert!(!decoded(delegation(true, false).to_vec().unwrap()).referral());
    let mut nxdomain = delegation(true, true);
    nxdomain.metadata.response_code = ResponseCode::NXDomain;
    let nxdomain = decoded(nxdomain.to_vec().unwrap());
    assert!(!nxdomain.referral());
    assert_eq!(nxdomain.full_rcode(), 3);
    // An answer with no authority section is no referral.
    let mut answer = response("www.example.com.", RecordType::A);
    answer.add_answer(OtherRecord::from_rdata(
        other("www.example.com."),
        300,
        RData::A(A::new(192, 0, 2, 1)),
    ));
    assert!(!decoded(answer.to_vec().unwrap()).referral());
}

#[test]
fn extended_rcodes_join_the_opt_octet() {
    // RFC 6891 section 6.1.3: EXTENDED-RCODE is the upper eight bits of the
    // 12-bit RCODE; hickory-proto message.rs splits it the same way.
    for code in [
        ResponseCode::NoError,
        ResponseCode::NXDomain,
        ResponseCode::BADVERS,
        ResponseCode::BADCOOKIE,
        ResponseCode::Unknown(4095),
    ] {
        let mut message = response("www.example.com.", RecordType::A);
        message.metadata.response_code = code;
        message.set_edns(Edns::new());
        let wire = message.to_vec().unwrap();
        let theirs = OtherMessage::from_vec(&wire)
            .unwrap()
            .metadata
            .response_code;
        let mine = decoded(wire);
        assert!(mine.has_opt());
        assert_eq!(mine.full_rcode(), u16::from(theirs), "{code:?}");
        assert_eq!(mine.full_rcode(), u16::from(code));
    }
}

fn query(opcode: OpCode, questions: &[(&str, RecordType)], version: Option<u8>) -> Vec<u8> {
    let mut message = OtherMessage::new(0x7777, MessageType::Query, opcode);
    for (name, kind) in questions {
        message.add_query(Query::query(other(name), *kind));
    }
    if let Some(version) = version {
        let mut edns = Edns::new();
        edns.set_version(version);
        message.set_edns(edns);
    }
    message.to_vec().unwrap()
}

#[test]
fn standard_queries_reach_the_zone() {
    // RFC 1035 section 4.1.1: a standard query with one question, with or
    // without EDNS version 0.
    for version in [None, Some(0)] {
        let wire = query(
            OpCode::Query,
            &[("www.example.com.", RecordType::A)],
            version,
        );
        assert_eq!(decoded(wire).immediate_error(), None);
    }
}

#[test]
fn several_questions_are_a_format_error() {
    // RFC 9619 section 4: a standard query with QDCOUNT above one gets
    // FORMERR.
    let wire = query(
        OpCode::Query,
        &[
            ("www.example.com.", RecordType::A),
            ("www.example.com.", RecordType::AAAA),
        ],
        None,
    );
    assert_eq!(decoded(wire).immediate_error(), Some(1));
}

#[test]
fn other_edns_versions_get_badvers() {
    // RFC 6891 section 6.1.3: a responder that does not implement the
    // VERSION requested returns BADVERS.
    for version in [1, 2, 255] {
        let wire = query(
            OpCode::Query,
            &[("www.example.com.", RecordType::A)],
            Some(version),
        );
        assert_eq!(
            decoded(wire).immediate_error(),
            Some(16),
            "version {version}"
        );
    }
}

#[test]
fn other_opcodes_are_not_implemented() {
    // RFC 1035 section 4.1.1: NOTIMP, "the name server does not support the
    // requested kind of query".
    for opcode in [OpCode::Status, OpCode::Notify, OpCode::Update] {
        let wire = query(opcode, &[("example.com.", RecordType::SOA)], None);
        assert_eq!(decoded(wire).immediate_error(), Some(4), "{opcode:?}");
    }
}

#[test]
fn two_opt_records_are_a_format_error() {
    // RFC 6891 section 6.1.1: "If a query message with more than one OPT RR
    // is received, a FORMERR (RCODE=1) MUST be returned." hickory refuses
    // the message outright.
    let wire = query(
        OpCode::Query,
        &[("www.example.com.", RecordType::A)],
        Some(0),
    );
    let opt = wire[wire.len() - 11..].to_vec();
    let mut doubled = wire.clone();
    doubled.extend(&opt);
    doubled[11] = 2;
    assert!(OtherMessage::from_vec(&doubled).is_err());
    assert_eq!(decoded(wire).immediate_error(), None);
    // The codec refuses the message (the spec's `multipleOpt`), and says it
    // carried OPT, so the server's FORMERR carries OPT too (section 7).
    let mut parser = Wire::parser();
    let mut piece = Piece::new(&doubled);
    let refused = loop {
        parser.step(Time(0), &mut piece);
        match parser.next() {
            Some(Ok(_)) => {}
            Some(Err(error)) => break error,
            None => panic!("the codec read past the second OPT"),
        }
    };
    assert_eq!(refused, Error::Opt(OptFault::Multiple));
    assert!(parser.opt_present());
    let mut engine = server();
    let route = Route::Udp {
        local: address(1, 53),
        remote: address(9, 40000),
    };
    engine.step(Input::Malformed {
        route,
        octets: Received(doubled),
        opt_present: parser.opt_present(),
    });
    match engine.step(Input::Drain) {
        Some(Output::Respond {
            route: reply,
            origin: Origin::Malformed { opt_present, .. },
        }) => {
            assert!(reply.same(&route));
            assert!(opt_present, "FORMERR with OPT");
        }
        _ => panic!("a FORMERR plan"),
    }
}

fn address(last: u8, port: u16) -> Endpoint {
    let mut addr = [0; 16];
    addr[..4].copy_from_slice(&[192, 0, 2, last]);
    Endpoint {
        addr,
        wide: false,
        port,
    }
}

/// A server listening on 192.0.2.1 port 53.
fn server() -> Dns<Received, 8, 2, 8, 64, 64, 1, 2> {
    Dns::new(Config {
        work_limit: 8,
        max_retained: 64,
        max_lookups: 8,
        udp_receive: 1232,
        udp_minimum: 2000,
        no_history: 5000,
        retry_limit: 4,
        tcp_wait: 10000,
        server_idle: 5000,
        sources: [address(1, 53000)],
        source_count: 1,
        excluded: [40000, 40001],
        excluded_count: 2,
        listeners: [address(1, 53)],
        listener_count: 1,
        unicast: [Address {
            addr: address(1, 53).addr,
            wide: false,
        }],
        unicast_count: 1,
        server_hold_ms: 5000,
        held_max: 8,
    })
    .expect("configuration fits the tables")
}

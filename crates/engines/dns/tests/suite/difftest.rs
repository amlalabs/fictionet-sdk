//! Reference vectors exercised through the public endpoint interface.

use fictionet_core::{Address, Endpoint, Time};
use fictionet_engine_dns::{
    Application, Draw, EdnsMode, Limits, Lookup, Name, NameError, Output, Question, Resolver,
    Server,
};
use hickory_proto::{
    rr::{Name as ReferenceName, domain::Label},
    serialize::binary::{BinDecodable, BinDecoder},
};

/// The first query for `question`, with its ID and the size its OPT offers.
fn first_query(question: Question, edns: EdnsMode) -> (u16, Question, Option<u16>) {
    let limits = Limits {
        lookups: 1,
        servers: 1,
        work: 1,
        connections: 1,
    };
    let mut resolver = Resolver::builder(limits, &[Address::V4([192, 0, 2, 1])])
        .build(Time::ZERO)
        .expect("a resolver");
    resolver.take_above(Application::Lookup(Lookup {
        handle: 1,
        question,
        servers: &[Server {
            remote: Endpoint::new(Address::V4([192, 0, 2, 53]), 53),
            local: None,
        }],
        deadline: Time::from_millis(60_000),
        tcp_first: false,
        edns,
    }));
    resolver.take_above(Application::Entropy(Draw {
        id: 0xbeef,
        port: 41_000,
        case: [0; 32],
    }));
    match resolver.give() {
        Some(Output::Query {
            id, question, opt, ..
        }) => (id, question, opt),
        other => panic!("a query, not {other:?}"),
    }
}

fn addresses_of(name: Name) -> Question {
    Question {
        name,
        qtype: 1,
        qclass: 1,
    }
}

fn ordinary_name() -> Name {
    Name::from_wire(b"\x03www\x07example\x03com\x00").unwrap()
}

fn reference(name: Name) -> ReferenceName {
    ReferenceName::read(&mut BinDecoder::new(name.wire())).expect("valid reference name")
}

fn sent_name(wire: &[u8]) {
    let name = Name::from_wire(wire).unwrap();
    let (_, question, _) = first_query(addresses_of(name), EdnsMode::Optional);
    assert_eq!(reference(question.name), reference(name));
}

fn rejected_name(wire: &[u8]) {
    assert!(ReferenceName::read(&mut BinDecoder::new(wire)).is_err());
    assert_eq!(Name::from_wire(wire), Err(NameError::NotOneName));
}

#[test]
fn root_name_is_sent() {
    // hickory-proto 0.26.3 src/rr/domain/name.rs test_fqdn; RFC 1035 section 3.1.
    sent_name(&[0]);
}

#[test]
fn mixed_case_name_is_sent() {
    // hickory-proto 0.26.3 src/rr/domain/name.rs test_encoding.
    sent_name(b"\x03WWW\x07example\x03COM\x00");
}

#[test]
fn underscore_labels_are_sent() {
    // hickory-proto 0.26.3 src/rr/domain/name.rs test_underscore; RFC 2181 section 11.
    for label in [b"_begin".as_slice(), b"mid_dle", b"end_"] {
        let mut wire = vec![label.len() as u8];
        wire.extend_from_slice(label);
        wire.push(0);
        sent_name(&wire);
    }
}

#[test]
fn arbitrary_label_octets_are_sent() {
    // hickory-proto 0.26.3 src/rr/domain/label.rs test_encoding (raw label path);
    // RFC 2181 section 11 permits every octet, including embedded root and dot octets.
    for octet in 0..=255 {
        assert!(Label::from_raw_bytes(&[octet]).is_ok());
        sent_name(&[1, octet, 0]);
    }
    sent_name(b"\x07ben.fry\x00");
}

#[test]
fn maximum_label_is_sent() {
    // hickory-proto 0.26.3 src/rr/domain/name.rs test_length_limits.
    let mut wire = vec![63];
    wire.extend_from_slice(&[b'a'; 63]);
    wire.push(0);
    sent_name(&wire);
}

#[test]
fn maximum_wire_name_is_sent() {
    // hickory-proto 0.26.3 src/rr/domain/name.rs test_length_limits.
    let mut wire = Vec::new();
    for length in [63, 63, 63, 61] {
        wire.push(length);
        wire.extend(std::iter::repeat_n(b'a', length as usize));
    }
    wire.push(0);
    sent_name(&wire);
}

#[test]
fn oversized_label_is_refused() {
    // hickory-proto 0.26.3 src/rr/domain/label.rs test_label_too_long_raw.
    let label = b"alwaystestingcodewithatoolonglabeltoolongtofitin63bytesisagoodhabit";
    assert!(Label::from_raw_bytes(label).is_err());
    let mut wire = vec![label.len() as u8];
    wire.extend_from_slice(label);
    wire.push(0);
    rejected_name(&wire);
}

#[test]
fn reserved_label_types_are_refused() {
    // dnspython 2.8.0 tests/test_name.py testBadFromWire3 and testBadFromWire4;
    // RFC 1035 section 3.1 reserves these high label bits.
    rejected_name(b"\xbffoo");
    rejected_name(b"\x41foo");
}

#[test]
fn missing_root_is_refused() {
    // RFC 1035 section 3.1: the root terminates a wire name.
    rejected_name(b"\x03www");
}

#[test]
fn incomplete_label_is_refused() {
    // RFC 1035 section 3.1: the length octet precedes that many label octets.
    rejected_name(b"\x03ww");
}

#[test]
fn empty_wire_name_is_refused() {
    // RFC 1035 section 3.1: even the root needs its length octet.
    rejected_name(&[]);
}

#[test]
fn octets_after_root_are_refused() {
    // RFC 1035 section 3.1: root terminates the supplied uncompressed name.
    assert_eq!(
        Name::from_wire(b"\x00\x01a\x00"),
        Err(NameError::NotOneName)
    );
}

#[test]
fn name_larger_than_wire_limit_is_unrepresentable() {
    // hickory-proto 0.26.3 src/rr/domain/name.rs test_length_limits; RFC 1035 section 2.3.4.
    let labels: Vec<Vec<u8>> = [63, 63, 63, 62].map(|n| vec![b'a'; n]).into();
    assert!(ReferenceName::from_labels(labels.iter().map(Vec::as_slice)).is_err());
    let mut wire = Vec::new();
    for label in labels {
        wire.push(label.len() as u8);
        wire.extend(label);
    }
    wire.push(0);
    assert_eq!(Name::from_wire(&wire), Err(NameError::NotOneName));
}

#[test]
fn rfc_example_names_are_sent() {
    // RFC 1035 section 4.1.4: F.ISI.ARPA., FOO.F.ISI.ARPA., ARPA.
    for wire in [
        b"\x01F\x03ISI\x04ARPA\x00".as_slice(),
        b"\x03FOO\x01F\x03ISI\x04ARPA\x00",
        b"\x04ARPA\x00",
    ] {
        sent_name(wire);
    }
}

#[test]
fn query_preserves_question_and_entropy() {
    // RFC 1035 section 4.1.2; RFC 5452 sections 9.1 and 9.2.
    let asked = Question {
        qtype: 28,
        ..addresses_of(ordinary_name())
    };
    let (id, question, _) = first_query(asked, EdnsMode::Optional);
    assert_eq!(id, 0xbeef);
    assert_eq!(reference(question.name), reference(asked.name));
    assert_eq!((question.qtype, question.qclass), (28, 1));
}

#[test]
fn the_edns_mode_decides_the_offered_size() {
    // RFC 6891 sections 6.1.1 and 6.2.3; dnspython tests/test_message.py test_edns_properties;
    // hickory-proto 0.26.3 src/op/edns.rs test_encode_decode.
    for (mode, size) in [
        (EdnsMode::Off, None),
        (EdnsMode::Optional, Some(1232)),
        (EdnsMode::Required, Some(1232)),
    ] {
        assert_eq!(first_query(addresses_of(ordinary_name()), mode).2, size);
    }
}

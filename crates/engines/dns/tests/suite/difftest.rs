//! Reference vectors exercised through the public endpoint interface.

use fictionet_engine_dns::{
    Address, Config, Connection, Dns, EdnsMode, Endpoint, Failure, Input, Lookup, Name, Output,
    Question, Route,
};
use hickory_proto::{
    rr::{Name as ReferenceName, domain::Label},
    serialize::binary::{BinDecodable, BinDecoder},
};

type Engine = Dns<8, 2, 8, 64, 64, 1, 2>;

fn endpoint(last: u8, port: u16) -> Endpoint {
    let mut addr = [0; 16];
    addr[..4].copy_from_slice(&[192, 0, 2, last]);
    Endpoint {
        addr,
        wide: false,
        port,
    }
}

fn engine() -> Engine {
    Engine::new(Config {
        work_limit: 8,
        max_retained: 64,
        max_lookups: 8,
        udp_receive: 1232,
        udp_minimum: 2000,
        no_history: 5000,
        retry_limit: 4,
        tcp_wait: 10000,
        server_idle: 5000,
        sources: [endpoint(1, 53000)],
        source_count: 1,
        excluded: [40000, 40001],
        excluded_count: 2,
        unicast: [Address {
            addr: endpoint(1, 53).addr,
            wide: false,
        }],
        unicast_count: 1,
    })
    .expect("configuration fits the tables")
}

fn lookup(handle: u64, name: Name) -> Lookup<2> {
    Lookup {
        handle,
        question: Question {
            name,
            qtype: 1,
            qclass: 1,
        },
        servers: [endpoint(53, 53), endpoint(54, 53)],
        server_count: 2,
        sources: [fictionet_engine_dns::Address::ZERO; 2],
        deadline: 60000,
        tcp_first: false,
        edns: EdnsMode::Optional,
    }
}

fn ordinary_name() -> Name {
    Name::from_wire(b"\x03www\x07example\x03com\x00").unwrap()
}

fn reference(name: Name) -> ReferenceName {
    ReferenceName::read(&mut BinDecoder::new(name.bytes())).expect("valid reference name")
}

fn draw(engine: &mut Engine, id: u16, port: u16, elapsed_ms: u64) {
    assert!(
        engine
            .step(Input::Entropy {
                id,
                port,
                case: [0; 32],
            })
            .is_none()
    );
    assert!(engine.step(Input::Tick { elapsed_ms }).is_none());
}

fn query(engine: &mut Engine) -> (Route, u16, Question, Option<u16>) {
    match engine.step(Input::Drain) {
        Some(Output::Query {
            route,
            id,
            question,
            opt,
            ..
        }) => (route, id, question, opt),
        _ => panic!("expected a query"),
    }
}

fn sent_name(wire: &[u8]) {
    let name = Name::from_wire(wire).unwrap();
    let expected = reference(name);
    let mut engine = engine();
    assert!(engine.step(Input::Lookup(lookup(1, name))).is_none());
    draw(&mut engine, 0x4321, 41000, 0);
    let (_, _, question, _) = query(&mut engine);
    assert_eq!(reference(question.name), expected);
    assert!(engine.step(Input::Drain).is_none());
}

fn rejected_name(wire: &[u8]) {
    assert!(ReferenceName::read(&mut BinDecoder::new(wire)).is_err());
    let mut engine = engine();
    let name = Name::from_wire(wire).unwrap();
    assert!(engine.step(Input::Lookup(lookup(1, name))).is_none());
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Failed {
            handle: 1,
            why: Failure::BadRequest
        })
    ));
    assert_eq!(engine.lookups(), 0);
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
fn oversized_label_is_a_bad_request() {
    // hickory-proto 0.26.3 src/rr/domain/label.rs test_label_too_long_raw.
    let label = b"alwaystestingcodewithatoolonglabeltoolongtofitin63bytesisagoodhabit";
    assert!(Label::from_raw_bytes(label).is_err());
    let mut wire = vec![label.len() as u8];
    wire.extend_from_slice(label);
    wire.push(0);
    rejected_name(&wire);
}

#[test]
fn reserved_label_types_are_bad_requests() {
    // dnspython 2.8.0 tests/test_name.py testBadFromWire3 and testBadFromWire4;
    // RFC 1035 section 3.1 reserves these high label bits.
    rejected_name(b"\xbffoo");
    rejected_name(b"\x41foo");
}

#[test]
fn missing_root_is_a_bad_request() {
    // RFC 1035 section 3.1: the root terminates a wire name.
    rejected_name(b"\x03www");
}

#[test]
fn incomplete_label_is_a_bad_request() {
    // RFC 1035 section 3.1: the length octet precedes that many label octets.
    rejected_name(b"\x03ww");
}

#[test]
fn empty_wire_name_is_a_bad_request() {
    // RFC 1035 section 3.1: even the root needs its length octet.
    rejected_name(&[]);
}

#[test]
fn octets_after_root_are_a_bad_request() {
    // RFC 1035 section 3.1: root terminates the supplied uncompressed name.
    let mut engine = engine();
    engine.step(Input::Lookup(lookup(
        1,
        Name::from_wire(b"\x00\x01a\x00").unwrap(),
    )));
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Failed {
            why: Failure::BadRequest,
            ..
        })
    ));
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
    assert!(Name::from_wire(&wire).is_none());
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
    let mut engine = engine();
    let mut request = lookup(1, ordinary_name());
    request.question.qtype = 28;
    engine.step(Input::Lookup(request));
    draw(&mut engine, 0xbeef, 41000, 0);
    let (route, id, question, _) = query(&mut engine);
    assert_eq!(id, 0xbeef);
    assert_eq!(reference(question.name), reference(request.question.name));
    assert_eq!(question.qtype, request.question.qtype);
    assert_eq!(question.qclass, request.question.qclass);
    match route {
        Route::Udp { local, remote } => {
            assert_eq!(local.port, 41000);
            assert!(remote.same(&request.servers[0]));
        }
        _ => panic!("expected UDP"),
    }
    assert!(engine.step(Input::Drain).is_none());
}

#[test]
fn edns_off_omits_opt() {
    // RFC 6891 section 6.1.1; hickory-proto 0.26.3 src/op/edns.rs test_encode_decode.
    let mut engine = engine();
    let mut request = lookup(1, ordinary_name());
    request.edns = EdnsMode::Off;
    engine.step(Input::Lookup(request));
    draw(&mut engine, 1, 41000, 0);
    assert!(query(&mut engine).3.is_none());
}

#[test]
fn edns_modes_offer_payload_size() {
    // RFC 6891 sections 6.1.1 and 6.2.3; dnspython tests/test_message.py test_edns_properties.
    for mode in [EdnsMode::Optional, EdnsMode::Required] {
        let mut engine = engine();
        let mut request = lookup(1, ordinary_name());
        request.edns = mode;
        engine.step(Input::Lookup(request));
        draw(&mut engine, 1, 41000, 0);
        assert_eq!(query(&mut engine).3, Some(1232));
    }
}

#[test]
fn forbidden_ports_and_configured_exclusions_do_not_send() {
    // RFC 5452 section 9.2 permits 53 or 1024 and above, subject to exclusions.
    for port in (0..1024).filter(|port| *port != 53).chain([40000, 40001]) {
        let mut engine = engine();
        engine.step(Input::Lookup(lookup(1, ordinary_name())));
        draw(&mut engine, 1, port, 0);
        assert!(engine.step(Input::Drain).is_none());
        draw(&mut engine, 2, 41000, 0);
        assert!(matches!(query(&mut engine).0, Route::Udp { local, .. } if local.port == 41000));
    }
}

#[test]
fn entropy_boundary_ids_and_ports_are_sent() {
    // RFC 5452 section 9.2: the full query ID range and the available ports, "53, or 1024 and above".
    for (id, port) in [(0, 1024), (u16::MAX, u16::MAX), (1, 53)] {
        let mut engine = engine();
        engine.step(Input::Lookup(lookup(1, ordinary_name())));
        draw(&mut engine, id, port, 0);
        let (route, actual_id, _, _) = query(&mut engine);
        assert_eq!(actual_id, id);
        assert!(matches!(route, Route::Udp { local, .. } if local.port == port));
    }
}

#[test]
fn concurrent_lookups_use_distinct_ports() {
    // RFC 5452 section 9.2: simultaneous outstanding queries use different source ports.
    let mut engine = engine();
    engine.step(Input::Lookup(lookup(1, ordinary_name())));
    engine.step(Input::Lookup(lookup(2, Name::ROOT)));
    draw(&mut engine, 1, 41000, 0);
    let first = query(&mut engine).0;
    draw(&mut engine, 2, 41000, 0);
    assert!(engine.step(Input::Drain).is_none());
    draw(&mut engine, 2, 41001, 0);
    match (first, query(&mut engine).0) {
        (Route::Udp { local: a, .. }, Route::Udp { local: b, .. }) => assert_ne!(a.port, b.port),
        _ => panic!("expected UDP queries"),
    }
}

#[test]
fn silent_server_is_retried_with_server_rotation() {
    // RFC 1035 sections 4.2.1 and 7.2: retry and try other servers; exact scheduling is policy.
    // hickory-dns 0.26.3 crates/resolver/src/name_server_pool.rs test_pool_retries_on_timeout,
    // through its retry and rotation prefix; successful receipt waits for Input::Message.
    let mut engine = engine();
    engine.step(Input::Lookup(lookup(1, ordinary_name())));
    draw(&mut engine, 1, 41000, 0);
    let first = query(&mut engine).0;
    let mut rotated = false;
    let mut retried = false;
    for attempt in 1..=3 {
        draw(&mut engine, 1 + attempt, 41000 + attempt, 10000);
        if let Some(Output::Query { route, .. }) = engine.step(Input::Drain) {
            retried = true;
            if let (Route::Udp { remote: a, .. }, Route::Udp { remote: b, .. }) = (first, route) {
                rotated |= !a.same(&b);
            }
        }
    }
    assert!(retried && rotated);
}

#[test]
fn lookup_deadline_finishes_with_timeout() {
    // RFC 1035 section 7.2 bounds work; the caller supplies the deadline through Lookup.
    let mut engine = engine();
    let mut request = lookup(1, ordinary_name());
    request.deadline = 100;
    engine.step(Input::Lookup(request));
    draw(&mut engine, 1, 41000, 0);
    query(&mut engine);
    engine.step(Input::Tick { elapsed_ms: 100 });
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Failed {
            handle: 1,
            why: Failure::Timeout
        })
    ));
    assert_eq!(engine.lookups(), 0);
    assert_eq!(engine.retained(), 0);
}

fn tcp_query(engine: &mut Engine) -> (Endpoint, Endpoint) {
    let mut request = lookup(1, ordinary_name());
    request.tcp_first = true;
    engine.step(Input::Lookup(request));
    engine.step(Input::Tick { elapsed_ms: 0 });
    let (local, remote) = match engine.step(Input::Drain) {
        Some(Output::Connect { local, remote }) => (local, remote),
        _ => panic!("expected TCP connect"),
    };
    engine.step(Input::Established(Connection {
        key: 7,
        local,
        remote,
        client: true,
        activity: 0,
    }));
    draw(engine, 42, 41000, 0);
    assert!(matches!(query(engine), (Route::Tcp { key: 7 }, 42, _, _)));
    (local, remote)
}

#[test]
fn tcp_first_connects_before_sending() {
    // RFC 7766 section 5 permits TCP before UDP.
    tcp_query(&mut engine());
}

#[test]
fn connection_loss_never_sends_on_closed_connection() {
    // RFC 7766 section 6.2.1: reconnect after unexpected connection closure.
    let mut engine = engine();
    tcp_query(&mut engine);
    engine.step(Input::Closed { key: 7 });
    assert!(!engine.has_connection(7));
    draw(&mut engine, 43, 41001, 10000);
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Connect { .. })
    ));
}

#[test]
fn a_fork_keeps_the_pending_query_and_can_retry_it() {
    let mut original = engine();
    assert!(
        original
            .step(Input::Lookup(lookup(1, ordinary_name())))
            .is_none()
    );
    draw(&mut original, 1, 41000, 0);
    let mut fork = original.clone();

    for (id, port, elapsed) in [(1, 41000, 0), (2, 41001, 10000)] {
        if elapsed != 0 {
            draw(&mut original, id, port, elapsed);
            draw(&mut fork, id, port, elapsed);
        }
        let (route, query_id, question, opt) = query(&mut original);
        let (fork_route, fork_id, fork_question, fork_opt) = query(&mut fork);
        assert!(route.same(&fork_route));
        assert_eq!(query_id, id);
        assert_eq!(query_id, fork_id);
        assert_eq!(question.name.bytes(), fork_question.name.bytes());
        assert_eq!(
            (question.qtype, question.qclass, opt),
            (fork_question.qtype, fork_question.qclass, fork_opt)
        );
        assert!(original.step(Input::Drain).is_none());
        assert!(fork.step(Input::Drain).is_none());
    }
}

//! Typed records reach a client as the octets of their type, and data that a
//! record does not hold is refused. The replies are read by hickory-proto.

use std::net::{Ipv4Addr, Ipv6Addr};

use fictionet_engine_dns::responder::{
    Ask, Limits, Outcome, Owned, Refusal, Server, Transport, Zone, ZoneId,
};
use fictionet_engine_dns::{Class, Data, Name, Record, RecordType, Soa};
use hickory_proto::op::{Message, MessageType, OpCode, Query};
use hickory_proto::rr::Name as ReferenceName;

fn name(text: &str) -> Name {
    Name::from_text(text).unwrap()
}

/// A server of `example.` with room for `octets` octets of zone data.
fn server(octets: usize) -> (Server<Owned>, ZoneId) {
    let limits = Limits {
        zones: 1,
        records: 16,
        blocked: 0,
        octets,
        reply_records: 8,
    };
    let mut server = Server::builder(limits).build().unwrap();
    let zone = Zone {
        origin: &name("example."),
        class: Class::IN,
        soa: Soa {
            primary: &name("ns.example."),
            mailbox: &name("admin.example."),
            serial: 1,
            refresh_s: 2,
            retry_s: 3,
            expire_s: 4,
            minimum_s: 5,
        },
        soa_ttl_s: 60,
        name_server: &name("ns.example."),
        name_server_ttl_s: 60,
    };
    let zone = server.add_zone(&zone).unwrap();
    (server, zone)
}

fn add(server: &mut Server<Owned>, zone: ZoneId, data: Data<'_>) -> Result<(), Refusal> {
    let record = Record {
        owner: &name("x.example."),
        ttl_s: 60,
        data,
    };
    server.add_record(zone, &record)
}

/// The data of the answer to a query for the type `kind` of `owner`.
fn answer(server: &mut Server<Owned>, owner: &str, kind: RecordType) -> String {
    let mut query = Message::new(1, MessageType::Query, OpCode::Query);
    query.add_query(Query::query(
        ReferenceName::from_ascii(owner).unwrap(),
        kind.0.into(),
    ));
    let query = query.to_vec().unwrap();
    let mut out = [0; 1232];
    let outcome = server.answer(Transport::Udp, &query, &mut out, Ask::Never);
    let Outcome::Reply { length } = outcome else {
        panic!("{outcome:?}");
    };
    let reply = Message::from_vec(&out[..length]).unwrap();
    assert_eq!(reply.answers.len(), 1);
    assert_eq!(u16::from(reply.answers[0].record_type()), kind.0);
    reply.answers[0].data.to_string()
}

#[test]
fn typed_data_is_what_a_client_reads() {
    let (mut server, zone) = server(1024);
    let host = name("host.example.org.");
    for (data, read) in [
        (Data::A(Ipv4Addr::new(192, 0, 2, 42)), "192.0.2.42"),
        (
            Data::Aaaa(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0x42)),
            "2001:db8::42",
        ),
        (Data::Ptr(&host), "host.example.org."),
        (
            Data::Mx {
                preference: 258,
                exchange: &host,
            },
            "258 host.example.org.",
        ),
        (
            Data::Srv {
                priority: 258,
                weight: 772,
                port: 5060,
                target: &host,
            },
            "258 772 5060 host.example.org.",
        ),
        (Data::Txt(&[b"one ", b"", b"two"]), "one two"),
    ] {
        add(&mut server, zone, data).unwrap();
        assert_eq!(answer(&mut server, "x.example.", data.kind()), read);
        // A record held already is not added again.
        let held = server.records();
        add(&mut server, zone, data).unwrap();
        assert_eq!(server.records(), held);
    }
    let alias = Record {
        owner: &name("alias.example."),
        ttl_s: 60,
        data: Data::Cname(&host),
    };
    server.add_record(zone, &alias).unwrap();
    assert_eq!(
        answer(&mut server, "alias.example.", RecordType::CNAME),
        "host.example.org."
    );
    assert_eq!(
        answer(&mut server, "example.", RecordType::NS),
        "ns.example."
    );
    assert_eq!(
        answer(&mut server, "example.", RecordType::SOA),
        "ns.example. admin.example. 1 2 3 4 5"
    );
}

#[test]
fn data_that_a_record_does_not_hold_is_refused() {
    let (mut server, zone) = server(1024);
    // RFC 1035 section 3.3.14: one or more texts, each of at most 255 octets.
    assert_eq!(add(&mut server, zone, Data::Txt(&[])), Err(Refusal::Data));
    assert_eq!(
        add(&mut server, zone, Data::Txt(&[&[b'a'; 256]])),
        Err(Refusal::Data)
    );
    // An address of three octets, and a name that ends in a pointer.
    for (kind, octets) in [
        (RecordType::A, &[192, 0, 2][..]),
        (RecordType::NS, &[0xc0, 12]),
    ] {
        assert_eq!(
            add(&mut server, zone, Data::Other { kind, octets }),
            Err(Refusal::Data)
        );
    }
    // The whole table of octets is 1,024 long.
    let kind = RecordType(999);
    for length in [1024, 100_000] {
        let octets = &vec![0; length];
        assert_eq!(
            add(&mut server, zone, Data::Other { kind, octets }),
            Err(Refusal::NoRoom)
        );
    }
    assert_eq!(add(&mut server, zone, Data::Txt(&[&[b'a'; 255]])), Ok(()));
}

/// The octets of a type whose data ends in a name are refused when that name
/// is not a valid one, and an SOA's always: `Soa` is the only way to give it.
#[test]
fn octets_with_an_invalid_name_are_refused() {
    let (mut server, zone) = server(4096);
    let long = [&[63; 64].repeat(4)[..], &[0]].concat();
    let invalid = [
        &b""[..],
        b"\x01a",     // no root at the end
        b"\x05ab",    // a label past the end
        b"\x41a\0",   // a label type that does not exist
        b"\xc0\x0c",  // a pointer
        b"\x01a\0\0", // octets after the root
        &long,        // 257 octets
    ];
    for (kind, before) in [
        (RecordType::CNAME, 0),
        (RecordType::NS, 0),
        (RecordType::PTR, 0),
        (RecordType::MX, 2),
        (RecordType::SRV, 6),
        (RecordType::SOA, 0),
    ] {
        for name in invalid {
            let octets = &[&vec![0; before], name].concat();
            assert_eq!(
                add(&mut server, zone, Data::Other { kind, octets }),
                Err(Refusal::Data),
                "{kind:?} {name:?}"
            );
        }
    }
    let mut soa = b"\x02ns\0\x05admin\0".to_vec();
    soa.extend_from_slice(&[0; 20]);
    let kind = RecordType::SOA;
    assert_eq!(
        add(&mut server, zone, Data::Other { kind, octets: &soa }),
        Err(Refusal::Data)
    );
    for (kind, octets) in [
        (RecordType::MX, &b"\0\x0a\x02mx\0"[..]),
        (RecordType::SRV, b"\0\0\0\0\0\x35\x02ns\0"),
    ] {
        assert_eq!(add(&mut server, zone, Data::Other { kind, octets }), Ok(()));
    }
}

/// Octets after the end of the data are refused, also when the zone holds the
/// record that the octets before them spell.
#[test]
fn octets_after_the_data_of_a_held_record_are_refused() {
    let (mut server, zone) = server(4096);
    let one = &b"\x02ns\0"[..];
    let two = b"\x02ns\0\x05admin\0";
    let mut held = server.records();
    // The types whose names are compared without case (RFC 1035 section 3.3):
    // NS, MD, MF, MB, MG, MR, PTR, MINFO and MX. SRV and A are compared octet
    // for octet.
    for (kind, good) in [
        (2, one),
        (3, one),
        (4, one),
        (7, one),
        (8, one),
        (9, one),
        (12, one),
        (14, two),
        (15, b"\0\x0a\x02ns\0"),
        (33, b"\0\0\0\0\0\x35\x02ns\0"),
        (1, &[192, 0, 2, 42]),
    ] {
        let kind = RecordType(kind);
        let bad = &[good, b"\x01"].concat();
        let mut add = |octets| add(&mut server, zone, Data::Other { kind, octets });
        assert_eq!(add(bad), Err(Refusal::Data), "{kind:?}, not held");
        assert_eq!(add(good), Ok(()), "{kind:?}");
        assert_eq!(add(bad), Err(Refusal::Data), "{kind:?}, held");
        assert_eq!(add(good), Ok(()), "{kind:?}, again");
        held += 1;
        assert_eq!(server.records(), held, "{kind:?}");
    }
}

/// A record already held takes no room, so a full server takes it again.
#[test]
fn a_full_server_takes_a_record_it_holds() {
    let (mut server, zone) = server(120);
    let mut text = |octet| add(&mut server, zone, Data::Txt(&[&[octet; 20]]));
    assert_eq!(text(b'a'), Ok(()));
    assert_eq!(text(b'b'), Err(Refusal::NoRoom));
    assert_eq!(text(b'a'), Ok(()));
}

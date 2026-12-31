//! What a program loads is what a client is told, octet for octet, and a
//! query that has no room for its reply stays in the stream. The replies
//! expected here are written from the records the test loaded.

use std::net::Ipv4Addr;

use fictionet_engine_dns::responder::stream::{Stop, serve};
use fictionet_engine_dns::responder::{
    Ask, Limits, Outcome, Owned, Server, Transport, Zone, ZoneId,
};
use fictionet_engine_dns::{Class, Data, Name, Record, RecordType, Soa};

fn name(text: &str) -> Name {
    Name::from_text(text).unwrap()
}

/// A server that puts up to `reply_records` records in a reply, with the zone
/// `example.`.
fn server(reply_records: usize) -> (Server<Owned>, ZoneId) {
    let mut s = Server::builder(Limits {
        zones: 1,
        records: 64,
        blocked: 0,
        octets: 4096,
        reply_records,
    })
    .build()
    .unwrap();
    let ns = name("ns.example.");
    let id = s
        .add_zone(&Zone {
            origin: &name("Example."),
            class: Class::IN,
            soa: Soa {
                primary: &ns,
                mailbox: &ns,
                serial: 1,
                refresh_s: 3600,
                retry_s: 600,
                expire_s: 86400,
                minimum_s: 300,
            },
            soa_ttl_s: 3600,
            name_server: &ns,
            name_server_ttl_s: 3600,
        })
        .unwrap();
    (s, id)
}

/// An A question for `qname` with these flags.
fn query(id: u16, flags: u16, qname: &str) -> Vec<u8> {
    let mut m = id.to_be_bytes().to_vec();
    m.extend(flags.to_be_bytes());
    m.extend([0, 1, 0, 0, 0, 0, 0, 0]);
    m.extend(name(qname).wire());
    m.extend([0, 1, 0, 1]);
    m
}

/// The reply to `query` with these A records: the ID, RD, CD and the question
/// of the query, QR and AA set, and every other field zero.
fn reply(query: &[u8], answers: &[(&str, u32, [u8; 4])]) -> Vec<u8> {
    let mut m = query.to_vec();
    m[2] = 0x84 | (query[2] & 0x01);
    m[3] = query[3] & 0x10;
    m[7] = answers.len() as u8;
    for (owner, ttl_s, address) in answers {
        m.extend(name(owner).wire());
        m.extend([0, 1, 0, 1]);
        m.extend(ttl_s.to_be_bytes());
        m.extend([0, 4]);
        m.extend(address);
    }
    m
}

/// Every record is loaded in turn, and after each one every name is asked for:
/// the reply has the addresses loaded at that name, whatever the case of its
/// letters, in the order they came, with the owner and the TTL they were given
/// and each address once. Reserved flags of the query change nothing, a
/// record given as octets is as good as a typed one, and a buffer of just the
/// length of the reply is enough.
#[test]
fn a_reply_is_the_records_that_were_loaded() {
    let loaded = [
        ("www.example.", 600, [192, 0, 2, 80]),
        ("example.", 60, [192, 0, 2, 1]),
        ("WWW.example.", 600, [192, 0, 2, 7]),
        ("www.EXAMPLE.", 600, [192, 0, 2, 80]),
        ("*.example.", 0, [255, 255, 255, 255]),
        ("a.www.example.", 0x7fff_ffff, [0, 0, 0, 0]),
        ("www.example.", 600, [192, 0, 2, 9]),
    ];
    let (mut s, id) = server(3);
    for (n, (owner, ttl_s, address)) in loaded.iter().enumerate() {
        let data = if n % 2 == 0 {
            Data::A(Ipv4Addr::from(*address))
        } else {
            Data::Other {
                kind: RecordType::A,
                octets: address,
            }
        };
        let record = Record {
            owner: &name(owner),
            ttl_s: *ttl_s,
            data,
        };
        s.add_record(id, &record).unwrap();
        for (qname, ..) in &loaded[..=n] {
            let mut held: Vec<(&str, u32, [u8; 4])> = Vec::new();
            for r in &loaded[..=n] {
                if r.0.eq_ignore_ascii_case(qname) && held.iter().all(|h| h.2 != r.2) {
                    held.push(*r);
                }
            }
            for bit in [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] {
                let q = query(0x1234, 1 << bit, qname);
                let expected = reply(&q, &held);
                let mut out = vec![0; expected.len()];
                let done = s.answer(Transport::Udp, &q, &mut out, Ask::Missing);
                let length = expected.len();
                assert_eq!(done, Outcome::Reply { length }, "{qname} {bit}");
                assert_eq!(out, expected, "{qname} {bit}");
            }
        }
    }
}

/// The octets of the whole frames at the front of `stream`.
fn frames(mut stream: &[u8]) -> Vec<Vec<u8>> {
    let mut found = Vec::new();
    while stream.len() >= 2 {
        let end = 2 + usize::from(u16::from_be_bytes([stream[0], stream[1]]));
        if stream.len() < end {
            break;
        }
        found.push(stream[2..end].to_vec());
        stream = &stream[end..];
    }
    found
}

/// Whatever room `serve` has, every query it takes gets a reply with its ID,
/// the queries it leaves are whole in the stream, and when it stops it lacks
/// the room it names.
#[test]
fn a_query_without_room_for_its_reply_is_not_taken() {
    let (mut s, id) = server(3);
    for last in 0..3 {
        let record = Record {
            owner: &name("www.example."),
            ttl_s: 60,
            data: Data::A(Ipv4Addr::new(192, 0, 2, last)),
        };
        s.add_record(id, &record).unwrap();
    }
    let mut response = query(3, 0x8000, "www.example.");
    response[7] = 1;
    let messages = [
        query(1, 0, "www.example."),
        vec![0; 11],
        query(2, 0, "none.example."),
        response,
        vec![0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        query(5, 0x2800, "www.example."),
        query(6, 0, "www.example."),
    ];
    let mut stream = Vec::new();
    for m in &messages {
        stream.extend((m.len() as u16).to_be_bytes());
        stream.extend(m);
    }
    stream.extend([0, 12, 7]);
    for out_len in 0..420 {
        for buffer_len in (0..120).chain([512]) {
            let (mut out, mut buffer) = (vec![0; out_len], vec![0; buffer_len]);
            let served = serve(&mut s, &stream, &mut out, &mut buffer, Ask::Never);
            let taken = frames(&stream[..served.consumed]);
            let left = frames(&stream[served.consumed..]);
            assert_eq!([taken.clone(), left.clone()].concat(), messages);
            let asked = taken.iter().filter(|m| m.len() >= 12 && m[2] < 0x80);
            let ids: Vec<_> = asked.map(|m| [m[0], m[1]]).collect();
            let replies = frames(&out[..served.written]);
            let told: Vec<_> = replies.iter().map(|m| [m[0], m[1]]).collect();
            assert_eq!(told, ids);
            assert!(replies.iter().all(|m| m[2] >= 0x80));
            match served.stop {
                Stop::Incomplete => assert!(left.is_empty()),
                Stop::OutFull { length } => {
                    assert!(!left.is_empty() && out_len - served.written < length);
                    assert!(length <= buffer_len + 2);
                }
                Stop::BufferFull { length } => {
                    assert!(!left.is_empty() && buffer_len < length && length <= 282);
                }
                Stop::Missing(name) => panic!("{name:?} was not asked for"),
            }
        }
    }
}

/// Whether `name` is `above` or a name below it.
fn below(name: &str, above: &str) -> bool {
    name == above || name.ends_with(&format!(".{above}"))
}

/// Records that rule each other out, hide each other or stand for other names.
/// Each has its owner, its type and the last octet of its address or its target.
const MIXED: [(&str, RecordType, &str); 10] = [
    ("www.example.", RecordType::A, "1"),
    ("www.example.", RecordType::A, "2"),
    ("www.example.", RecordType::CNAME, "gone.example."),
    ("www.example.", RecordType::DNAME, "b.example."),
    ("example.", RecordType::DNAME, "example.org."),
    ("*.example.", RecordType::A, "3"),
    ("*.www.example.", RecordType::CNAME, "a.b.example."),
    ("a.b.example.", RecordType::A, "4"),
    ("b.example.", RecordType::DNAME, "www.example."),
    ("b.example.", RecordType::NS, "www.example."),
];

/// Loads each of `MIXED` that the server accepts after `loaded`, `more` deep,
/// and calls `check` on every server on the way.
fn load(
    s: &Server<Owned>,
    id: ZoneId,
    loaded: &mut Vec<usize>,
    more: usize,
    check: &mut impl FnMut(&mut Server<Owned>, &[usize]),
) {
    check(&mut s.clone(), loaded);
    if more == 0 {
        return;
    }
    for (n, (owner, kind, value)) in MIXED.iter().enumerate() {
        let octets = match *kind {
            RecordType::A => vec![192, 0, 2, value.parse().unwrap()],
            _ => name(value).wire().to_vec(),
        };
        let record = Record {
            owner: &name(owner),
            ttl_s: 60,
            data: Data::Other {
                kind: *kind,
                octets: &octets,
            },
        };
        let mut next = s.clone();
        if next.add_record(id, &record).is_ok() {
            loaded.push(n);
            load(&next, id, loaded, more - 1, check);
            loaded.pop();
        }
    }
}

/// No other record that the zone took changes the reply for a name with
/// addresses: an alias, a DNAME or a wildcard beside them, in any order.
#[test]
fn other_records_do_not_change_the_reply_for_an_address() {
    let (s, id) = server(8);
    let mut replies = 0;
    load(&s, id, &mut Vec::new(), 4, &mut |s, loaded| {
        let records = || loaded.iter().map(|&n| MIXED[n]);
        for (qname, kind, _) in records() {
            let delegated = records().any(|r| r.1 == RecordType::NS && below(qname, r.0));
            if kind != RecordType::A || delegated {
                continue;
            }
            let mut held: Vec<(&str, u32, [u8; 4])> = Vec::new();
            for (owner, _, last) in records().filter(|r| (r.0, r.1) == (qname, RecordType::A)) {
                let address = [192, 0, 2, last.parse().unwrap()];
                if held.iter().all(|h| h.2 != address) {
                    held.push((owner, 60, address));
                }
            }
            let q = query(9, 0, qname);
            let expected = reply(&q, &held);
            let mut out = vec![0; 512];
            let done = s.answer(Transport::Udp, &q, &mut out, Ask::Missing);
            let length = expected.len();
            assert_eq!(done, Outcome::Reply { length }, "{qname} {loaded:?}");
            assert_eq!(out[..length], expected, "{qname} {loaded:?}");
            replies += 1;
        }
    });
    assert!(replies > 100);
}

/// A name is reported missing only if it is in the zone with nothing loaded at
/// it or below it, and only if it is the name in the query or an alias that was
/// loaded leads to it.
#[test]
fn a_name_reported_missing_was_not_loaded() {
    let (s, id) = server(8);
    let mut reported = 0;
    load(&s, id, &mut Vec::new(), 3, &mut |s, loaded| {
        let records = || loaded.iter().map(|&n| MIXED[n]);
        let asked = MIXED.iter().map(|r| r.0);
        for qname in asked.chain(["c.d.example.", "a.www.example.", "example.org.", "."]) {
            let q = query(9, 0, qname);
            let mut stream = (q.len() as u16).to_be_bytes().to_vec();
            stream.extend(&q);
            let (mut out, mut buffer) = ([0; 1024], [0; 1024]);
            let served = serve(s, &stream, &mut out, &mut buffer, Ask::Missing);
            let Stop::Missing(missing) = served.stop else {
                assert_eq!(served.consumed, stream.len(), "{qname} {loaded:?}");
                continue;
            };
            assert_eq!((served.consumed, served.written), (0, 0));
            for on in [Transport::Udp, Transport::Tcp] {
                let done = s.answer(on, &q, &mut out, Ask::Missing);
                assert_eq!(done, Outcome::Missing(missing), "{on:?} {qname} {loaded:?}");
            }
            let is = |text: &str| missing.wire().eq_ignore_ascii_case(name(text).wire());
            let known = [
                "gone.example.",
                "a.gone.example.",
                "c.d.example.",
                "a.www.example.",
                "www.example.",
                "a.b.example.",
                "b.example.",
                "*.example.",
                "*.www.example.",
                "*.b.example.",
                "www.b.example.",
            ];
            let missing = known.into_iter().find(|text| is(text));
            let missing = missing.unwrap_or_else(|| panic!("{qname} {loaded:?}"));
            assert!(
                records().all(|r| !below(r.0, missing)),
                "{missing} {loaded:?}"
            );
            let leads = |r: (&str, RecordType, &str)| {
                [RecordType::CNAME, RecordType::DNAME].contains(&r.1) && below(missing, r.2)
            };
            assert!(
                missing == qname || records().any(leads),
                "{missing} {loaded:?}"
            );
            reported += 1;
        }
    });
    assert!(reported > 100);
}

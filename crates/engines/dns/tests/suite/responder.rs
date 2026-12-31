//! The responder answering queries from its zones: answers, CNAME chains,
//! negative answers with the SOA, wildcards, DNAME, referrals with glue,
//! additional addresses, blocked names with the Extended DNS Error, UDP
//! truncation and TCP, and the refusals of data that would break a zone.
//! Every reply is also decoded by hickory-proto.

use fictionet_core::{Address, Endpoint};
use fictionet_engine_dns::responder::stream::{Served, Stop, serve};
use fictionet_engine_dns::responder::{
    Ask, Limits, Outcome, Owned, Refusal, Server, Transport, Zone, ZoneId,
};
use fictionet_engine_dns::{Class, Data, Name, Record, RecordType, Soa};

const LIMITS: Limits = Limits {
    zones: 8,
    records: 256,
    blocked: 8,
    octets: 16384,
    reply_records: 64,
};

fn server() -> Server<Owned> {
    Server::builder(LIMITS).build().unwrap()
}

fn name(text: &str) -> Name {
    Name::from_text(text).unwrap()
}

/// The zone `origin` with one name server, and a TTL for both its records.
fn zone<'a>(origin: &'a Name, name_server: &'a Name, ttl_s: u32, minimum_s: u32) -> Zone<'a> {
    Zone {
        origin,
        class: Class::IN,
        soa: Soa {
            primary: name_server,
            mailbox: name_server,
            serial: 1,
            refresh_s: 3600,
            retry_s: 600,
            expire_s: 86400,
            minimum_s,
        },
        soa_ttl_s: ttl_s,
        name_server,
        name_server_ttl_s: ttl_s,
    }
}

fn mx(pref: u16, target: &str) -> Vec<u8> {
    let mut d = pref.to_be_bytes().to_vec();
    d.extend_from_slice(name(target).wire());
    d
}

/// A record from the octets of its data.
fn rec<'a>(owner: &'a Name, kind: u16, ttl_s: u32, octets: &'a [u8]) -> Record<'a> {
    Record {
        owner,
        ttl_s,
        data: Data::Other {
            kind: RecordType(kind),
            octets,
        },
    }
}

const A: u16 = 1;
const NS: u16 = 2;
const CNAME: u16 = 5;
const SOA: u16 = 6;
const MX: u16 = 15;
const TXT: u16 = 16;
const AAAA: u16 = 28;
const NXT: u16 = 30;
const SRV: u16 = 33;
const DNAME: u16 = 39;
const DS: u16 = 43;

/// The data of a DS record: a key tag, an algorithm and a SHA-256 digest.
const DS_DATA: [u8; 36] = [
    0x30, 0x39, 8, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
];

/// example.: SOA, NS ns1.example. (with its A), www A, alias CNAME www,
/// mail MX, *.wild A, a.b.ent A (b.ent an empty non-terminal), d DNAME
/// target.example., and a cut sub.example. with in-domain glue.
fn example(s: &mut Server<Owned>) -> ZoneId {
    let origin = name("example.");
    let ns1 = name("ns1.example.");
    let z = s.add_zone(&zone(&origin, &ns1, 3600, 300)).expect("zone");
    let add = |s: &mut Server<Owned>, owner: &str, kind: u16, ttl: u32, data: &[u8]| {
        let o = name(owner);
        s.add_record(z, &rec(&o, kind, ttl, data)).expect(owner);
    };
    add(s, "ns1.example.", A, 3600, &[192, 0, 2, 53]);
    add(s, "www.example.", A, 600, &[192, 0, 2, 80]);
    add(s, "www.example.", A, 600, &[192, 0, 2, 81]);
    add(
        s,
        "www.example.",
        AAAA,
        600,
        &[0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80],
    );
    add(s, "alias.example.", CNAME, 600, name("www.example.").wire());
    add(
        s,
        "loop1.example.",
        CNAME,
        600,
        name("loop2.example.").wire(),
    );
    add(
        s,
        "loop2.example.",
        CNAME,
        600,
        name("loop1.example.").wire(),
    );
    add(s, "mail.example.", MX, 600, &mx(10, "mx.example."));
    add(s, "mx.example.", A, 600, &[192, 0, 2, 25]);
    add(s, "*.wild.example.", A, 60, &[192, 0, 2, 99]);
    add(s, "a.b.ent.example.", TXT, 60, b"\x02hi");
    add(s, "d.example.", DNAME, 600, name("target.example.").wire());
    add(s, "x.target.example.", A, 600, &[192, 0, 2, 7]);
    add(s, "sub.example.", NS, 3600, name("ns.sub.example.").wire());
    add(s, "sub.example.", NS, 3600, name("ns.other.test.").wire());
    add(s, "ns.sub.example.", A, 3600, &[192, 0, 2, 54]);
    z
}

/// A standard query with RD clear, and OPT offering `payload` when given.
fn query(id: u16, qname: &str, qtype: u16, payload: Option<u16>) -> Vec<u8> {
    let mut m = id.to_be_bytes().to_vec();
    m.extend_from_slice(&[
        0,
        0,
        0,
        1,
        0,
        0,
        0,
        0,
        0,
        if payload.is_some() { 1 } else { 0 },
    ]);
    m.extend_from_slice(name(qname).wire());
    m.extend_from_slice(&qtype.to_be_bytes());
    m.extend_from_slice(&[0, 1]);
    if let Some(p) = payload {
        m.push(0);
        m.extend_from_slice(&41u16.to_be_bytes());
        m.extend_from_slice(&p.to_be_bytes());
        m.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
    }
    m
}

/// A decoded reply: header fields and the records of each section as
/// (owner, type, ttl, rdata) with names in RDATA left as sent.
#[derive(Debug)]
struct Reply {
    id: u16,
    flags: u16,
    questions: u16,
    answer: Vec<(String, u16, u32, Vec<u8>)>,
    authority: Vec<(String, u16, u32, Vec<u8>)>,
    additional: Vec<(String, u16, u32, Vec<u8>)>,
}

impl Reply {
    fn rcode(&self) -> u16 {
        self.flags & 0xf
    }
    fn aa(&self) -> bool {
        self.flags & 0x0400 != 0
    }
    fn tc(&self) -> bool {
        self.flags & 0x0200 != 0
    }
    fn opt(&self) -> Option<&(String, u16, u32, Vec<u8>)> {
        self.additional.iter().find(|r| r.1 == 41)
    }
}

fn read_name(m: &[u8], mut at: usize) -> (String, usize) {
    let mut out = String::new();
    let mut end = None;
    loop {
        let tag = m[at] as usize;
        if tag >= 0xc0 {
            if end.is_none() {
                end = Some(at + 2);
            }
            at = ((tag & 0x3f) << 8) | m[at + 1] as usize;
            continue;
        }
        if tag == 0 {
            if out.is_empty() {
                out.push('.');
            }
            return (out, end.unwrap_or(at + 1));
        }
        out.push_str(std::str::from_utf8(&m[at + 1..at + 1 + tag]).unwrap());
        out.push('.');
        at += tag + 1;
    }
}

fn decode(m: &[u8]) -> Reply {
    hickory_proto::op::Message::from_vec(m).expect("hickory-proto decodes the reply");
    let be16 = |at: usize| u16::from_be_bytes([m[at], m[at + 1]]);
    let counts = [be16(4), be16(6), be16(8), be16(10)];
    let mut at = 12;
    for _ in 0..counts[0] {
        at = read_name(m, at).1 + 4;
    }
    let mut sections = vec![Vec::new(), Vec::new(), Vec::new()];
    for (s, count) in counts[1..].iter().enumerate() {
        for _ in 0..*count {
            let (owner, next) = read_name(m, at);
            let kind = be16(next);
            let ttl = u32::from_be_bytes([m[next + 4], m[next + 5], m[next + 6], m[next + 7]]);
            let len = be16(next + 8) as usize;
            let data = m[next + 10..next + 10 + len].to_vec();
            sections[s].push((owner, kind, ttl, data));
            at = next + 10 + len;
        }
    }
    assert_eq!(at, m.len(), "nothing after the last record");
    let additional = sections.pop().unwrap();
    let authority = sections.pop().unwrap();
    let answer = sections.pop().unwrap();
    Reply {
        id: be16(0),
        flags: be16(2),
        questions: counts[0],
        answer,
        authority,
        additional,
    }
}

fn ask(s: &mut Server<Owned>, on: Transport, q: &[u8]) -> Reply {
    let mut out = vec![0; 65535];
    match s.answer(on, q, &mut out, Ask::Never) {
        Outcome::Reply { length } => decode(&out[..length]),
        other => panic!("no reply: {other:?}"),
    }
}

fn udp(s: &mut Server<Owned>, qname: &str, qtype: u16) -> Reply {
    ask(s, Transport::Udp, &query(7, qname, qtype, Some(1232)))
}

#[test]
fn the_answer_reports_the_original_question_even_without_a_reply() {
    let mut s = server();
    example(&mut s);
    let mut out = [0; 512];
    for (asked, kind, class, ask, room) in [
        ("Alias.eXample.", AAAA, 1, Ask::Never, 512),
        ("www.example.", A, 1, Ask::Never, 0),
        ("new.example.", A, 1, Ask::Missing, 512),
        ("version.bind.", TXT, 3, Ask::Never, 512),
        (".", NS, 1, Ask::Never, 512),
    ] {
        let mut q = query(7, asked, kind, None);
        *q.last_mut().unwrap() = class;
        for on in [Transport::Tcp, Transport::Udp] {
            let mut expected = out;
            let usual = s.answer(on, &q, &mut expected[..room], ask);
            let (answer, question) = s.answer_and_question(on, &q, &mut out[..room], ask);
            assert_eq!(answer, usual);
            assert_eq!(out, expected);
            if room == 0 {
                assert!(matches!(answer, Outcome::NoRoom { .. }));
            } else if ask == Ask::Missing {
                assert!(matches!(answer, Outcome::Missing(_)));
            }
            let question = question.unwrap();
            assert_eq!(question.name.wire(), name(asked).wire());
            assert_eq!((question.qtype, question.qclass), (kind, class as u16));
        }
    }
}

#[test]
fn a_bad_query_never_reports_an_old_question() {
    let mut s = server();
    example(&mut s);
    let mut out = [0; 512];
    let q = query(9, "example.", NS, Some(1232));
    let mut reply = q.clone();
    reply[2] = 0x80;
    let mut unsupported = q.clone();
    unsupported[2] = 0x08;
    let mut multiple = query(8, "www.example.", A, None);
    multiple[5] = 2;
    multiple.extend_from_slice(&multiple.clone()[12..]);
    for bad in [
        &q[..3],
        &q[..q.len() - 1],
        &reply,
        &unsupported,
        &multiple,
        &[0; 12],
    ] {
        let mut call =
            |bytes: &[u8]| s.answer_and_question(Transport::Udp, bytes, &mut out, Ask::Never);
        assert!(call(&q).1.is_some());
        assert!(call(bad).1.is_none());
    }
}

#[test]
fn answers_with_authority() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "WWW.Example.", A);
    assert_eq!(r.id, 7);
    assert_eq!(r.rcode(), 0);
    assert!(r.aa());
    assert_eq!(r.flags & 0x8000, 0x8000);
    assert_eq!(r.questions, 1);
    assert_eq!(r.answer.len(), 2);
    assert!(
        r.answer
            .iter()
            .all(|a| a.0 == "www.example." && a.1 == A && a.2 == 600)
    );
    assert!(r.authority.is_empty());
    assert!(r.opt().is_some());
}

#[test]
fn cname_chain_is_followed() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "alias.example.", A);
    assert_eq!(r.rcode(), 0);
    assert!(r.aa());
    assert_eq!(r.answer[0].1, CNAME);
    assert_eq!(r.answer.iter().filter(|a| a.1 == A).count(), 2);
    let r = udp(&mut s, "alias.example.", CNAME);
    assert_eq!(r.answer.len(), 1);
    assert_eq!(r.answer[0].1, CNAME);
}

/// RFC 1034 section 3.6.2: "CNAME chains should be followed and CNAME
/// loops signalled as an error". The loop's records are answered, with
/// SERVFAIL (RFC 1035 section 4.1.1), as BIND does (difftest dns-server:
/// loop1.example. CNAME loop2.example., loop2.example. CNAME loop1.example.).
#[test]
fn cname_loop_is_a_server_failure() {
    let mut s = server();
    example(&mut s);
    for qname in ["loop1.example.", "loop2.example."] {
        for qtype in [A, NS, MX, TXT, AAAA] {
            let r = udp(&mut s, qname, qtype);
            assert_eq!(r.rcode(), 2, "{qname} {qtype}: SERVFAIL");
            assert!(r.aa());
            assert_eq!(r.answer.len(), 2);
            assert!(r.answer.iter().all(|a| a.1 == CNAME));
        }
        // QTYPE CNAME and `*` do not follow the CNAME: no loop is met.
        for qtype in [CNAME, 255] {
            let r = udp(&mut s, qname, qtype);
            assert_eq!(r.rcode(), 0, "{qname} {qtype}: NOERROR");
            assert_eq!(r.answer.len(), 1);
        }
    }
}

/// A loop of two aliases, where a reply has room for one record: SERVFAIL
/// too, with no record that shows the loop.
#[test]
fn a_loop_longer_than_the_reply_is_a_server_failure() {
    let mut s = Server::builder(Limits {
        reply_records: 1,
        ..LIMITS
    })
    .build()
    .unwrap();
    example(&mut s);
    for on in [Transport::Udp, Transport::Tcp] {
        let r = ask(&mut s, on, &query(7, "loop1.example.", A, None));
        assert_eq!(r.rcode(), 2, "SERVFAIL");
        assert!(r.answer.is_empty() && r.authority.is_empty());
    }
}

/// A DNAME loop (difftest dns-server: dloop1.example. DNAME dloop2.example.,
/// dloop2.example. DNAME dloop1.example.) makes a CNAME loop of synthesized
/// CNAMEs (RFC 6672 section 3.2): SERVFAIL, as for any CNAME loop (RFC 1034
/// section 3.6.2), with the DNAMEs and the CNAMEs answered.
#[test]
fn dname_loop_is_a_server_failure() {
    let mut s = server();
    let z = example(&mut s);
    let d1 = name("dloop1.example.");
    let d2 = name("dloop2.example.");
    s.add_record(z, &rec(&d1, DNAME, 600, d2.wire()))
        .expect("dloop1");
    s.add_record(z, &rec(&d2, DNAME, 600, d1.wire()))
        .expect("dloop2");
    for qname in ["x.dloop1.example.", "nx.dloop2.example."] {
        let r = udp(&mut s, qname, A);
        assert_eq!(r.rcode(), 2, "{qname}: SERVFAIL");
        assert!(r.aa());
        assert_eq!(r.answer.len(), 4, "{qname}: {:?}", r.answer);
        assert_eq!(r.answer.iter().filter(|a| a.1 == DNAME).count(), 2);
        assert_eq!(r.answer.iter().filter(|a| a.1 == CNAME).count(), 2);
    }
    // The synthesized CNAME is not followed for QTYPE CNAME: no loop.
    let r = udp(&mut s, "x.dloop1.example.", CNAME);
    assert_eq!(r.rcode(), 0);
    assert_eq!(r.answer.len(), 2);
}

#[test]
fn nxdomain_carries_the_soa() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "nothing.example.", A);
    assert_eq!(r.rcode(), 3);
    assert!(r.aa());
    assert!(r.answer.is_empty());
    assert_eq!(r.authority.len(), 1);
    assert_eq!(r.authority[0].1, 6);
    // RFC 2308 section 3: the lesser of the SOA's TTL and MINIMUM.
    assert_eq!(r.authority[0].2, 300);
}

#[test]
fn nodata_and_empty_non_terminals() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "www.example.", MX);
    assert_eq!(r.rcode(), 0);
    assert!(r.answer.is_empty());
    assert_eq!(r.authority[0].1, 6);
    let r = udp(&mut s, "b.ent.example.", A);
    assert_eq!(r.rcode(), 0, "an empty non-terminal exists");
    assert_eq!(r.authority[0].1, 6);
}

#[test]
fn wildcard_gives_the_owner() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "anything.wild.example.", A);
    assert_eq!(r.rcode(), 0);
    assert_eq!(r.answer.len(), 1);
    assert_eq!(r.answer[0].0, "anything.wild.example.");
    assert_eq!(r.answer[0].3, vec![192, 0, 2, 99]);
    let r = udp(&mut s, "deep.anything.wild.example.", A);
    assert_eq!(r.answer[0].0, "deep.anything.wild.example.");
    let r = udp(&mut s, "anything.wild.example.", TXT);
    assert_eq!(r.rcode(), 0, "the wildcard exists: NODATA");
    assert!(r.answer.is_empty());
}

#[test]
fn dname_synthesizes_a_cname() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "x.d.example.", A);
    assert_eq!(r.rcode(), 0);
    assert_eq!(r.answer[0].1, DNAME);
    assert_eq!(r.answer[1].1, CNAME);
    assert_eq!(r.answer[1].0, "x.d.example.");
    assert_eq!(r.answer[1].3, name("x.target.example.").wire());
    assert_eq!(r.answer[1].2, 600);
    assert_eq!(r.answer[2].1, A);
    assert_eq!(r.answer[2].0, "x.target.example.");
    let r = udp(&mut s, "y.d.example.", A);
    assert_eq!(r.rcode(), 3, "the target does not exist");
    let long = format!(
        "{}.d.example.",
        [
            "a".repeat(63),
            "b".repeat(63),
            "c".repeat(63),
            "d".repeat(50)
        ]
        .join(".")
    );
    let r = udp(&mut s, &long, A);
    assert_eq!(r.rcode(), 6, "YXDOMAIN when the new name is too long");
    assert!(r.aa());
}

/// e.example. DNAME f.example., and f.example. DNAME a 254-octet name, so
/// x.f.example.'s substitution is 256 octets.
fn two_dnames(s: &mut Server<Owned>) {
    let z = example(s);
    let long = name(&format!(
        "{}.{}.{}.{}.example.",
        "a".repeat(63),
        "b".repeat(63),
        "c".repeat(63),
        "d".repeat(52)
    ));
    assert_eq!(long.wire().len(), 254);
    let e = name("e.example.");
    s.add_record(z, &rec(&e, DNAME, 600, name("f.example.").wire()))
        .expect("e DNAME");
    let f = name("f.example.");
    s.add_record(z, &rec(&f, DNAME, 600, long.wire()))
        .expect("f DNAME");
}

/// RFC 1034 section 4.3.2 step 3a follows a CNAME only when the QTYPE is
/// not CNAME, and a DNAME's synthesized CNAME (RFC 6672 section 3.2) is a
/// CNAME like any other: for QTYPE CNAME or `*` the answer is the DNAME
/// and the synthesized CNAME, and the lookup stops there, so the second
/// DNAME's over-long substitution is never made.
#[test]
fn a_synthesized_cname_is_not_followed_for_qtype_cname_or_any() {
    let mut s = server();
    two_dnames(&mut s);
    for qtype in [CNAME, 255] {
        let r = udp(&mut s, "x.e.example.", qtype);
        assert_eq!(r.rcode(), 0, "QTYPE {qtype}: NOERROR, not YXDOMAIN");
        assert!(r.aa());
        assert_eq!(r.answer.len(), 2, "QTYPE {qtype}: {:?}", r.answer);
        assert_eq!(r.answer[0].0, "e.example.");
        assert_eq!(r.answer[0].1, DNAME);
        assert_eq!(r.answer[1].0, "x.e.example.");
        assert_eq!(r.answer[1].1, CNAME);
        assert_eq!(r.answer[1].3, name("x.f.example.").wire());
    }
}

/// For any other QTYPE the synthesized CNAME is followed: x.e.example. A
/// reaches x.f.example., whose substitution is too long (RFC 6672 section
/// 2.2): YXDOMAIN with both DNAMEs and the first synthesized CNAME.
#[test]
fn a_synthesized_cname_is_followed_for_other_qtypes() {
    let mut s = server();
    two_dnames(&mut s);
    let r = udp(&mut s, "x.e.example.", A);
    assert_eq!(r.rcode(), 6, "YXDOMAIN at the second DNAME");
    assert!(r.aa());
    let kinds: Vec<_> = r.answer.iter().map(|a| (a.0.as_str(), a.1)).collect();
    assert_eq!(
        kinds,
        [
            ("e.example.", DNAME),
            ("x.e.example.", CNAME),
            ("f.example.", DNAME)
        ]
    );
    assert_eq!(r.answer[1].3, name("x.f.example.").wire());
}

#[test]
fn referral_has_glue() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "host.sub.example.", A);
    assert_eq!(r.rcode(), 0);
    assert!(!r.aa());
    assert!(r.answer.is_empty());
    assert_eq!(r.authority.len(), 2);
    assert!(
        r.authority
            .iter()
            .all(|a| a.1 == NS && a.0 == "sub.example.")
    );
    let glue: Vec<_> = r.additional.iter().filter(|a| a.1 == A).collect();
    assert_eq!(glue.len(), 1);
    assert_eq!(glue[0].0, "ns.sub.example.");
}

#[test]
fn mx_gets_addresses() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "mail.example.", MX);
    assert_eq!(r.answer.len(), 1);
    let extra: Vec<_> = r.additional.iter().filter(|a| a.1 == A).collect();
    assert_eq!(extra.len(), 1);
    assert_eq!(extra[0].0, "mx.example.");
}

/// SRV records are of the class IN (RFC 2782). In another class the type 33
/// has no meaning, so its data has no name in it (RFC 3597 section 3).
#[test]
fn srv_gets_addresses_in_the_class_in_only() {
    for (class, addresses) in [(Class::IN, 1), (Class::CH, 0)] {
        let mut s = server();
        let (origin, host) = (name("example."), name("host.example."));
        let z = s
            .add_zone(&Zone {
                class,
                ..zone(&origin, &origin, 600, 300)
            })
            .unwrap();
        let mut data = vec![0, 0, 0, 0, 0, 53];
        data.extend_from_slice(host.wire());
        s.add_record(z, &rec(&origin, SRV, 600, &data)).unwrap();
        s.add_record(z, &rec(&host, A, 600, &[192, 0, 2, 7]))
            .unwrap();
        let mut q = query(1, "example.", SRV, None);
        *q.last_mut().unwrap() = class.0.to_be_bytes()[1];
        let r = ask(&mut s, Transport::Udp, &q);
        assert_eq!(r.answer.len(), 1);
        assert_eq!(r.additional.len(), addresses, "{class:?}");
    }
}

#[test]
fn outside_every_zone_is_refused() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "www.elsewhere.test.", A);
    assert_eq!(r.rcode(), 5);
    assert!(!r.aa());
}

#[test]
fn blocked_names_get_the_extended_error() {
    let mut s = server();
    let z = example(&mut s);
    s.block(&name("dns.google.")).expect("block");
    s.block(&name("evil.example.")).expect("block");
    for q in ["dns.google.", "x.dns.google.", "evil.example."] {
        let r = udp(&mut s, q, A);
        assert_eq!(r.rcode(), 3, "{q}");
        let opt = r.opt().expect("OPT");
        assert_eq!(opt.3, vec![0, 15, 0, 2, 0, 15], "{q}: EDE 15 Blocked");
    }
    // Without OPT, NXDOMAIN and no extended error.
    let r = ask(&mut s, Transport::Udp, &query(9, "dns.google.", A, None));
    assert_eq!(r.rcode(), 3);
    assert!(r.opt().is_none());
    // Below a wildcard, a DNAME or a cut the zone's own answer stands.
    for q in ["ads.wild.example.", "x.d.example.", "host.sub.example."] {
        s.block(&name(q)).expect(q);
        assert_eq!(udp(&mut s, q, A).rcode(), 0, "{q}");
    }
    // A block cannot hide data, and data cannot go under a block.
    assert_eq!(s.block(&name("www.example.")), Err(Refusal::Blocked));
    let o = name("a.evil.example.");
    assert_eq!(
        s.add_record(z, &rec(&o, A, 60, &[1, 2, 3, 4])),
        Err(Refusal::Blocked)
    );
}

#[test]
fn large_answer_is_truncated_over_udp_and_whole_over_tcp() {
    let mut s = server();
    let z = example(&mut s);
    let big = name("big.example.");
    for i in 0..40u8 {
        s.add_record(z, &rec(&big, A, 60, &[10, 0, 0, i])).unwrap();
    }
    let r = ask(&mut s, Transport::Udp, &query(3, "big.example.", A, None));
    assert!(r.tc());
    assert!(r.answer.is_empty());
    assert_eq!(r.questions, 1);
    let mut out = [0; 512];
    let q = query(3, "Big.example.", A, None);
    let (answer, asked) = s.answer_and_question(Transport::Udp, &q, &mut out, Ask::Never);
    let Outcome::Reply { length } = answer else {
        panic!("expected a truncated answer");
    };
    assert!(decode(&out[..length]).tc());
    assert_eq!(asked.unwrap().name.wire(), name("Big.example.").wire());
    let r = ask(
        &mut s,
        Transport::Udp,
        &query(3, "big.example.", A, Some(4096)),
    );
    assert!(!r.tc(), "the OPT payload size fits");
    assert_eq!(r.answer.len(), 40);
    let r = ask(&mut s, Transport::Tcp, &query(3, "big.example.", A, None));
    assert!(!r.tc());
    assert_eq!(r.answer.len(), 40);
}

#[test]
fn errors() {
    let mut s = server();
    example(&mut s);
    // Two OPT records: FORMERR with OPT (RFC 6891 section 6.1.1).
    let mut q = query(5, "www.example.", A, Some(1232));
    q[11] = 2;
    q.extend_from_slice(&[0, 0, 41, 4, 0xd0, 0, 0, 0, 0, 0, 0]);
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 1);
    assert!(r.opt().is_some());
    assert_eq!(r.id, 5);
    // Two questions: FORMERR (RFC 9619 section 4).
    let mut q = query(6, "www.example.", A, None);
    q[5] = 2;
    q.extend(name("www.example.").wire());
    q.extend_from_slice(&[0, 1, 0, 1]);
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 1);
    // OPCODE 2 (STATUS): NOTIMP with no question.
    let mut q = query(8, "www.example.", A, None);
    q[2] = 2 << 3;
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 4);
    assert_eq!(r.questions, 0);
    // EDNS VERSION 1: BADVERS, extended RCODE 1 in OPT.
    let mut q = query(10, "www.example.", A, Some(1232));
    let n = q.len();
    q[n - 5] = 1;
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 0);
    let opt = r.opt().unwrap();
    assert_eq!(opt.2 >> 24, 1);
    // A query with no question and an unsupported EDNS version gets
    // BADVERS. Multiple questions take the format-error path first.
    let mut q = 13u16.to_be_bytes().to_vec();
    q.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    q.extend_from_slice(&[0, 0, 41, 4, 0xd0, 0, 1, 0, 0, 0, 0]);
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 0);
    assert_eq!(r.questions, 0);
    let opt = r.opt().unwrap();
    assert_eq!(opt.2 >> 24, 1);
    // No question and EDNS VERSION 0: FORMERR, with OPT.
    let mut q = 14u16.to_be_bytes().to_vec();
    q.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    q.extend_from_slice(&[0, 0, 41, 4, 0xd0, 0, 0, 0, 0, 0, 0]);
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 1);
    assert_eq!(r.questions, 0);
    assert_eq!(r.opt().unwrap().2 >> 24, 0);
    // A response is not answered.
    let mut q = query(11, "www.example.", A, None);
    q[2] |= 0x80;
    let mut out = vec![0; 512];
    assert_eq!(
        s.answer(Transport::Udp, &q, &mut out, Ask::Never),
        Outcome::Dropped
    );
}

#[test]
fn missing_names_are_handed_over() {
    let mut s = server();
    let z = example(&mut s);
    let q = query(12, "new.example.", A, None);
    let mut out = vec![0; 512];
    let Outcome::Missing(missing) = s.answer(Transport::Udp, &q, &mut out, Ask::Missing) else {
        panic!("missing");
    };
    assert_eq!(missing, name("new.example."));
    s.add_record(z, &rec(&missing, A, 60, &[192, 0, 2, 9]))
        .unwrap();
    let r = ask(&mut s, Transport::Udp, &q);
    assert_eq!(r.rcode(), 0);
    assert_eq!(r.answer[0].3, vec![192, 0, 2, 9]);
}

#[test]
fn pipelined_tcp_queries() {
    let mut s = server();
    example(&mut s);
    let mut stream = Vec::new();
    for (id, q) in [(1, "www.example."), (2, "nothing.example.")] {
        let m = query(id, q, A, None);
        stream.extend_from_slice(&(m.len() as u16).to_be_bytes());
        stream.extend(m);
    }
    stream.extend_from_slice(&[0, 30, 1]);
    let mut out = vec![0; 4096];
    let mut buffer = vec![0; 65535];
    let Served {
        consumed, written, ..
    } = serve(&mut s, &stream, &mut out, &mut buffer, Ask::Never);
    assert_eq!(consumed, stream.len() - 3, "the partial frame stays");
    let first = u16::from_be_bytes([out[0], out[1]]) as usize;
    let r1 = decode(&out[2..2 + first]);
    let second = u16::from_be_bytes([out[2 + first], out[3 + first]]) as usize;
    let r2 = decode(&out[4 + first..4 + first + second]);
    assert_eq!(written, 4 + first + second);
    assert_eq!((r1.id, r1.rcode()), (1, 0));
    assert_eq!((r2.id, r2.rcode()), (2, 3));
}

/// A client on TCP gets an answer whatever `buffer` holds: a reply longer
/// than it becomes a server failure, and the queries after it are answered.
#[test]
fn a_reply_longer_than_the_buffer_is_a_server_failure() {
    let mut s = server();
    let z = example(&mut s);
    let many = name("many.example.");
    for host in 0..60 {
        s.add_record(z, &rec(&many, A, 60, &[192, 0, 2, host]))
            .unwrap();
    }
    let mut stream = Vec::new();
    for (id, q) in [(1, "many.example."), (2, "www.example.")] {
        let m = query(id, q, A, Some(1232));
        stream.extend_from_slice(&(m.len() as u16).to_be_bytes());
        stream.extend(m);
    }
    let mut out = vec![0; 4096];
    let mut buffer = vec![0; 1232];
    let served = serve(&mut s, &stream, &mut out, &mut buffer, Ask::Never);
    assert_eq!(served.consumed, stream.len());
    let first = u16::from_be_bytes([out[0], out[1]]) as usize;
    let failure = decode(&out[2..2 + first]);
    assert_eq!((failure.id, failure.rcode(), failure.aa()), (1, 2, false));
    assert_eq!((failure.questions, failure.answer.len()), (1, 0));
    assert!(failure.opt().is_some());
    let answer = decode(&out[4 + first..served.written]);
    assert_eq!((answer.id, answer.rcode()), (2, 0));
}

/// A reply that `out` or `buffer` has no room for is told from a stream that
/// has no whole query yet, with the length it needs.
#[test]
fn a_full_out_is_not_a_wait_for_octets() {
    let mut s = server();
    example(&mut s);
    let m = query(1, "www.example.", A, None);
    let mut stream = (m.len() as u16).to_be_bytes().to_vec();
    stream.extend(m);
    let mut stopped = |stream: &[u8], out: usize, buffer: usize| {
        let (mut out, mut buffer) = (vec![0; out], vec![0; buffer]);
        serve(&mut s, stream, &mut out, &mut buffer, Ask::Never)
    };
    let waiting = stopped(&stream[..9], 512, 512);
    assert_eq!((waiting.consumed, waiting.stop), (0, Stop::Incomplete));
    let full = stopped(&stream, 20, 512);
    let Stop::OutFull { length } = full.stop else {
        panic!("a reply in 20 octets: {full:?}");
    };
    assert_eq!((full.consumed, full.written), (0, 0));
    assert_eq!(stopped(&stream, length - 1, 512).stop, full.stop);
    let whole = stopped(&stream, length, 512);
    assert_eq!((whole.consumed, whole.written), (stream.len(), length));
    let crowded = stopped(&stream, 512, 20);
    let Stop::BufferFull { length } = crowded.stop else {
        panic!("a server failure in 20 octets: {crowded:?}");
    };
    assert_eq!(crowded.consumed, 0);
    assert_eq!(stopped(&stream, 512, length).consumed, stream.len());
}

/// The server failure for the longest name fits in 282 octets.
#[test]
fn the_longest_server_failure_fits() {
    let mut s = server();
    let label = "a".repeat(63);
    let long = format!("{label}.{label}.{label}.{}.", "a".repeat(61));
    let z = s
        .add_zone(&zone(&name("."), &name("ns1.example."), 3600, 300))
        .unwrap();
    s.add_record(z, &rec(&name(&long), A, 60, &[192, 0, 2, 1]))
        .unwrap();
    let m = query(1, &long, A, Some(1232));
    let mut stream = (m.len() as u16).to_be_bytes().to_vec();
    stream.extend(m);
    let mut out = vec![0; 4096];
    let mut buffer = vec![0; 282];
    let served = serve(&mut s, &stream, &mut out, &mut buffer, Ask::Never);
    assert_eq!((served.consumed, served.written), (stream.len(), 284));
    assert_eq!(decode(&out[2..served.written]).rcode(), 2);
}

/// A truncated reply is the header, the question and an OPT record with no
/// options, so it is no longer than a query that can be read whole. TC is set
/// when something was left out, an extended error included (RFC 8914 section 3),
/// and only then (RFC 2181 section 9).
#[test]
fn a_truncated_reply_is_no_longer_than_its_query() {
    let mut s = server();
    example(&mut s);
    s.block(&name("dns.google.")).expect("block");
    let mut truncated = |q: &[u8]| {
        let mut out = [0; 600];
        let Outcome::Reply { length } = s.answer_truncated(q, &mut out, Ask::Never) else {
            panic!("no truncated reply");
        };
        (length, decode(&out[..length]))
    };
    for (qname, rcode, left_out) in [
        ("www.example.", 0, true),
        ("none.example.", 3, true),
        ("dns.google.", 3, true),
        ("a.test.", 5, false),
    ] {
        for payload in [None, Some(1232)] {
            let q = query(7, qname, A, payload);
            let (length, r) = truncated(&q);
            assert_eq!(length, q.len(), "{qname} {payload:?}");
            assert_eq!(r.rcode(), rcode, "{qname}");
            // Without OPT there is no extended error to leave out.
            let left_out = left_out && (qname != "dns.google." || payload.is_some());
            assert_eq!(r.tc(), left_out, "{qname} {payload:?}");
        }
    }
}

/// A query that was cut short gets a truncated reply only if that is no longer
/// than what came. One that stops inside its OPT record has less of that record
/// than the reply would have, and gets nothing.
#[test]
fn a_truncated_reply_is_no_longer_than_a_broken_query() {
    let mut s = server();
    example(&mut s);
    for opcode in [0, 2] {
        for payload in [None, Some(1232)] {
            let mut q = query(7, "www.example.", A, payload);
            q[2] |= opcode << 3;
            for came in 0..q.len() {
                match s.answer_truncated(&q[..came], &mut [0; 600], Ask::Never) {
                    Outcome::Dropped => {}
                    Outcome::Reply { length } => {
                        assert!(length <= came, "{length} octets for {came}")
                    }
                    other => panic!("{other:?} for {came} octets"),
                }
            }
        }
    }
}

/// A buffer too small says how many octets are enough, and that many are.
#[test]
fn a_small_buffer_is_told_the_length_it_needs() {
    let mut s = server();
    example(&mut s);
    let q = query(1, "www.example.", A, None);
    for on in [Transport::Udp, Transport::Tcp] {
        let Outcome::NoRoom { length } = s.answer(on, &q, &mut [0; 20], Ask::Never) else {
            panic!("no room in 20 octets");
        };
        assert_eq!(
            s.answer(on, &q, &mut vec![0; length - 1], Ask::Never),
            Outcome::NoRoom { length }
        );
        assert_eq!(
            s.answer(on, &q, &mut vec![0; length], Ask::Never),
            Outcome::Reply { length }
        );
        if on == Transport::Udp {
            let mut out = vec![0; length - 1];
            let Outcome::Reply { length: cut } = s.answer_truncated(&q, &mut out, Ask::Never)
            else {
                panic!("no room for a truncated reply");
            };
            assert!(decode(&out[..cut]).tc());
        }
    }
    // A missing name needs no buffer.
    let q = query(2, "new.example.", A, None);
    assert_eq!(
        s.answer(Transport::Udp, &q, &mut [], Ask::Missing),
        Outcome::Missing(name("new.example."))
    );
}

#[test]
fn zone_rules_are_kept() {
    let mut s = server();
    let z = example(&mut s);
    let www = name("www.example.");
    let alias = name("alias.example.");
    // CNAME exclusivity (RFC 2181 section 10.1).
    assert_eq!(
        s.add_record(z, &rec(&www, CNAME, 600, name("x.example.").wire())),
        Err(Refusal::Conflict)
    );
    assert_eq!(
        s.add_record(z, &rec(&alias, A, 600, &[1, 1, 1, 1])),
        Err(Refusal::Conflict)
    );
    // Uniform TTLs (RFC 2181 section 5.2).
    assert_eq!(
        s.add_record(z, &rec(&www, A, 601, &[1, 1, 1, 1])),
        Err(Refusal::Ttl)
    );
    // Nothing below a DNAME (RFC 6672 section 2.4).
    let under = name("q.d.example.");
    assert_eq!(
        s.add_record(z, &rec(&under, A, 600, &[1, 1, 1, 1])),
        Err(Refusal::Conflict)
    );
    // Outside the zone.
    let other = name("www.other.test.");
    assert_eq!(
        s.add_record(z, &rec(&other, A, 600, &[1, 1, 1, 1])),
        Err(Refusal::Outside)
    );
    // RDATA of the wrong length for A.
    assert_eq!(
        s.add_record(z, &rec(&www, A, 600, &[1, 1, 1])),
        Err(Refusal::Data)
    );
    // A record held already is not added twice.
    let before = s.records();
    s.add_record(z, &rec(&www, A, 600, &[192, 0, 2, 80]))
        .unwrap();
    assert_eq!(s.records(), before);
}

/// "It is meaningless for two records to ever have label, class, type and
/// data all equal - servers should suppress such duplicates if encountered"
/// (RFC 2181 section 5). So the types that a name has one record of are taken
/// twice too, and held once.
#[test]
fn the_same_record_is_taken_again_for_every_type() {
    let mut s = server();
    let origin = name("example.");
    let z = s.add_zone(&zone(&origin, &origin, 600, 300)).unwrap();
    let owner = name("x.example.");
    let nxt = [origin.wire(), &[0x40, 0, 0, 2]].concat();
    for (owner, kind, data) in [
        (&name("alias.example."), CNAME, owner.wire()),
        (&name("d.example."), DNAME, owner.wire()),
        (&owner, NXT, &nxt[..]),
    ] {
        assert_eq!(s.add_record(z, &rec(owner, kind, 600, data)), Ok(()));
        let held = s.records();
        assert_eq!(s.add_record(z, &rec(owner, kind, 600, data)), Ok(()));
        assert_eq!(s.records(), held, "TYPE {kind}");
        assert_eq!(
            s.add_record(z, &rec(owner, kind, 601, data)),
            Err(Refusal::Ttl),
            "TYPE {kind}"
        );
    }
}

/// The classes from 256 on may be assigned to data, and 65,280 to 65,534 are
/// for private use. Only 0 and 65,535 are reserved, and 254 and 255 are NONE
/// and ANY (RFC 6895 section 3.2).
#[test]
fn a_zone_has_any_class_of_data() {
    let origin = name("example.");
    for class in [1, 253, 256, 65_280, 65_534] {
        let mut s = server();
        let mut z = zone(&origin, &origin, 600, 300);
        z.class = Class(class);
        let z = s.add_zone(&z).expect("the zone");
        s.add_record(z, &rec(&name("t.example."), TXT, 600, b"\x01x"))
            .expect("the record");
        let mut q = query(7, "t.example.", TXT, None);
        let end = q.len();
        q[end - 2..].copy_from_slice(&class.to_be_bytes());
        let reply = ask(&mut s, Transport::Udp, &q);
        assert_eq!((reply.rcode(), reply.answer.len()), (0, 1), "CLASS {class}");
    }
    for class in [0, 254, 255, 65_535] {
        let mut z = zone(&origin, &origin, 600, 300);
        z.class = Class(class);
        assert_eq!(server().add_zone(&z), Err(Refusal::Data), "CLASS {class}");
    }
}

/// CLASS CH, where an A record is not an Internet address and may be long.
const CHAOS: Class = Class(3);

/// The header of the reply over TCP to a query of CLASS CH.
fn chaos_header(s: &mut Server<Owned>, qname: &str, qtype: u16) -> [u8; 12] {
    let mut q = query(7, qname, qtype, None);
    let end = q.len();
    q[end - 2..].copy_from_slice(&CHAOS.0.to_be_bytes());
    let mut out = vec![0; 65_535];
    let done = s.answer(Transport::Tcp, &q, &mut out, Ask::Never);
    assert!(matches!(done, Outcome::Reply { .. }), "{done:?}");
    out[..12].try_into().unwrap()
}

/// A wildcard's record can come twice in one reply: with the name that was
/// asked for as its owner, and as the address that a record of the wildcard
/// asks for with it. A reply with few enough records has room for both copies,
/// however long the record is.
#[test]
fn a_wildcard_record_that_comes_twice_has_room() {
    let limits = Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: 4096,
        reply_records: 4,
    };
    let mut s = Server::builder(limits).build().unwrap();
    let (origin, star) = (name("example."), name("*.example."));
    let mut z = zone(&origin, &origin, 600, 300);
    z.class = CHAOS;
    let z = s.add_zone(&z).unwrap();
    s.add_record(z, &rec(&star, A, 60, &[7; 3500])).unwrap();
    s.add_record(z, &rec(&star, MX, 60, &mx(5, "*.example.")))
        .unwrap();
    let header = chaos_header(&mut s, "q.example.", 255);
    // NOERROR, one question, two answers and one additional record.
    assert_eq!(header[3] & 0x0f, 0);
    assert_eq!(header[4..], [0, 1, 0, 2, 0, 0, 0, 1]);
}

/// The glue of a referral has room when the zone takes all the octets that
/// the server has and the reply has as many records as it may.
#[test]
fn long_glue_has_room() {
    let limits = Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: 7171,
        reply_records: 4,
    };
    let mut s = Server::builder(limits).build().unwrap();
    let (origin, cut) = (name("example."), name("child.example."));
    let mut z = zone(&origin, &origin, 600, 300);
    z.class = CHAOS;
    let z = s.add_zone(&z).unwrap();
    for host in ["ns1.child.example.", "ns2.child.example."] {
        let host = name(host);
        s.add_record(z, &rec(&cut, NS, 60, host.wire())).unwrap();
        s.add_record(z, &rec(&host, A, 60, &[7; 3500])).unwrap();
    }
    let header = chaos_header(&mut s, "www.child.example.", A);
    // NOERROR without TC, one question, two NS records and their two addresses.
    assert_eq!((header[2] & 0x02, header[3] & 0x0f), (0, 0));
    assert_eq!(header[4..], [0, 1, 0, 0, 0, 2, 0, 2]);
}

/// The same in CLASS IN: the wildcard's addresses come twice, beside about as
/// much text as a message holds, with names of the greatest length and as many
/// records as the reply may have.
#[test]
fn internet_addresses_that_come_twice_have_room() {
    let label = "a".repeat(63);
    let apex = format!("{label}.{label}.{label}.");
    let (origin, star) = (name(&apex), name(&format!("*.{apex}")));
    let text = [255; 256].repeat(246);
    let limits = Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: text.len() + 1982,
        reply_records: 6,
    };
    let mut s = Server::builder(limits).build().unwrap();
    let z = s.add_zone(&zone(&origin, &origin, 600, 300)).unwrap();
    for (kind, data) in [
        (A, &[192, 0, 2, 1][..]),
        (AAAA, &[1; 16]),
        (MX, &[&[0, 5], star.wire()].concat()),
        (TXT, &text),
    ] {
        s.add_record(z, &rec(&star, kind, 60, data)).unwrap();
    }
    let qname = format!("{}.{apex}", "q".repeat(61));
    let r = ask(&mut s, Transport::Tcp, &query(7, &qname, 255, None));
    assert_eq!((r.rcode(), r.tc()), (0, false));
    assert_eq!((r.answer.len(), r.additional.len()), (4, 2));
}

/// The NXT records on the two sides of a cut are two RRsets (RFC 2181 section
/// 5.3.2), so they may have two TTLs. Another TTL is no reason to refuse one.
/// The parent zone refuses it because the name is the child's.
#[test]
fn a_nxt_record_of_the_child_is_outside_the_parent_with_any_ttl() {
    let mut s = server();
    let (parent, child) = (name("example."), name("c.example."));
    let p = s.add_zone(&zone(&parent, &parent, 600, 300)).unwrap();
    s.add_record(p, &rec(&child, NS, 600, child.wire()))
        .unwrap();
    let c = s.add_zone(&zone(&child, &child, 600, 300)).unwrap();
    let nxt = |next: &Name| [next.wire(), &[0x40, 0, 0, 2]].concat();
    s.add_record(c, &rec(&child, NXT, 600, &nxt(&parent)))
        .unwrap();
    for ttl in [600, 601] {
        assert_eq!(
            s.add_record(p, &rec(&child, NXT, ttl, &nxt(&child))),
            Err(Refusal::Outside),
            "TTL {ttl}"
        );
    }
}

/// RFC 6672 section 2.3: "DNAME RRs MUST NOT appear at the same owner name
/// as an NS RR unless the owner name is the zone apex".
#[test]
fn a_dname_and_an_ns_record_share_only_the_origin() {
    let (origin, cut) = (name("example."), name("d.example."));
    let (ns, target) = (name("ns.other."), name("target.test."));
    for (first, second) in [((NS, &ns), (DNAME, &target)), ((DNAME, &target), (NS, &ns))] {
        let mut s = server();
        let z = s.add_zone(&zone(&origin, &ns, 600, 60)).expect("the zone");
        s.add_record(z, &rec(&cut, first.0, 600, first.1.wire()))
            .expect("the first record");
        let before = s.records();
        assert_eq!(
            s.add_record(z, &rec(&cut, second.0, 600, second.1.wire())),
            Err(Refusal::Conflict)
        );
        assert_eq!(s.records(), before);
    }
    let mut s = server();
    let z = s.add_zone(&zone(&origin, &ns, 600, 60)).expect("the zone");
    s.add_record(z, &rec(&origin, DNAME, 600, target.wire()))
        .expect("a DNAME at the origin");
    s.add_record(z, &rec(&origin, NS, 600, name("ns2.other.").wire()))
        .expect("an NS record beside it");
}

#[test]
fn child_zone_shares_the_cut() {
    let mut s = server();
    example(&mut s);
    let origin = name("sub.example.");
    // The child's apex NS RRSet is the parent's cut.
    let child = s
        .add_zone(&zone(&origin, &name("ns.sub.example."), 3600, 60))
        .expect_err("the parent holds glue below the cut");
    assert_eq!(child, Refusal::Outside);
    let mut s = server();
    let z = {
        let origin = name("example.");
        s.add_zone(&zone(&origin, &name("ns1.example."), 3600, 300))
            .unwrap()
    };
    s.add_record(z, &rec(&origin, NS, 3600, name("ns.sub.example.").wire()))
        .unwrap();
    let c = s
        .add_zone(&zone(&origin, &name("ns2.sub.example."), 3600, 60))
        .unwrap();
    let host = name("host.sub.example.");
    s.add_record(c, &rec(&host, A, 60, &[192, 0, 2, 11]))
        .unwrap();
    assert_eq!(
        s.add_record(z, &rec(&host, A, 60, &[192, 0, 2, 12])),
        Err(Refusal::Outside)
    );
    let r = udp(&mut s, "host.sub.example.", A);
    assert!(r.aa());
    assert_eq!(r.answer.len(), 1);
    let r = udp(&mut s, "sub.example.", NS);
    assert!(r.aa());
    assert_eq!(
        r.answer.len(),
        2,
        "the cut's NS and the apex NS are one RRSet"
    );
}

/// The parent is authoritative for the DS RRset at its cut (RFC 4034
/// section 5, RFC 4035 section 3.1.4.1), so the child zone is accepted
/// whichever is loaded first: the parent with its cut's NS and DS records,
/// then the child, answers a DS query at the child's apex as the other
/// order does.
#[test]
fn child_zone_after_the_parents_ds() {
    let parent = name("example.");
    let origin = name("sub.example.");
    let mut replies = Vec::new();
    for ds_first in [true, false] {
        let mut s = server();
        let z = s
            .add_zone(&zone(&parent, &name("ns1.example."), 3600, 300))
            .unwrap();
        s.add_record(z, &rec(&origin, NS, 3600, name("ns.sub.example.").wire()))
            .unwrap();
        if ds_first {
            s.add_record(z, &rec(&origin, DS, 3600, &DS_DATA))
                .expect("DS at the cut");
        }
        let c = s
            .add_zone(&zone(&origin, &name("ns.sub.example."), 3600, 60))
            .expect("the child, with the parent's DS at its apex");
        if !ds_first {
            s.add_record(z, &rec(&origin, DS, 3600, &DS_DATA))
                .expect("DS at the cut");
        }
        s.add_record(c, &rec(&name("host.sub.example."), A, 60, &[192, 0, 2, 11]))
            .unwrap();
        let r = udp(&mut s, "sub.example.", DS);
        assert_eq!(r.rcode(), 0);
        assert!(r.aa());
        assert_eq!(r.answer.len(), 1);
        assert_eq!(r.answer[0].1, DS);
        let host = udp(&mut s, "host.sub.example.", A);
        assert!(host.aa());
        assert_eq!(host.answer.len(), 1);
        replies.push((r.flags, r.answer, r.authority, host.answer));
    }
    assert_eq!(replies[0], replies[1]);
}

/// A zone is added before or after its parent: a parent, a child and a
/// grandchild answer the same in each order. A zone added above others
/// delegates those directly inside it, with their apex NS records (RFC 1034
/// section 4.2.1).
#[test]
fn a_zone_is_added_before_or_after_its_parent() {
    let zones = ["example.", "sub.example.", "deep.sub.example."];
    let mut replies = Vec::new();
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let mut s = server();
        let mut index = [None; 3];
        for at in order {
            let ns = |of: usize| name(&format!("ns.{}", zones[of]));
            let origin = name(zones[at]);
            let z = s
                .add_zone(&zone(&origin, &ns(at), 3600, 300))
                .unwrap_or_else(|e| panic!("{order:?}, {}: {e:?}", zones[at]));
            index[at] = Some(z);
            s.add_record(z, &rec(&ns(at), A, 3600, &[192, 0, 2, 1]))
                .expect("address");
            // Each zone delegates the next one down.
            if at < 2 {
                s.add_record(z, &rec(&name(zones[at + 1]), NS, 3600, ns(at + 1).wire()))
                    .expect("cut");
            }
        }
        for (at, z) in index.into_iter().enumerate().take(2) {
            let child = name(zones[at + 1]);
            s.add_record(z.expect("added"), &rec(&child, DS, 3600, &DS_DATA))
                .expect("DS at the cut");
        }
        let mut got = Vec::new();
        for z in zones {
            for (q, kind) in [
                (z.to_owned(), NS),
                (z.to_owned(), DS),
                (format!("no.{z}"), A),
            ] {
                let r = udp(&mut s, &q, kind);
                got.push((r.flags, r.answer, r.authority));
            }
        }
        replies.push(got);
    }
    for r in &replies {
        assert_eq!(*r, replies[0]);
    }
}

/// A name's data is the property of its zone (RFC 2181 section 6): a zone
/// made between an outer zone and a cut that zone holds below it takes the
/// cut's NS records, whether or not the zone below is held. A zone refused
/// for its NS record takes nothing.
#[test]
fn a_zone_takes_the_cuts_below_it_from_its_parent() {
    let (parent, middle, below) = (
        name("example."),
        name("sub.example."),
        name("deep.sub.example."),
    );
    let ns = [name("a.ns."), name("b.ns.")];
    for held in [false, true] {
        let mut s = server();
        let add = |s: &mut Server<Owned>, origin: &Name, name_server_ttl_s| {
            s.add_zone(&Zone {
                name_server_ttl_s,
                ..zone(origin, &ns[0], 3600, 300)
            })
        };
        let outer = add(&mut s, &parent, 3600).expect("the parent");
        for data in &ns {
            s.add_record(outer, &rec(&below, NS, 3600, data.wire()))
                .expect("a cut of the parent");
        }
        if held {
            add(&mut s, &below, 3600).expect("the zone below");
        }
        s.add_record(outer, &rec(&middle, NS, 3600, ns[0].wire()))
            .expect("the cut above it");

        // Refused (RFC 2181 section 5.2: one TTL): the parent keeps its cut.
        assert_eq!(add(&mut s, &middle, 60), Err(Refusal::Ttl));
        assert_eq!(
            s.add_record(outer, &rec(&below, NS, 3600, ns[0].wire())),
            Ok(())
        );

        let inner = add(&mut s, &middle, 3600).expect("the zone between");
        // The cut is the new zone's: it takes the DS record there (RFC 4034
        // section 5), and the parent takes nothing.
        s.add_record(inner, &rec(&below, DS, 3600, &DS_DATA))
            .expect("DS at the cut");
        assert_eq!(
            s.add_record(outer, &rec(&below, NS, 3600, ns[0].wire())),
            Err(Refusal::Outside)
        );
        let r = udp(&mut s, "deep.sub.example.", NS);
        let sent = if held { &r.answer } else { &r.authority };
        assert_eq!(sent.iter().filter(|r| r.1 == NS).count(), 2);
    }
}

/// A zone added above others delegates only the zones directly inside it:
/// a DS record (RFC 4034 section 5: only at a cut) is taken there and not at
/// a zone further down. Without room for those NS records it is refused.
#[test]
fn a_parent_delegates_the_zones_directly_inside() {
    let add = |s: &mut Server<Owned>, origin: &str| {
        s.add_zone(&zone(&name(origin), &name("ns.elsewhere."), 3600, 300))
    };
    let mut s = server();
    for inner in ["b.sub.example.", "sub.example.", "other.example."] {
        add(&mut s, inner).expect(inner);
    }
    let z = add(&mut s, "example.").expect("the parent");
    for (at, taken) in [
        ("sub.example.", Ok(())),
        ("other.example.", Ok(())),
        ("b.sub.example.", Err(Refusal::Outside)),
    ] {
        assert_eq!(s.add_record(z, &rec(&name(at), DS, 3600, &DS_DATA)), taken);
    }

    let mut s = server();
    let inner = add(&mut s, "sub.example.").expect("the child");
    // 256 records in all: two are held, and the parent needs four.
    for i in 0..251u8 {
        s.add_record(
            inner,
            &rec(&name("host.sub.example."), A, 60, &[192, 0, 2, i]),
        )
        .expect("address");
    }
    assert_eq!(add(&mut s, "example."), Err(Refusal::NoRoom));
}

/// RFC 1035 section 4.2.1, RFC 2181 section 6.1: a zone is added with its
/// apex NS RRSet and its SOA record.
#[test]
fn a_zone_is_added_with_its_apex_ns() {
    let mut s = server();
    s.add_zone(&zone(&name("example."), &name("ns1.example."), 3600, 300))
        .unwrap();
    assert_eq!((s.zones(), s.records()), (1, 2));
    for kind in [NS, SOA] {
        let r = udp(&mut s, "example.", kind);
        assert!(r.aa());
        assert_eq!(r.answer.len(), 1);
        assert_eq!((r.answer[0].1, r.answer[0].2), (kind, 3600));
    }
}

/// RFC 4034 section 5: "The DS RR appears only on the upper (parental)
/// side of a delegation". A zone holds DS records only at its cuts: not
/// at its apex, not at a name with no NS records, not below a cut, and no
/// NS record later puts a held DS below a cut.
#[test]
fn ds_records_are_only_at_cuts() {
    let mut s = server();
    let origin = name("example.");
    let z = s
        .add_zone(&zone(&origin, &name("ns1.example."), 3600, 300))
        .expect("zone");
    let www = name("www.example.");
    assert_eq!(
        s.add_record(z, &rec(&origin, DS, 3600, &DS_DATA)),
        Err(Refusal::Outside),
        "DS at the zone's own apex"
    );
    assert_eq!(
        s.add_record(z, &rec(&www, DS, 3600, &DS_DATA)),
        Err(Refusal::Outside),
        "DS where there is no cut"
    );
    let cut = name("b.a.example.");
    s.add_record(z, &rec(&cut, NS, 3600, name("ns.elsewhere.test.").wire()))
        .expect("the cut");
    let under = name("x.b.a.example.");
    assert_eq!(
        s.add_record(z, &rec(&under, DS, 3600, &DS_DATA)),
        Err(Refusal::Outside),
        "DS below a cut"
    );
    s.add_record(z, &rec(&cut, DS, 3600, &DS_DATA))
        .expect("DS at the cut");
    let above = name("a.example.");
    assert_eq!(
        s.add_record(z, &rec(&above, NS, 3600, name("ns.elsewhere.test.").wire())),
        Err(Refusal::Conflict),
        "an NS record above the cut would put its DS below a cut"
    );
    s.add_record(z, &rec(&www, NS, 3600, name("ns.elsewhere.test.").wire()))
        .expect("an NS record beside the DS's cut");
    s.add_record(z, &rec(&origin, NS, 3600, name("ns2.example.").wire()))
        .expect("an apex NS record");
}

fn v4(a: [u8; 4], port: u16) -> Endpoint {
    Endpoint::new(Address::V4(a), port)
}

#[test]
fn udp_replies_go_back_from_an_own_address() {
    use fictionet_engine_dns::responder::udp::udp_reply;
    let held = [Address::V4([10, 0, 0, 2]), Address::V4([192, 0, 2, 1])];
    let client = v4([10, 0, 0, 1], 40000);
    // Sent to one of the server's addresses: the reply comes from it.
    let to = v4([192, 0, 2, 1], 53);
    let reply = udp_reply(to, client, &held).unwrap();
    assert_eq!(reply.local, to);
    assert_eq!(reply.remote, client);
    // Sent to the broadcast address: no reply (the server answers only on
    // its own addresses).
    let to = v4([10, 0, 0, 255], 5353);
    assert!(udp_reply(to, client, &held).is_none());
    // An IPv6 destination with no IPv6 address held: no reply.
    let to = v6([0xff; 16], 53);
    assert!(udp_reply(to, client, &held).is_none());
}

/// A wildcard that owns a CNAME and an RRSIG of up to the arena's size: an
/// RRSIG query is answered from the RRSIG, once, without following the
/// CNAME (RFC 1034 section 4.3.2 step 3a, RFC 4035 section 2.5), and a
/// query with OPT gets a reply with OPT (RFC 8906 section 1: "it should
/// respond to all DNS requests").
#[test]
fn a_query_with_opt_gets_a_reply_with_a_large_wildcard_rrsig() {
    const RRSIG: u16 = 46;
    let limits = Limits {
        zones: 1,
        records: 8,
        blocked: 1,
        octets: 4096,
        reply_records: 4,
    };
    for sig in 3000..3300 {
        let mut s = Server::builder(limits)
            .udp_payload_bytes(65000)
            .build()
            .unwrap();
        let origin = name("example.");
        let z = s
            .add_zone(&zone(&origin, &name("ns1.example."), 3600, 300))
            .expect("zone");
        let star = name("*.example.");
        s.add_record(z, &rec(&star, CNAME, 60, name("t.example.").wire()))
            .expect("wildcard CNAME");
        // RRSIG covering CNAME: type covered, algorithm, labels, original
        // TTL, expiration, inception, key tag, signer (the root), signature.
        let mut rrsig = vec![0, 5, 8, 2, 0, 0, 0, 60, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0];
        rrsig.resize(sig, 7);
        s.add_record(z, &rec(&star, RRSIG, 60, &rrsig))
            .expect("wildcard RRSIG");
        let q = query(9, "q.example.", RRSIG, Some(65000));
        let mut out = vec![0; 65535];
        match s.answer(Transport::Tcp, &q, &mut out, Ask::Never) {
            Outcome::Reply { length } => {
                let r = decode(&out[..length]);
                assert!(r.opt().is_some(), "signature of {sig} octets: OPT echoed");
                assert_eq!(r.rcode(), 0, "signature of {sig} octets: NOERROR");
                let kinds: Vec<u16> = r.answer.iter().map(|x| x.1).collect();
                assert_eq!(kinds, vec![RRSIG], "signature of {sig} octets: answer");
            }
            other => panic!("signature of {sig} octets: no reply: {other:?}"),
        }
    }
}

/// Loads an answer of about 2,000 octets, and gives a query for it from a
/// client that takes `payload` octets over UDP.
fn about_2000_octets(s: &mut Server<Owned>, payload: Option<u16>) -> Vec<u8> {
    let z = example(s);
    let big = name("big.example.");
    // 24 TXT records of 61 octets of RDATA.
    for i in 0..24u8 {
        let mut text = vec![60u8];
        text.extend(std::iter::repeat_n(b'a' + i, 60));
        s.add_record(z, &rec(&big, TXT, 60, &text)).unwrap();
    }
    query(3, "big.example.", TXT, payload)
}

/// `udp_reply_bytes` alone allows longer replies. The client's own size
/// still counts (RFC 6891 section 6.2.3), and without an OPT record it is
/// 512 (RFC 1035 section 4.2.1).
#[test]
fn udp_reply_bytes_allows_a_reply_of_2000_octets() {
    for (payload, most) in [(Some(4096), 4096), (Some(1500), 1500), (None, 512)] {
        let mut s = Server::builder(LIMITS)
            .udp_reply_bytes(4096)
            .build()
            .unwrap();
        let q = about_2000_octets(&mut s, payload);
        let mut out = vec![0; 65535];
        let Outcome::Reply { length } = s.answer(Transport::Udp, &q, &mut out, Ask::Never) else {
            panic!("no reply");
        };
        assert!(length <= most, "{length} octets for {payload:?}");
        let whole = length > 1900;
        assert_eq!(whole, most == 4096, "{length} octets for {payload:?}");
        assert_eq!(decode(&out[..length]).tc(), !whole);
    }
}

/// The server keeps no DNS cookies (RFC 7873), so every UDP query comes
/// from a client without a valid one, and its reply is at most 1,232
/// octets (BIND's and Unbound's `max-udp-size`, the DNS Flag Day 2020
/// value), whatever the server and the client offer: a spoofed small
/// query draws a reply of at most 1,232 octets. Over TCP the answer is
/// whole.
#[test]
fn udp_replies_without_a_cookie_are_at_most_1232_octets() {
    let mut s = Server::builder(LIMITS)
        .udp_payload_bytes(4096)
        .build()
        .unwrap();
    let q = about_2000_octets(&mut s, Some(4096));
    let mut out = vec![0; 65535];
    let Outcome::Reply { length } = s.answer(Transport::Udp, &q, &mut out, Ask::Never) else {
        panic!("no reply");
    };
    assert!(length <= 1232, "a UDP reply of {length} octets");
    let r = decode(&out[..length]);
    assert!(r.tc(), "the answer does not fit 1232 octets: TC");
    let r = ask(&mut s, Transport::Tcp, &q);
    assert!(!r.tc());
    assert_eq!(r.answer.len(), 24);
}

/// RFC 8482 section 4.1: a QTYPE ANY query over UDP gets one RRset of the
/// name, the first held, as BIND's `minimal-any` gives; over TCP it gets
/// every RRset (RFC 8482 section 4.4: responders "MAY behave differently"
/// over TCP).
#[test]
fn any_over_udp_gets_one_rrset_and_over_tcp_every_rrset() {
    let mut s = server();
    example(&mut s);
    let r = udp(&mut s, "www.example.", 255);
    assert_eq!(r.rcode(), 0);
    assert!(r.aa());
    let kinds: Vec<u16> = r.answer.iter().map(|x| x.1).collect();
    assert_eq!(kinds, vec![A, A], "the first RRset only: {:?}", r.answer);
    let r = ask(
        &mut s,
        Transport::Tcp,
        &query(7, "www.example.", 255, Some(1232)),
    );
    let kinds: Vec<u16> = r.answer.iter().map(|x| x.1).collect();
    assert_eq!(kinds, vec![A, A, AAAA], "every RRset over TCP");
}

/// One RRset answers a QTYPE ANY query over UDP (RFC 8482 section 4.1). When
/// the first has more records than a reply may carry, another one that fits
/// is an answer, and the query is no server failure (RFC 1035 section 4.1.1).
/// The address of a mail exchanger counts, since the reply needs it (RFC 1035
/// section 3.3.9). A TYPE that only another name holds changes nothing. Only
/// when no RRset fits does the server fail.
#[test]
fn any_over_udp_gets_an_rrset_that_has_room() {
    let (origin, www) = (name("example."), "www.example.");
    let exchanger = mx(10, www);
    let (first, second) = ([192, 0, 2, 80], [192, 0, 2, 81]);
    let text = (TXT, &b"\x04text"[..]);
    let mail = "mail.example.";
    for (owner, records, kinds) in [
        (www, vec![(A, &first[..]), (A, &second), text], vec![TXT]),
        (mail, vec![(MX, &exchanger[..]), text], vec![TXT]),
        (www, vec![(A, &first[..]), (A, &second)], vec![]),
    ] {
        let mut s = Server::builder(Limits {
            reply_records: 1,
            ..LIMITS
        })
        .build()
        .unwrap();
        let z = s.add_zone(&zone(&origin, &origin, 60, 60)).expect("zone");
        if owner == mail {
            s.add_record(z, &rec(&name(www), A, 60, &first))
                .expect("address");
        }
        // MG and PTR come before TXT, AAAA after it.
        for (kind, data) in [
            (8, &exchanger[2..]),
            (12, &exchanger[2..]),
            (AAAA, &[1; 16]),
        ] {
            s.add_record(z, &rec(&name("other.example."), kind, 60, data))
                .expect("another name");
        }
        for (kind, data) in records {
            s.add_record(z, &rec(&name(owner), kind, 60, data))
                .expect("record");
        }
        let r = udp(&mut s, owner, 255);
        let answered: Vec<u16> = r.answer.iter().map(|x| x.1).collect();
        assert_eq!(answered, kinds);
        assert_eq!(r.rcode(), if kinds.is_empty() { 2 } else { 0 });
    }
}

fn v6(addr: [u8; 16], port: u16) -> Endpoint {
    Endpoint::new(Address::V6(addr), port)
}

/// A query sent to or from a group address gets no reply: the limited and
/// a directed broadcast, IPv4 and IPv6 multicast. The server answers only
/// on its own addresses, as BIND does by listening on each of them
/// (`listen-on`), so that one spoofed query cannot draw a reply from every
/// host of a link.
#[test]
fn queries_to_or_from_group_addresses_get_no_reply() {
    use fictionet_engine_dns::responder::udp::udp_reply;
    let held = [Address::V4([10, 0, 0, 2]), Address::V4([192, 0, 2, 1])];
    let client = v4([10, 0, 0, 1], 40000);
    for to in [[255, 255, 255, 255], [10, 0, 0, 255], [224, 0, 0, 251]] {
        assert!(
            udp_reply(v4(to, 53), client, &held).is_none(),
            "a query to {to:?}"
        );
    }
    let mut group = [0u8; 16];
    group[0] = 0xff;
    group[1] = 0x02;
    group[15] = 0xfb;
    let mut v6_held = [0u8; 16];
    v6_held[0] = 0x20;
    v6_held[1] = 0x01;
    v6_held[15] = 2;
    let held6 = [Address::V6(v6_held)];
    let mut client6 = v6_held;
    client6[15] = 1;
    assert!(udp_reply(v6(group, 53), v6(client6, 40000), &held6).is_none());
    // From a group address to an own one: no reply either.
    let to = v4([10, 0, 0, 2], 53);
    for from in [[224, 0, 0, 1], [255, 255, 255, 255]] {
        assert!(
            udp_reply(to, v4(from, 5353), &held).is_none(),
            "a query from {from:?}"
        );
    }
    assert!(udp_reply(v6(v6_held, 53), v6(group, 5353), &held6).is_none());
}

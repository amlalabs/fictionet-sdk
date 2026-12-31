//! What the authoritative responder answers. Every reply is decoded by the
//! independent parser below (not the codec, not hickory): zone transfers,
//! unknown opcodes, DS at a cut, data TYPEs, DNAME, compression pointers
//! in stored RDATA, and random queries against random zones.
#![allow(missing_docs, clippy::all, clippy::pedantic, clippy::nursery)]

use fictionet_engine_dns::responder::stream::serve;
use fictionet_engine_dns::responder::{
    Ask, Limits, Outcome, Owned, Server, Transport, Zone, ZoneId,
};
use fictionet_engine_dns::{Class, Data, Name, Record, RecordType, Soa};

fn server_with(reply_records: usize, udp_reply_bytes: u16) -> Server<Owned> {
    Server::builder(Limits {
        zones: 8,
        records: 512,
        blocked: 8,
        octets: 65536,
        reply_records,
    })
    .udp_reply_bytes(udp_reply_bytes)
    .build()
    .unwrap()
}

fn server() -> Server<Owned> {
    server_with(64, 1232)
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
const DNAME: u16 = 39;
const DS: u16 = 43;
const OPT: u16 = 41;

/// example. with a cut at sub.example. (glue ns.sub.example.).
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
    add(s, "alias.example.", CNAME, 600, name("www.example.").wire());
    add(
        s,
        "out.example.",
        CNAME,
        600,
        name("www.elsewhere.test.").wire(),
    );
    add(s, "*.wild.example.", A, 60, &[192, 0, 2, 99]);
    add(s, "sub.example.", NS, 3600, name("ns.sub.example.").wire());
    add(s, "ns.sub.example.", A, 3600, &[192, 0, 2, 54]);
    z
}

// ---------------------------------------------------------------------
// The independent parser.

#[derive(Debug, Clone, PartialEq)]
struct Rr {
    owner: Vec<u8>, // uncompressed wire, as sent
    kind: u16,
    class: u16,
    ttl: u32,
    data: Vec<u8>,
}

#[derive(Debug)]
struct Msg {
    id: u16,
    flags: u16,
    question: Vec<(Vec<u8>, u16, u16)>,
    answer: Vec<Rr>,
    authority: Vec<Rr>,
    additional: Vec<Rr>,
}

impl Msg {
    fn rcode(&self) -> u16 {
        self.flags & 0xf
    }
    fn aa(&self) -> bool {
        self.flags & 0x0400 != 0
    }
    fn tc(&self) -> bool {
        self.flags & 0x0200 != 0
    }
    fn opt(&self) -> Option<&Rr> {
        self.additional.iter().find(|r| r.kind == OPT)
    }
    fn full_rcode(&self) -> u16 {
        let hi = self.opt().map(|o| (o.ttl >> 24) as u16).unwrap_or(0);
        (hi << 4) | self.rcode()
    }
}

/// Reads a name at `at`, following pointers that must point strictly
/// backwards and below 0x4000; returns the uncompressed wire and where the
/// field ends.
fn pname(m: &[u8], start: usize) -> Result<(Vec<u8>, usize), String> {
    let mut out = Vec::new();
    let mut at = start;
    let mut end = None;
    let mut hops = 0;
    loop {
        let tag = *m.get(at).ok_or("name runs past end")? as usize;
        if tag & 0xc0 == 0xc0 {
            let lo = *m.get(at + 1).ok_or("pointer cut")? as usize;
            let target = ((tag & 0x3f) << 8) | lo;
            if target >= at {
                return Err(format!("forward or self pointer at {at} to {target}"));
            }
            if end.is_none() {
                end = Some(at + 2);
            }
            at = target;
            hops += 1;
            if hops > 128 {
                return Err("pointer loop".into());
            }
            continue;
        }
        if tag & 0xc0 != 0 {
            return Err(format!("bad label tag {tag:#x}"));
        }
        out.push(tag as u8);
        if tag == 0 {
            if out.len() > 255 {
                return Err("name over 255".into());
            }
            return Ok((out, end.unwrap_or(at + 1)));
        }
        let lab = m.get(at + 1..at + 1 + tag).ok_or("label cut")?;
        out.extend_from_slice(lab);
        at += tag + 1;
    }
}

fn be16(m: &[u8], at: usize) -> Result<u16, String> {
    Ok(u16::from_be_bytes([
        *m.get(at).ok_or("cut")?,
        *m.get(at + 1).ok_or("cut")?,
    ]))
}

fn parse(m: &[u8]) -> Result<Msg, String> {
    if m.len() < 12 {
        return Err("short".into());
    }
    let counts = [be16(m, 4)?, be16(m, 6)?, be16(m, 8)?, be16(m, 10)?];
    let mut at = 12;
    let mut question = Vec::new();
    for _ in 0..counts[0] {
        let (n, e) = pname(m, at)?;
        question.push((n, be16(m, e)?, be16(m, e + 2)?));
        at = e + 4;
    }
    let mut secs: Vec<Vec<Rr>> = vec![vec![], vec![], vec![]];
    for (s, c) in counts[1..].iter().enumerate() {
        for _ in 0..*c {
            let (owner, e) = pname(m, at)?;
            let kind = be16(m, e)?;
            let class = be16(m, e + 2)?;
            let ttl = u32::from_be_bytes(m.get(e + 4..e + 8).ok_or("ttl cut")?.try_into().unwrap());
            let len = be16(m, e + 8)? as usize;
            let data = m.get(e + 10..e + 10 + len).ok_or("rdata cut")?.to_vec();
            secs[s].push(Rr {
                owner,
                kind,
                class,
                ttl,
                data,
            });
            at = e + 10 + len;
        }
    }
    if at != m.len() {
        return Err(format!("trailing octets: parsed {at} of {}", m.len()));
    }
    let additional = secs.pop().unwrap();
    let authority = secs.pop().unwrap();
    let answer = secs.pop().unwrap();
    Ok(Msg {
        id: be16(m, 0)?,
        flags: be16(m, 2)?,
        question,
        answer,
        authority,
        additional,
    })
}

fn lower(n: &[u8]) -> Vec<u8> {
    n.iter().map(|c| c.to_ascii_lowercase()).collect()
}

// ---------------------------------------------------------------------
// Queries.

struct Q {
    id: u16,
    flags: u16,
    qname: Vec<u8>,
    qtype: u16,
    qclass: u16,
    opt: Option<(u16, u32, Vec<u8>)>, // payload, ttl, rdata
}

impl Q {
    fn new(qname: &str, qtype: u16) -> Self {
        Q {
            id: 0x1234,
            flags: 0x0100,
            qname: name(qname).wire().to_vec(),
            qtype,
            qclass: 1,
            opt: Some((1232, 0, vec![])),
        }
    }
    fn wire(&self) -> Vec<u8> {
        let mut m = self.id.to_be_bytes().to_vec();
        m.extend_from_slice(&self.flags.to_be_bytes());
        m.extend_from_slice(&[0, 1, 0, 0, 0, 0, 0, self.opt.is_some() as u8]);
        m.extend_from_slice(&self.qname);
        m.extend_from_slice(&self.qtype.to_be_bytes());
        m.extend_from_slice(&self.qclass.to_be_bytes());
        if let Some((p, ttl, data)) = &self.opt {
            m.push(0);
            m.extend_from_slice(&OPT.to_be_bytes());
            m.extend_from_slice(&p.to_be_bytes());
            m.extend_from_slice(&ttl.to_be_bytes());
            m.extend_from_slice(&(data.len() as u16).to_be_bytes());
            m.extend_from_slice(data);
        }
        m
    }
}

fn run(s: &mut Server<Owned>, on: Transport, q: &[u8]) -> Option<Msg> {
    let mut out = vec![0; 70000];
    match s.answer(on, q, &mut out, Ask::Never) {
        Outcome::Reply { length } => Some(parse(&out[..length]).expect("reply parses")),
        Outcome::Dropped => None,
        other => panic!("{other:?} with Ask::Never and 70,000 octets"),
    }
}

// ---------------------------------------------------------------------
// Probes.

/// RFC 8906 section 1: "There should be no need to drop queries because a
/// nameserver does not understand them." No zone is transferred, so AXFR
/// and IXFR get REFUSED on either transport (RFC 1034 section 4.3.5: "The
/// AXFR may cause an error, such as refused"), with nothing in the answer.
#[test]
fn zone_transfers_are_refused_on_either_transport() {
    let mut s = server();
    example(&mut s);
    for on in [Transport::Udp, Transport::Tcp] {
        for qtype in [252u16, 251] {
            let q = Q::new("example.", qtype).wire();
            let r = run(&mut s, on, &q).expect("a reply");
            assert_eq!(r.rcode(), 5, "qtype {qtype} on {on:?}: REFUSED");
            assert!(r.answer.is_empty());
            assert!(!r.aa());
        }
    }
}

/// RFC 8906 3.1.4: "NOTIMP is the expected rcode to an unknown or
/// unimplemented opcode" with "no requirement that anything other than
/// the DNS header match": an unknown opcode whose body is not a query
/// layout gets NOTIMP too.
#[test]
fn unknown_opcode_with_other_body_gets_notimp() {
    let mut s = server();
    example(&mut s);
    // OPCODE 15, QDCOUNT 1 but the body is 3 octets of something else.
    let mut q = vec![0xab, 0xcd, 0x78, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
    q.extend_from_slice(&[0xff, 0xff, 0xff]);
    let r = run(&mut s, Transport::Udp, &q).expect("reply");
    assert_eq!((r.flags >> 11) & 0xf, 15);
    assert_eq!(r.rcode(), 4, "expected NOTIMP");
}

/// Opcodes NOTIFY (4) and UPDATE (5) with a normal body: NOTIMP.
#[test]
fn notify_update_get_notimp() {
    let mut s = server();
    example(&mut s);
    for op in [1u16, 2, 4, 5, 6, 15] {
        let mut q = Q::new("example.", SOA);
        q.flags = op << 11;
        let r = run(&mut s, Transport::Udp, &q.wire()).expect("reply");
        assert_eq!(r.rcode(), 4, "opcode {op}");
        assert_eq!((r.flags >> 11) & 0xf, op);
    }
}

/// Header flag handling: Z and AD set in the query, CD copied.
#[test]
fn flags_in_query() {
    let mut s = server();
    example(&mut s);
    for f in [0x0040u16, 0x0020, 0x0010, 0x0070, 0x0400, 0x0200, 0x0080] {
        let mut q = Q::new("www.example.", A);
        q.flags = 0x0100 | f;
        let r = run(&mut s, Transport::Udp, &q.wire()).expect("reply");
        println!(
            "query flags {:#06x} -> reply flags {:#06x}",
            q.flags, r.flags
        );
        assert_eq!(r.flags & 0x0040, 0, "Z must be zero");
        assert_eq!(r.flags & 0x0020, 0, "AD must not be set");
        assert_eq!(r.flags & 0x0080, 0, "RA");
        assert_eq!(r.flags & 0x0100, 0x0100, "RD copied");
        assert_eq!(r.flags & 0x0010, q.flags & 0x0010, "CD copied");
        assert_eq!(r.rcode(), 0);
    }
}

/// Case of the question is echoed as sent.
#[test]
fn question_case_preserved() {
    let mut s = server();
    example(&mut s);
    for qn in [
        "WwW.ExAmPlE.",
        "NOPE.EXAMPLE.",
        "x.WILD.example.",
        "Sub.Example.",
    ] {
        let q = Q::new(qn, A);
        let r = run(&mut s, Transport::Udp, &q.wire()).expect("reply");
        assert_eq!(r.question.len(), 1);
        assert_eq!(r.question[0].0, q.qname, "{qn}");
    }
}

/// RFC 6891 6.1.1: two OPT records: FORMERR with OPT.
#[test]
fn two_opts_formerr() {
    let mut s = server();
    example(&mut s);
    let mut q = Q::new("www.example.", A).wire();
    q[11] = 2;
    q.extend_from_slice(&[0, 0, 41, 4, 0xd0, 0, 0, 0, 0, 0, 0]);
    let r = run(&mut s, Transport::Udp, &q).expect("reply");
    assert_eq!(r.rcode(), 1);
    assert!(r.opt().is_some());
}

/// Two OPT records on an OPCODE not implemented: NOTIMP. What follows the
/// header is not known to be OPT records then (RFC 8906 section 3.1.4).
#[test]
fn two_opts_with_an_unknown_opcode_get_notimp() {
    let mut s = server();
    example(&mut s);
    let mut q = Q::new("www.example.", A);
    q.flags = 2 << 11;
    let mut q = q.wire();
    q[11] = 2;
    q.extend_from_slice(&[0, 0, 41, 4, 0xd0, 0, 0, 0, 0, 0, 0]);
    let r = run(&mut s, Transport::Udp, &q).expect("reply");
    assert_eq!(r.rcode(), 4);
}

/// QCLASS ANY (255) for a name in a zone held here.
#[test]
fn qclass_any() {
    let mut s = server();
    example(&mut s);
    let mut q = Q::new("www.example.", A);
    q.qclass = 255;
    let r = run(&mut s, Transport::Udp, &q.wire()).expect("reply");
    println!("QCLASS ANY: rcode {} answers {}", r.rcode(), r.answer.len());
}

/// RFC 4035 3.1.4.1: DS at a delegation point is answered from the parent.
/// The store accepts a DS at the cut; a DS query gets a referral instead.
/// RFC 4035 section 3.1.4.1: "the DS RRset for the delegation of
/// "foo.example" is stored in the "example" zone": a DS query at the cut
/// is answered from the parent, not referred.
#[test]
fn ds_at_a_cut_is_answered_from_the_parent() {
    let mut s = server();
    let z = example(&mut s);
    let o = name("sub.example.");
    let ds = [
        0x30, 0x39, 8, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    ];
    s.add_record(z, &rec(&o, DS, 3600, &ds))
        .expect("DS at the cut is accepted");
    let r = run(&mut s, Transport::Udp, &Q::new("sub.example.", DS).wire()).expect("reply");
    println!(
        "DS at cut: rcode {} aa {} answer {:?} authority {:?}",
        r.rcode(),
        r.aa(),
        r.answer.iter().map(|x| x.kind).collect::<Vec<_>>(),
        r.authority.iter().map(|x| x.kind).collect::<Vec<_>>()
    );
    assert!(
        r.answer.iter().any(|x| x.kind == DS),
        "the parent's DS is not answered"
    );
    assert!(r.aa());
}

/// The same when the child zone is held too: the DS is stored in the
/// parent and a DS query at the child's apex is answered from it.
#[test]
fn ds_at_a_held_child_apex_is_answered_from_the_parent() {
    let mut s = server();
    let z = example(&mut s);
    let child = name("child.example.");
    let ns = name("ns1.example.");
    s.add_record(z, &rec(&child, NS, 3600, ns.wire()))
        .expect("the cut");
    s.add_zone(&zone(&child, &ns, 3600, 300))
        .expect("the child zone");
    let ds = [
        0x30, 0x39, 8, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    ];
    s.add_record(z, &rec(&child, DS, 3600, &ds))
        .expect("the parent holds the DS at the child's apex");
    let r = run(&mut s, Transport::Udp, &Q::new("child.example.", DS).wire()).expect("reply");
    assert!(r.answer.iter().any(|x| x.kind == DS));
    assert!(r.aa());
    let soa = run(
        &mut s,
        Transport::Udp,
        &Q::new("child.example.", SOA).wire(),
    )
    .expect("reply");
    assert!(
        soa.answer.iter().any(|x| x.kind == SOA),
        "other TYPEs from the child"
    );
}

#[test]
fn ds_at_a_held_apex_below_an_outer_cut_uses_the_child_soa() {
    let mut s = server();
    let outer = example(&mut s);
    let child = name("c.b.example.");
    let ns = name("ns.c.b.example.");
    s.add_record(
        outer,
        &rec(&name("b.example."), NS, 3600, name("ns.b.example.").wire()),
    )
    .expect("the outer cut");
    s.add_record(outer, &rec(&child, NS, 3600, ns.wire()))
        .expect("the NS below the outer cut");
    s.add_zone(&zone(&child, &ns, 3600, 300))
        .expect("the child zone");

    let r = run(&mut s, Transport::Udp, &Q::new("c.b.example.", DS).wire()).expect("reply");
    assert_eq!(r.rcode(), 0);
    assert!(r.aa());
    assert!(r.answer.is_empty());
    assert_eq!(r.authority.len(), 1);
    assert_eq!(r.authority[0].kind, SOA);
    assert_eq!(r.authority[0].owner, child.wire());
}

/// RFC 2181 section 6.1: "servers should ignore data other than NS records,
/// and necessary A records to locate the servers listed in the NS records,
/// that may happen to be configured in a zone at a zone cut". An address at
/// or below a cut goes with no answer and no referral, not even one of
/// another zone, unless a name server of the cut has it.
#[test]
fn an_address_below_a_cut_goes_with_no_other_record() {
    let mut s = server();
    let z = example(&mut s);
    let add = |s: &mut Server<Owned>, z: ZoneId, owner: &str, kind: u16, data: &[u8]| {
        s.add_record(z, &rec(&name(owner), kind, 3600, data))
            .expect(owner);
    };
    add(&mut s, z, "sub.example.", A, &[192, 0, 2, 60]);
    add(&mut s, z, "mail.sub.example.", A, &[192, 0, 2, 61]);
    add(&mut s, z, "mail.sub.example.", AAAA, &[0x20; 16]);
    for host in ["sub", "mail.sub", "ns.sub", "ns1"] {
        let exchange = [&[0, 10], name(&format!("{host}.example.")).wire()].concat();
        add(&mut s, z, "example.", MX, &exchange);
    }
    let r = run(&mut s, Transport::Tcp, &Q::new("example.", MX).wire()).expect("reply");
    assert_eq!(r.answer.len(), 4);
    let addresses = |r: &Msg| {
        let mut found: Vec<_> = r
            .additional
            .iter()
            .filter(|x| x.kind != OPT)
            .map(|x| x.data.clone())
            .collect();
        found.sort();
        found
    };
    assert_eq!(addresses(&r), [[192, 0, 2, 53], [192, 0, 2, 54]]);

    let (other, ns1) = (name("other.test."), name("ns1.example."));
    let other = s.add_zone(&zone(&other, &ns1, 3600, 300)).expect("zone");
    add(
        &mut s,
        other,
        "cut.other.test.",
        NS,
        name("mail.sub.example.").wire(),
    );
    let r = run(&mut s, Transport::Tcp, &Q::new("cut.other.test.", A).wire()).expect("reply");
    assert_eq!(r.authority.len(), 1);
    assert!(addresses(&r).is_empty());
}

/// CNAME to a name in no zone held here: the CNAME, NOERROR, AA set.
#[test]
fn cname_out_of_zone() {
    let mut s = server();
    example(&mut s);
    let r = run(&mut s, Transport::Udp, &Q::new("out.example.", A).wire()).expect("reply");
    assert_eq!(r.rcode(), 0);
    assert!(r.aa());
    assert_eq!(r.answer.len(), 1);
    assert_eq!(r.answer[0].kind, CNAME);
}

/// RFC 2181 9 / RFC 1035 4.2.1: a big RRset at 512 without OPT.
#[test]
fn truncation_without_opt() {
    let mut s = server();
    let z = example(&mut s);
    let o = name("big.example.");
    for i in 0..60u8 {
        s.add_record(z, &rec(&o, A, 60, &[10, 0, 0, i])).unwrap();
    }
    let mut q = Q::new("big.example.", A);
    q.opt = None;
    let w = q.wire();
    let mut out = vec![0; 70000];
    let Outcome::Reply { length } = s.answer(Transport::Udp, &w, &mut out, Ask::Never) else {
        panic!()
    };
    assert!(length <= 512);
    let r = parse(&out[..length]).unwrap();
    assert!(r.tc());
    assert!(r.opt().is_none());
    assert_eq!(r.question.len(), 1);
}

/// TCP stream: a frame that is a response (QR set) is dropped silently;
/// the next one is answered.
#[test]
fn tcp_stream_after_response_frame() {
    let mut s = server();
    example(&mut s);
    let mut stream = Vec::new();
    let mut a = Q::new("www.example.", A).wire();
    a[2] |= 0x80;
    stream.extend_from_slice(&(a.len() as u16).to_be_bytes());
    stream.extend_from_slice(&a);
    let b = Q::new("www.example.", A).wire();
    stream.extend_from_slice(&(b.len() as u16).to_be_bytes());
    stream.extend_from_slice(&b);
    let mut out = vec![0; 200000];
    let mut buf = vec![0; 65535];
    let served = serve(&mut s, &stream, &mut out, &mut buf, Ask::Never);
    assert_eq!(served.consumed, stream.len());
    let len = u16::from_be_bytes([out[0], out[1]]) as usize;
    assert_eq!(served.written, len + 2);
    parse(&out[2..2 + len]).unwrap();
}

/// The root zone: apex SOA, a TLD cut, a missing TLD, a wildcard at the
/// root.
#[test]
fn root_zone() {
    let mut s = server();
    let root = name(".");
    let z = s
        .add_zone(&Zone {
            name_server_ttl_s: 518400,
            ..zone(&root, &name("a.root-servers.net."), 86400, 86400)
        })
        .unwrap();
    s.add_record(
        z,
        &rec(&name("com."), NS, 172800, name("a.gtld.com.").wire()),
    )
    .unwrap();
    s.add_record(z, &rec(&name("a.gtld.com."), A, 172800, &[192, 5, 6, 30]))
        .unwrap();
    for (qn, qt) in [
        (".", SOA),
        ("com.", NS),
        ("www.com.", A),
        ("nope.", A),
        (".", A),
    ] {
        let r = run(&mut s, Transport::Udp, &Q::new(qn, qt).wire()).unwrap();
        println!(
            "{qn} {qt}: rcode {} aa {} an {:?} ns {:?} ar {:?}",
            r.rcode(),
            r.aa(),
            r.answer.iter().map(|x| x.kind).collect::<Vec<_>>(),
            r.authority.iter().map(|x| x.kind).collect::<Vec<_>>(),
            r.additional.iter().map(|x| x.kind).collect::<Vec<_>>()
        );
    }
    s.add_record(z, &rec(&name("*."), TXT, 60, b"\x01w"))
        .unwrap();
    let r = run(&mut s, Transport::Udp, &Q::new("nope.", TXT).wire()).unwrap();
    assert_eq!(r.rcode(), 0);
    assert_eq!(r.answer.len(), 1);
}

/// RFC 3597 3 / RFC 6895 3.1: TYPEs 256 to 61439 (and 32768+) are data
/// TYPEs; 128 to 255 are Q and Meta TYPEs. The store refuses CAA (257),
/// URI (256), TA (32768) and a private-use TYPE (65280), and accepts TKEY
/// (249), a Meta-TYPE, which it then serves as zone data.
/// RFC 3597 section 3: RRs of unknown type are held transparently, 256 and
/// up too (CAA, URI, TA, private use); the Meta-TYPE TKEY is not zone data
/// (RFC 6895 section 3.1).
#[test]
fn data_types_from_256_are_held_and_tkey_is_not() {
    let mut s = server();
    let z = example(&mut s);
    let o = name("t.example.");
    let caa = [
        0u8, 5, b'i', b's', b's', b'u', b'e', b'c', b'a', b'.', b'o', b'r', b'g',
    ];
    let mut refused = vec![];
    for kind in [256u16, 257, 32768, 65280] {
        let r = s.add_record(z, &rec(&o, kind, 60, &caa));
        println!("TYPE {kind}: {r:?}");
        if r.is_err() {
            refused.push(kind);
        }
    }
    assert!(refused.is_empty(), "data TYPEs refused: {refused:?}");
    assert!(
        s.add_record(z, &rec(&o, 249, 60, &[1, 2, 3])).is_err(),
        "TKEY"
    );
    let r = run(&mut s, Transport::Udp, &Q::new("t.example.", 257).wire()).unwrap();
    assert_eq!(r.answer.iter().filter(|x| x.kind == 257).count(), 1);
}

/// RFC 2181 5: "servers should suppress such duplicates". A DNAME whose
/// target is an ancestor of its owner: the query d.d.example. DNAME is
/// rewritten to d.example., which owns the DNAME; the DNAME is in the
/// answer once.
#[test]
fn a_dname_is_in_the_answer_once() {
    let mut s = server();
    let z = example(&mut s);
    let o = name("d.example.");
    s.add_record(z, &rec(&o, DNAME, 600, name("example.").wire()))
        .unwrap();
    for qtype in [DNAME, 255] {
        let r = run(
            &mut s,
            Transport::Udp,
            &Q::new("d.d.example.", qtype).wire(),
        )
        .expect("reply");
        let dnames = r.answer.iter().filter(|x| x.kind == DNAME).count();
        assert_eq!(dnames, 1, "the DNAME RR is in the answer {dnames} times");
    }
}

/// The TYPEs that may be at a CNAME's owner beside it: SIG, KEY and NXT
/// (RFC 2181 section 10.1), RRSIG and NSEC (RFC 4035 section 2.5).
const BESIDE_CNAME: [u16; 5] = [24, 25, 30, 46, 47];

/// RDATA of a TYPE of [`BESIDE_CNAME`], as the csig. difftest zone has it
/// (which leaves NXT out).
fn beside_data(kind: u16) -> Vec<u8> {
    match kind {
        24 | 46 => {
            let mut d = vec![
                0, 1, 8, 3, 0, 0, 1, 44, 0x70, 0, 0, 0, 0x60, 0, 0, 0, 0x12, 0x34,
            ];
            d.extend(name("csig.").wire());
            d.extend([1, 2, 3, 4]);
            d
        }
        25 => vec![1, 0, 3, 8, 1, 2, 3, 4],
        // NXT's next name and bit map of CNAME, SIG and NXT (RFC 2535
        // section 5.2).
        30 => [name("data.csig.").wire(), &[0x04, 0, 0, 0x82]].concat(),
        _ => [name("data.csig.").wire(), &[0, 6, 0x04, 0, 0, 0, 0, 0x03]].concat(),
    }
}

/// The difftest zone csig.: per TYPE of [`BESIDE_CNAME`], a wildcard
/// (`*.r<T>`, `*.n<T>`) and a name (`r<T>`, `n<T>`) that each own a CNAME
/// and an RR of that TYPE, the CNAME to a cut (`r`) or to a name with no
/// data of that TYPE (`n`).
fn csig(s: &mut Server<Owned>) {
    let origin = name("csig.");
    let z = s
        .add_zone(&zone(&origin, &name("ns2.other."), 600, 600))
        .expect("zone");
    let add = |s: &mut Server<Owned>, owner: &str, kind: u16, data: &[u8]| {
        let o = name(owner);
        s.add_record(z, &rec(&o, kind, 600, data)).expect(owner);
    };
    add(s, "sub.csig.", NS, name("ns2.other.").wire());
    add(s, "data.csig.", A, &[192, 0, 2, 7]);
    for t in BESIDE_CNAME {
        for (prefix, target) in [("r", "sub.csig."), ("n", "data.csig.")] {
            for owner in [format!("*.{prefix}{t}.csig."), format!("{prefix}{t}.csig.")] {
                add(s, &owner, CNAME, name(target).wire());
                add(s, &owner, t, &beside_data(t));
            }
        }
    }
}

/// A QTYPE that may be beside a CNAME, at a name or wildcard that owns
/// both: the RRset of that TYPE answers it, and the CNAME is neither
/// copied nor followed (RFC 1034 section 4.3.2 step 3a: "If the data at
/// the node is a CNAME, and QTYPE doesn't match CNAME, copy the CNAME RR
/// ... Otherwise, copy all RRs which match QTYPE into the answer section";
/// RFC 4592 section 3.3.3). BIND 9 answers the same (difftest zone csig.).
#[test]
fn a_type_beside_a_cname_is_answered_without_the_cname() {
    let mut s = server();
    csig(&mut s);
    for t in BESIDE_CNAME {
        for prefix in ["r", "n"] {
            for qname in [format!("x.{prefix}{t}.csig."), format!("{prefix}{t}.csig.")] {
                let r = run(&mut s, Transport::Udp, &Q::new(&qname, t).wire()).expect("reply");
                let kinds = |v: &[Rr]| v.iter().map(|x| x.kind).collect::<Vec<_>>();
                assert_eq!(r.rcode(), 0, "{qname} {t}: rcode");
                assert!(r.aa(), "{qname} {t}: AA");
                assert_eq!(kinds(&r.answer), vec![t], "{qname} {t}: answer");
                assert_eq!(
                    lower(&r.answer[0].owner),
                    name(&qname).wire(),
                    "{qname} {t}: owner"
                );
                assert_eq!(r.answer[0].data, beside_data(t), "{qname} {t}: RDATA");
                assert!(
                    r.authority.is_empty(),
                    "{qname} {t}: authority {:?}",
                    kinds(&r.authority)
                );
            }
        }
    }
}

/// A QTYPE that may be beside a CNAME but has no RRset there: the CNAME
/// is copied and followed as for any other QTYPE (RFC 1034 section 4.3.2
/// step 3a), to the cut's referral or to NODATA with the SOA.
#[test]
fn an_absent_type_beside_a_cname_follows_the_cname() {
    let mut s = server();
    csig(&mut s);
    for t in BESIDE_CNAME {
        let other = if t == 46 { 47 } else { 46 };
        for (prefix, auth) in [("r", NS), ("n", SOA)] {
            for qname in [format!("x.{prefix}{t}.csig."), format!("{prefix}{t}.csig.")] {
                let r = run(&mut s, Transport::Udp, &Q::new(&qname, other).wire()).expect("reply");
                assert_eq!(r.rcode(), 0, "{qname} {other}: rcode");
                assert_eq!(
                    r.answer.iter().map(|x| x.kind).collect::<Vec<_>>(),
                    vec![CNAME],
                    "{qname} {other}: answer"
                );
                assert_eq!(
                    r.authority.iter().map(|x| x.kind).collect::<Vec<_>>(),
                    vec![auth],
                    "{qname} {other}: authority"
                );
            }
        }
    }
}

// ---------------------------------------------------------------------
// Random loops.

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn pick<'a, T>(&mut self, v: &'a [T]) -> &'a T {
        &v[self.below(v.len() as u64) as usize]
    }
}

const LABELS: &[&str] = &["a", "b", "c", "www", "*", "x", "mail", "ns"];

fn rand_name(r: &mut Rng, origin: &str) -> String {
    let n = r.below(4);
    let mut s = String::new();
    for i in 0..n {
        let l = *r.pick(LABELS);
        // "*" only as the first label.
        let l = if l == "*" && i != 0 { "x" } else { l };
        s.push_str(l);
        s.push('.');
    }
    if origin != "." || s.is_empty() {
        s.push_str(origin);
    }
    s
}

fn rand_case(r: &mut Rng, wire: &[u8]) -> Vec<u8> {
    wire.iter()
        .map(|&c| {
            if c.is_ascii_alphabetic() && r.below(2) == 0 {
                c ^ 0x20
            } else {
                c
            }
        })
        .collect()
}

/// A random zone set; returns the zone names and every record added, as
/// (owner wire lowercased, kind, class, ttl, data).
fn rand_zones(r: &mut Rng, s: &mut Server<Owned>) -> Vec<(Vec<u8>, u16, u16, u32, Vec<u8>)> {
    let mut added = Vec::new();
    let origins = ["example.", "sub.example.", "test.", "deep.a.test."];
    let nz = 1 + r.below(origins.len() as u64) as usize;
    let mut zs = Vec::new();
    for origin in origins.iter().take(nz) {
        let o = name(origin);
        let ns = name(&format!("ns.{origin}"));
        let minimum = *r.pick(&[0u32, 60, 300, 0x8000_0001]);
        let soa_ttl = *r.pick(&[30u32, 600, 3600]);
        if let Ok(z) = s.add_zone(&Zone {
            name_server_ttl_s: 3600,
            ..zone(&o, &ns, soa_ttl, minimum)
        }) {
            zs.push((z, origin.to_string()));
            added.push((lower(o.wire()), SOA, 1, soa_ttl, vec![]));
            added.push((lower(o.wire()), NS, 1, 3600, ns.wire().to_vec()));
        }
    }
    for _ in 0..r.below(120) {
        let (z, origin) = r.pick(&zs).clone();
        let owner = rand_name(r, &origin);
        let o = name(&owner);
        let kind = *r.pick(&[A, A, AAAA, CNAME, MX, NS, TXT, DNAME, 99, 1000 % 251]);
        let torigin = *r.pick(&["example.", "test.", "other.org.", "sub.example."]);
        let target = name(&rand_name(r, torigin));
        let data: Vec<u8> = match kind {
            A => vec![10, 0, r.below(256) as u8, r.below(256) as u8],
            AAAA => {
                let mut v = vec![0x20, 1, 0xd, 0xb8];
                v.extend_from_slice(&[0; 11]);
                v.push(r.below(256) as u8);
                v
            }
            CNAME | NS | DNAME => target.wire().to_vec(),
            MX => {
                let mut v = vec![0, r.below(20) as u8];
                v.extend(target.wire());
                v
            }
            TXT => vec![3, b'a', b'b', r.below(26) as u8 + b'a'],
            _ => vec![r.below(256) as u8; r.below(8) as usize],
        };
        let ttl = *r.pick(&[60u32, 600]);
        if s.add_record(z, &rec(&o, kind, ttl, &data)).is_ok() {
            added.push((lower(o.wire()), kind, 1, ttl, data));
        }
    }
    if r.below(3) == 0 {
        let _ = s.block(&name("blocked.org."));
    }
    added
}

fn rand_query(r: &mut Rng) -> (Vec<u8>, Q) {
    let origin = *r.pick(&[
        "example.",
        "sub.example.",
        "test.",
        "deep.a.test.",
        "other.org.",
        "blocked.org.",
        ".",
    ]);
    let qn = rand_name(r, origin);
    let mut q = Q::new(
        &qn,
        *r.pick(&[
            A, AAAA, CNAME, MX, NS, TXT, SOA, DNAME, 255, 253, 254, 99, 0, 41, 65280, DS,
        ]),
    );
    q.qname = rand_case(r, &q.qname);
    q.id = r.below(65536) as u16;
    // Random flags: opcode mostly 0, RD/CD/AD/Z random.
    let op = if r.below(10) == 0 {
        r.below(16) as u16
    } else {
        0
    };
    q.flags = (op << 11) | (r.below(0x800) as u16 & 0x07f0);
    q.qclass = *r.pick(&[1u16, 1, 1, 1, 3, 4, 255, 254, 0]);
    q.opt = match r.below(4) {
        0 => None,
        1 => Some((*r.pick(&[0u16, 512, 1232, 4096, 65535]), 0, vec![])),
        2 => Some((1232, 0x8000, vec![0, 10, 0, 8, 1, 2, 3, 4, 5, 6, 7, 8])),
        _ => Some((
            1232,
            (r.below(3) as u32) << 16 | (r.below(2) as u32) << 15,
            vec![],
        )),
    };
    (q.wire(), q)
}

/// Checks one reply against the query; returns a description of what is
/// wrong.
fn check(
    q: &Q,
    qw: &[u8],
    on: Transport,
    out: &[u8],
    zone: &[(Vec<u8>, u16, u16, u32, Vec<u8>)],
) -> Result<(), String> {
    let m = parse(out)?;
    let limit = match on {
        Transport::Tcp => 65535,
        Transport::Udp => match &q.opt {
            None => 512,
            Some((p, _, _)) => (*p as usize).clamp(512, 65527),
        },
    };
    if out.len() > limit {
        return Err(format!("reply {} over limit {limit}", out.len()));
    }
    if m.id != q.id {
        return Err("id".into());
    }
    if m.flags & 0x8000 == 0 {
        return Err("QR clear".into());
    }
    if (m.flags >> 11) & 0xf != (q.flags >> 11) & 0xf {
        return Err("opcode not copied".into());
    }
    if m.flags & 0x0100 != q.flags & 0x0100 {
        return Err("RD not copied".into());
    }
    if m.flags & 0x0040 != 0 {
        return Err("Z set".into());
    }
    if m.flags & 0x0020 != 0 {
        return Err("AD set".into());
    }
    if m.flags & 0x0080 != 0 {
        return Err("RA set".into());
    }
    // OPT iff query had OPT.
    if q.opt.is_some() != m.opt().is_some() {
        return Err(format!(
            "OPT presence: query {} reply {}",
            q.opt.is_some(),
            m.opt().is_some()
        ));
    }
    if m.additional.iter().filter(|x| x.kind == OPT).count() > 1 {
        return Err("two OPT".into());
    }
    if let (Some((_, qttl, _)), Some(o)) = (&q.opt, m.opt()) {
        if (o.ttl >> 16) & 0xff != 0 {
            return Err("OPT version".into());
        }
        if (o.ttl & 0x8000) != (qttl & 0x8000) {
            return Err("DO not copied".into());
        }
        if o.owner != [0] {
            return Err("OPT owner".into());
        }
        let version = (qttl >> 16) & 0xff;
        if version != 0 && m.full_rcode() != 16 {
            return Err(format!(
                "version {version} without BADVERS: {}",
                m.full_rcode()
            ));
        }
    }
    let opcode = (q.flags >> 11) & 0xf;
    let rc = m.full_rcode();
    // Question echo for a standard query.
    if opcode == 0 {
        if m.question.len() != 1 {
            return Err(format!("question count {} rcode {rc}", m.question.len()));
        }
        let (n, t, c) = &m.question[0];
        if n != &q.qname || *t != q.qtype || *c != q.qclass {
            return Err("question not echoed exactly".into());
        }
    } else if rc != 4 && rc != 16 {
        return Err(format!("opcode {opcode} rcode {rc}"));
    }
    // TTLs: no sign bit; RRsets in one section share a TTL (RFC 2181 5.2).
    for (si, sec) in [&m.answer, &m.authority, &m.additional].iter().enumerate() {
        for x in sec.iter() {
            if x.kind != OPT && x.ttl & 0x8000_0000 != 0 {
                return Err("TTL sign bit".into());
            }
            for y in sec.iter() {
                if x.kind != OPT
                    && lower(&x.owner) == lower(&y.owner)
                    && x.kind == y.kind
                    && x.class == y.class
                    && x.ttl != y.ttl
                {
                    return Err(format!("RRset TTLs differ in section {si}"));
                }
            }
        }
        for (i, x) in sec.iter().enumerate() {
            for y in sec.iter().skip(i + 1) {
                if lower(&x.owner) == lower(&y.owner)
                    && x.kind == y.kind
                    && x.data == y.data
                    && x.kind != OPT
                {
                    return Err(format!("duplicate RR in section {si}"));
                }
            }
        }
    }
    // AA: never on REFUSED or on a bare referral.
    if rc == 5 && m.aa() {
        return Err("AA on REFUSED".into());
    }
    if opcode == 0
        && rc == 0
        && m.answer.is_empty()
        && !m.authority.is_empty()
        && m.authority.iter().all(|x| x.kind == NS)
        && m.aa()
    {
        return Err("AA on a referral".into());
    }
    // RFC 8020 / 1034 4.3.2: a name that owns data, or has data below it,
    // is never NXDOMAIN when nothing was followed.
    if opcode == 0 && rc == 3 && m.answer.is_empty() {
        let qn = lower(&q.qname);
        let exists = zone.iter().any(|z| {
            z.0 == qn
                || (z.0.len() > qn.len() && z.0.ends_with(&qn) && {
                    // label boundary
                    let cut = z.0.len() - qn.len();
                    let mut at = 0;
                    let mut ok = false;
                    while at < z.0.len() {
                        if at == cut {
                            ok = true;
                            break;
                        }
                        at += z.0[at] as usize + 1;
                    }
                    ok
                })
        });
        if exists {
            return Err("NXDOMAIN for a name that exists".into());
        }
    }
    // Negative answers carry an SOA.
    if opcode == 0
        && (rc == 3 || (rc == 0 && m.answer.is_empty() && m.authority.iter().all(|x| x.kind != NS)))
        && !m.tc()
    {
        let blocked_out = lower(&q.qname).ends_with(name("blocked.org.").wire());
        if !blocked_out {
            let soas: Vec<_> = m.authority.iter().filter(|x| x.kind == SOA).collect();
            if soas.len() != 1 {
                return Err(format!(
                    "negative rcode {rc} without one SOA (authority {:?})",
                    m.authority.iter().map(|x| x.kind).collect::<Vec<_>>()
                ));
            }
            let s = soas[0];
            let min = u32::from_be_bytes(s.data[s.data.len() - 4..].try_into().unwrap());
            let min = if min >= 0x8000_0000 { 0 } else { min };
            let zone_ttl = zone
                .iter()
                .find(|z| z.1 == SOA && lower(&z.0) == lower(&s.owner))
                .map(|z| z.3)
                .unwrap();
            if s.ttl != zone_ttl.min(min) {
                return Err(format!("SOA TTL {} not min({zone_ttl},{min})", s.ttl));
            }
        }
    }
    // RRset completeness for answer RRsets owned by configured names.
    if !m.tc() {
        for x in &m.answer {
            let owner = lower(&x.owner);
            for z in zone {
                if z.0 == owner && z.1 == x.kind && z.1 != SOA {
                    if !m.answer.iter().any(|y| {
                        lower(&y.owner) == owner
                            && y.kind == z.1
                            && lower_data(z.1, &y.data) == lower_data(z.1, &z.4)
                    }) {
                        return Err(format!(
                            "RRset {:?}/{} incomplete in answer",
                            String::from_utf8_lossy(&owner),
                            z.1
                        ));
                    }
                }
            }
        }
    }
    let _ = qw;
    Ok(())
}

fn lower_data(kind: u16, d: &[u8]) -> Vec<u8> {
    match kind {
        CNAME | NS | DNAME => lower(d),
        MX => {
            let mut v = d[..2].to_vec();
            v.extend(lower(&d[2..]));
            v
        }
        _ => d.to_vec(),
    }
}

#[test]
fn random_queries_against_random_zones() {
    let seed: u64 = std::env::var("AUDIT_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0x9e37_79b9_7f4a_7c15);
    let mut r = Rng(seed);
    let mut failures: std::collections::BTreeMap<String, (usize, String)> = Default::default();
    let mut dropped = std::collections::BTreeMap::<String, usize>::new();
    let mut replies = 0;
    for round in 0..300 {
        let reply_records = *r.pick(&[4usize, 16, 64]);
        let mut s = server_with(reply_records, *r.pick(&[512u16, 1232, 4096]));
        let zone = rand_zones(&mut r, &mut s);
        for _ in 0..200 {
            let (qw, q) = rand_query(&mut r);
            let on = if r.below(4) == 0 {
                Transport::Tcp
            } else {
                Transport::Udp
            };
            let mut out = vec![0; 70000];
            match s.answer(on, &qw, &mut out, Ask::Never) {
                Outcome::Reply { length } => {
                    replies += 1;
                    if let Err(e) = check(&q, &qw, on, &out[..length], &zone) {
                        failures
                            .entry(e.clone())
                            .or_insert((0, format!("round {round} on {on:?} query {qw:02x?}")))
                            .0 += 1;
                    }
                }
                Outcome::Dropped => {
                    *dropped
                        .entry(format!("qtype {} on {:?}", q.qtype, on))
                        .or_default() += 1;
                }
                other => panic!("{other:?}"),
            }
        }
    }
    println!("replies {replies}");
    println!("dropped: {dropped:?}");
    for (e, (n, ex)) in &failures {
        println!("FAIL x{n}: {e}\n    e.g. {ex}");
    }
    assert!(failures.is_empty(), "{} kinds of failure", failures.len());
}

/// Random octets and mutated queries: no panic; every reply parses and
/// copies the ID.
#[test]
fn random_octets_no_panic() {
    let mut r = Rng(0x1234_5678_9abc_def1);
    let mut s = server();
    example(&mut s);
    let mut bad = 0;
    let mut replies = 0;
    let mut drops = 0;
    for i in 0..200_000 {
        let (mut qw, _) = rand_query(&mut r);
        if i % 2 == 0 {
            for _ in 0..1 + r.below(4) {
                let at = r.below(qw.len() as u64) as usize;
                qw[at] = r.below(256) as u8;
            }
        } else {
            let n = r.below(qw.len() as u64 + 1) as usize;
            qw.truncate(n.max(12));
            if r.below(3) == 0 {
                for _ in 0..r.below(20) {
                    qw.push(r.below(256) as u8);
                }
            }
        }
        // QR clear so it is answered.
        qw[2] &= 0x7f;
        let on = if r.below(4) == 0 {
            Transport::Tcp
        } else {
            Transport::Udp
        };
        let mut out = vec![0; 70000];
        match s.answer(on, &qw, &mut out, Ask::Never) {
            Outcome::Reply { length } => {
                replies += 1;
                match parse(&out[..length]) {
                    Ok(m) => {
                        if m.id != u16::from_be_bytes([qw[0], qw[1]]) || m.flags & 0x8000 == 0 {
                            bad += 1;
                        }
                        if length > 512 && matches!(on, Transport::Udp) && m.opt().is_none() {
                            println!("oversized UDP reply without OPT: {qw:02x?}");
                            bad += 1;
                        }
                    }
                    Err(e) => {
                        println!("unparsable reply ({e}) to {qw:02x?}");
                        bad += 1;
                    }
                }
            }
            Outcome::Dropped => {
                drops += 1;
                if drops <= 5 {
                    println!("dropped (QR clear, >=12 octets): {qw:02x?}");
                }
            }
            other => panic!("{other:?}"),
        }
    }
    println!("replies {replies} dropped {drops} bad {bad}");
    assert_eq!(bad, 0);
    assert_eq!(drops, 0, "every query with QR clear gets a reply");
}

/// RFC 3597 section 4: a compression pointer in stored RDATA would name
/// whatever sits at its offset in the reply it is copied into. RDATA with
/// a pointer is refused; the same record with the name in line is held.
#[test]
fn rdata_with_a_compression_pointer_is_refused() {
    let mut s = server();
    let z = example(&mut s);
    for (owner, kind, data) in [
        (
            "mail.example.",
            MX,
            vec![0u8, 10, 3, b'm', b'x', b'2', 0xc0, 13],
        ),
        ("alias.example.", CNAME, vec![0xc0u8, 13]),
        (
            "d.example.",
            DNAME,
            vec![6u8, b't', b'a', b'r', b'g', b'e', b't', 0xc0, 13],
        ),
        ("sub.example.", NS, vec![3u8, b'n', b's', b'9', 0xc0, 13]),
    ] {
        let o = name(owner);
        assert!(
            s.add_record(z, &rec(&o, kind, 600, &data)).is_err(),
            "{owner} TYPE {kind} with a pointer is refused"
        );
    }
    let mut mx = vec![0u8, 10];
    mx.extend(name("mx2.example.").wire());
    let o = name("mail.example.");
    s.add_record(z, &rec(&o, MX, 600, &mx)).expect("in line");
    let r = run(&mut s, Transport::Udp, &Q::new("mail.example.", MX).wire()).unwrap();
    assert_eq!(r.answer.len(), 1);
}

#[test]
fn a_fork_answers_from_the_same_zone_and_adds_its_own_records() {
    let mut original = server();
    let zone = example(&mut original);
    let mut fork = original.clone();
    let query = Q::new("fresh.example.", A).wire();
    let owner = name("fresh.example.");
    let address = [192, 0, 2, 81];
    let fresh = || rec(&owner, A, 600, &address);

    original.add_record(zone, &fresh()).expect("room in zone");
    let before = run(&mut fork, Transport::Udp, &query).expect("negative reply");
    assert_eq!(before.rcode(), 3);
    fork.add_record(zone, &fresh())
        .expect("room in the forked zone");

    let after = run(&mut original, Transport::Udp, &query).expect("positive reply");
    let copied = run(&mut fork, Transport::Udp, &query).expect("forked reply");
    assert_eq!(after.rcode(), 0);
    assert_eq!(after.answer.len(), 1);
    assert_eq!(after.answer[0].data, address);
    assert_eq!(after.flags, copied.flags);
    assert_eq!(after.answer, copied.answer);
    assert_eq!(after.authority, copied.authority);
    assert_eq!(after.additional, copied.additional);
}

//! Queries that real clients sent, answered by the server.
//!
//! The datagrams are what `dig`, `host` and `nslookup` of BIND 9.18.39 sent
//! to a UDP socket, unchanged. The replies are read by hickory-proto.

use std::net::Ipv4Addr;

use fictionet_codec::parse::Span;
use fictionet_engine_dns::responder::{
    Arenas, Ask, BlockedRow, Config, Data, Limits, Memory, Outcome, RecordRow, Server, Transport,
    ZoneRow, layout,
};
use fictionet_proto_dns::dns_message::{Name, Record};
use hickory_proto::op::{Message, ResponseCode};
use hickory_proto::rr::{RData, RecordType};

struct Vectors;

impl Memory for Vectors {
    type Zones = Vec<ZoneRow>;
    type Records = Vec<RecordRow>;
    type Blocked = Vec<BlockedRow>;
    type Octets = Vec<u8>;
    type Stage = Vec<u8>;
    type Sections = Vec<Record>;
}

const ORIGIN: &[u8] = b"\x07example\x03com\0";
const NS: &[u8] = b"\x02ns\x07example\x03com\0";
const SOA: &[u8] = b"\x02ns\x07example\x03com\0\x0ahostmaster\x07example\x03com\0\
    \x00\x00\x00\x01\x00\x00\x0e\x10\x00\x00\x02\x58\x00\x01\x51\x80\x00\x00\x01\x2c";

/// A server of `example.com` with the addresses of `ns`, `www` and `mail`.
fn server() -> Server<Vectors> {
    let l = layout(&Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: 1024,
        reply_records: 8,
    });
    let empty = Record {
        name: Name { wire: Span::EMPTY },
        kind: 0,
        class: 0,
        ttl: 0,
        data: Span::EMPTY,
    };
    let arenas = Arenas {
        zones: vec![ZoneRow::EMPTY; l.zones],
        records: vec![RecordRow::EMPTY; l.records],
        blocked: vec![BlockedRow::EMPTY; l.blocked],
        octets: vec![0; l.octets],
        stage: vec![0; l.stage],
        sections: vec![empty; l.sections],
    };
    let mut server = Server::new(Config::new(1232), arenas).unwrap();
    let ns = Data {
        owner: ORIGIN,
        kind: 2,
        ttl: 3600,
        data: NS,
    };
    let zone = server.add_zone(ORIGIN, 1, 3600, SOA, ns).unwrap();
    for (owner, address) in [
        (NS, [192, 0, 2, 1]),
        (b"\x03www\x07example\x03com\0", [192, 0, 2, 80]),
        (b"\x04mail\x07example\x03com\0", [192, 0, 2, 25]),
    ] {
        let record = Data {
            owner,
            kind: 1,
            ttl: 300,
            data: &address,
        };
        server.add_record(zone, record).unwrap();
    }
    server
}

fn octets(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

/// The query, and the reply to it: with the query's ID and question, whole,
/// authoritative, and with an OPT record when the query has one.
fn exchange(hex: &str) -> (Message, Message) {
    let query = octets(hex);
    let mut out = [0; 1232];
    let outcome = server().answer(Transport::Udp, &query, &mut out, Ask::Never);
    let Outcome::Reply { length } = outcome else {
        panic!("{outcome:?}");
    };
    let query = Message::from_vec(&query).unwrap();
    let reply = Message::from_vec(&out[..length]).unwrap();
    assert_eq!(reply.id, query.id);
    assert_eq!(reply.queries, query.queries);
    assert_eq!(reply.edns.is_some(), query.edns.is_some());
    assert!(reply.authoritative && !reply.truncation);
    (query, reply)
}

#[test]
fn an_address_is_found() {
    for (hex, address) in [
        // dig www.example.com
        (
            "09830120000100000000000103777777076578616d706c6503636f6d000001000100002904d000000000000c000a0008d405ef84db15d15c",
            [192, 0, 2, 80],
        ),
        // dig +noedns WWW.Example.COM
        (
            "d9c70120000100000000000003575757074578616d706c6503434f4d0000010001",
            [192, 0, 2, 80],
        ),
        // host www.example.com
        (
            "e0520100000100000000000003777777076578616d706c6503636f6d0000010001",
            [192, 0, 2, 80],
        ),
        // nslookup mail.example.com
        (
            "bd1601000001000000000000046d61696c076578616d706c6503636f6d0000010001",
            [192, 0, 2, 25],
        ),
    ] {
        let (query, reply) = exchange(hex);
        assert_eq!(reply.response_code, ResponseCode::NoError);
        assert_eq!(reply.answers.len(), 1);
        assert_eq!(&reply.answers[0].name, query.queries[0].name());
        assert_eq!(
            reply.answers[0].data,
            RData::A(Ipv4Addr::from(address).into())
        );
    }
}

#[test]
fn a_name_or_type_the_zone_lacks_gets_the_soa() {
    for (hex, code) in [
        // dig +dnssec none.example.com
        (
            "784701200001000000000001046e6f6e65076578616d706c6503636f6d000001000100002904d000008000000c000a000820a32a273d5bad63",
            ResponseCode::NXDomain,
        ),
        // dig +bufsize=512 +norecurse www.example.com AAAA
        (
            "b5650020000100000000000103777777076578616d706c6503636f6d00001c0001000029020000000000000c000a0008c36f869a28f8046d",
            ResponseCode::NoError,
        ),
    ] {
        let (_, reply) = exchange(hex);
        assert_eq!(reply.response_code, code);
        assert!(reply.answers.is_empty());
        assert_eq!(reply.authorities.len(), 1);
        assert_eq!(reply.authorities[0].record_type(), RecordType::SOA);
        assert_eq!(reply.authorities[0].ttl, 300);
    }
}

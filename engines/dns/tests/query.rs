//! The octets of a query, decoded by hickory-proto: the ID, RD, the one
//! question, and the OPT record when EDNS is on; at most 512 octets for the
//! longest name.

use fictionet_engine_dns::query::query_wire;
use fictionet_engine_dns::{Name, Question};
use fictionet_proto_dns::dns_message::Scratch;
use hickory_proto::op::{Message, MessageType, OpCode};
use hickory_proto::rr::RecordType;

fn question(wire: &[u8], qtype: u16) -> Question {
    Question {
        name: Name::from_wire(wire).unwrap(),
        qtype,
        qclass: 1,
    }
}

#[test]
fn a_query_decodes_as_sent() {
    let q = question(b"\x03www\x07example\x03com\x00", 1);
    let mut out = [0u8; 512];
    let mut scratch = Scratch::new();
    let len = query_wire(0x1234, &q, None, &mut scratch, &mut out).unwrap();
    let m = Message::from_vec(&out[..len]).unwrap();
    assert_eq!(m.metadata.id, 0x1234);
    assert_eq!(m.metadata.message_type, MessageType::Query);
    assert_eq!(m.metadata.op_code, OpCode::Query);
    assert!(m.metadata.recursion_desired);
    assert_eq!(m.queries.len(), 1);
    assert_eq!(m.queries[0].query_type(), RecordType::A);
    assert!(m.edns.is_none());

    let len = query_wire(7, &q, Some(1232), &mut scratch, &mut out).unwrap();
    let m = Message::from_vec(&out[..len]).unwrap();
    assert_eq!(m.edns.as_ref().unwrap().max_payload(), 1232);
}

#[test]
fn the_longest_name_with_opt_fits_512_octets() {
    let mut wire = [0u8; 255];
    let mut at = 0;
    while at + 64 < 255 {
        wire[at] = 63;
        at += 64;
    }
    wire[at] = (255 - at - 2) as u8;
    let q = question(&wire, 28);
    let mut out = [0u8; 512];
    let mut scratch = Scratch::new();
    let len = query_wire(1, &q, Some(4096), &mut scratch, &mut out).unwrap();
    assert_eq!(len, 12 + 255 + 4 + 11);
    // Too small a buffer, or a name not ending in the root: nothing.
    assert!(query_wire(1, &q, Some(4096), &mut scratch, &mut out[..100]).is_none());
    let bad = question(b"\x03www", 1);
    assert!(query_wire(1, &bad, None, &mut scratch, &mut out).is_none());
}

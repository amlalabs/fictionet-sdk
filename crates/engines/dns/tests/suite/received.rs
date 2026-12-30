//! Reading a received message, against hickory-proto 0.26.3, which builds each
//! one.

use fictionet_engine_dns::Name;
use fictionet_engine_dns::message::{Message, RECORDS_MOST, ReadError, RecordAt};
use hickory_proto::op::{Message as OtherMessage, MessageType, OpCode, Query};
use hickory_proto::rr::rdata::A;
use hickory_proto::rr::{Name as OtherName, RData, Record as OtherRecord, RecordType};

fn other(text: &str) -> OtherName {
    OtherName::from_ascii(text).expect("a valid name")
}

/// A reply with an address for each owner.
fn addresses(owners: &[OtherName]) -> Vec<u8> {
    let mut message = OtherMessage::new(0x3344, MessageType::Response, OpCode::Query);
    message.add_query(Query::query(owners[0].clone(), RecordType::A));
    for (owner, last) in owners.iter().zip(1..) {
        let address = RData::A(A::new(192, 0, 2, last));
        message.add_answer(OtherRecord::from_rdata(owner.clone(), 300, address));
    }
    message.to_vec().unwrap()
}

/// Whether the first owner in `octets` is the name with this wire form.
fn owner_is(octets: &[u8], wire: &[u8]) -> bool {
    let mut records = [RecordAt::EMPTY; 4];
    let message = Message::read(octets, &mut records).expect("a message");
    let name = Name::from_wire(wire).expect("a name");
    message.is_at(&message.answers()[0], &name)
}

#[test]
fn owners_match_without_ascii_case() {
    // RFC 1035 section 2.3.3 and RFC 4343 section 3: A to Z match a to z,
    // and no other octets fold. hickory-proto name.rs test_cmp_ignore_case.
    let octets = addresses(&[other("WwW.ExAmPlE.CoM.")]);
    assert!(owner_is(&octets, b"\x03www\x07example\x03com\x00"));
    assert!(!owner_is(&octets, b"\x03www\x07example\x03org\x00"));
    assert!(!owner_is(&octets, b"\x03www\x07example\x00"));
    assert!(!owner_is(&octets, b"\x07example\x03com\x00"));

    // '[' (0x5b) and '{' (0x7b) differ by the case bit but are not letters.
    let bracket = OtherName::from_labels([b"a[b".as_slice(), b"example"]).unwrap();
    let octets = addresses(&[bracket]);
    assert!(owner_is(&octets, b"\x03a[b\x07example\x00"));
    assert!(owner_is(&octets, b"\x03A[B\x07EXAMPLE\x00"));
    assert!(!owner_is(&octets, b"\x03a{b\x07example\x00"));
}

#[test]
fn compressed_owners_match_their_names() {
    // RFC 1035 section 4.1.4: an owner that is a pointer, or labels then a
    // pointer, names the name it points to.
    let octets = addresses(&[other("www.example.com."), other("mail.example.com.")]);
    assert!(
        octets.len() < 12 + 21 + 2 * (17 + 14),
        "hickory compressed the owners"
    );
    let mut records = [RecordAt::EMPTY; 4];
    let message = Message::read(&octets, &mut records).expect("a message");
    let www = Name::from_text("WWW.Example.com.").unwrap();
    let mail = Name::from_text("MAIL.example.COM.").unwrap();
    let [first, second] = message.answers() else {
        panic!("two answers");
    };
    assert!(message.is_at(first, &www) && !message.is_at(first, &mail));
    assert!(message.is_at(second, &mail) && !message.is_at(second, &www));
    assert_eq!(message.data(second), [192, 0, 2, 2]);
    assert_eq!(second.ttl_s, 300);
}

#[test]
fn only_one_whole_message_is_read() {
    let octets = addresses(&[other("www.example.com.")]);
    let mut records = [RecordAt::EMPTY; 4];
    for length in 0..octets.len() {
        let read = Message::read(&octets[..length], &mut records);
        assert_eq!(read.err(), Some(ReadError::Malformed), "{length} octets");
    }
    let longer = [&octets[..], &[0]].concat();
    let read = Message::read(&longer, &mut records);
    assert_eq!(read.err(), Some(ReadError::Malformed));
}

#[test]
fn no_message_is_longer_than_65535_octets() {
    // RFC 1035 section 4.2.2: the length of a message is a number of 16 bits.
    for (data, wrong) in [(65_501, None), (65_502, Some(ReadError::Malformed))] {
        let mut message = vec![0; 12];
        message[7] = 2; // ANCOUNT
        message.extend([0, 0xff, 0, 0, 1, 0, 0, 0, 0]);
        message.extend(u16::to_be_bytes(data));
        message.resize(message.len() + data as usize, 0);
        message.extend([0; 11]);
        assert_eq!(message.len() > 65_535, wrong.is_some());
        let mut records = [RecordAt::EMPTY; 2];
        let read = Message::read(&message, &mut records);
        assert_eq!(read.err(), wrong);
    }
}

#[test]
fn a_table_too_short_for_the_records_is_refused() {
    let octets = addresses(&[other("a.example."), other("b.example.")]);
    let read = Message::read(&octets, &mut [RecordAt::EMPTY; 1]).err();
    assert_eq!(read, Some(ReadError::Records { places: 1 }));
    // The most records that 65,535 octets hold: the root as each name, and no
    // data.
    let mut octets = vec![0; 12 + 11 * RECORDS_MOST];
    octets[6..8].copy_from_slice(&(RECORDS_MOST as u16).to_be_bytes());
    for record in octets[12..].chunks_mut(11) {
        record[2] = 99;
    }
    assert!(octets.len() <= 65_535 && octets.len() + 11 > 65_535);
    let mut records = vec![RecordAt::EMPTY; RECORDS_MOST];
    let message = Message::read(&octets, &mut records).expect("a message");
    assert_eq!(message.answers().len(), RECORDS_MOST);
}

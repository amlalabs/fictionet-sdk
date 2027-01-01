//! Retry the same command after the greeting is drained.

use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_imap::{
    Command, Config, Error, Event, Imap, Read, Role, Write,
    proto::{Command as Operation, Request},
};

#[test]
fn a_busy_port_returns_the_tagged_request_without_advancing_time() {
    let mut client = Imap::new(Time::ZERO, Role::Client, Config::default()).unwrap();
    client
        .take_below(
            Time::from_micros(1),
            Read::Data {
                span: Octets::new(b"* OK [CAPABILITY IMAP4rev1] hello\r\n".to_vec()),
            },
        )
        .unwrap();
    let tag = String::from("first");
    let address = tag.as_ptr();
    let request = Command::Send(Request {
        tag,
        command: Operation::Noop,
    });
    let (error, request) = client.take_above(Time::LAST, request).unwrap_err();
    assert_eq!(error, Error::Busy);
    assert!(matches!(&*request, Command::Send(r) if r.tag.as_ptr() == address));
    assert!(matches!(client.give_above(), Some(Event::Reply(_))));
    assert!(client.room_above());
    client.take_above(Time::from_micros(2), *request).unwrap();
    assert!(
        matches!(client.give_below(), Some(Write::Write {span}) if span.bytes() == b"first NOOP\r\n")
    );
    assert_eq!(client.wake(), Some(Time::from_micros(1_800_000_002)));
}

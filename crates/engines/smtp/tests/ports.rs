//! A connection copied with a greeting and a pending read.
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_smtp::{Config, Limits, Read, Role, Smtp, Write};

fn output(server: &mut Smtp) -> Vec<u8> {
    let mut bytes = Vec::new();
    while let Some(Write::Write { span }) = server.give_below() {
        bytes.extend_from_slice(span.bytes());
    }
    bytes
}

#[test]
fn a_busy_input_keeps_the_bytes_and_the_opening_deadline() {
    let limits = Limits {
        segment: 8,
        ..Limits::default()
    };
    let config = Config {
        limits,
        timeout: 50,
        ..Config::default()
    };
    let mut server = Smtp::new(Time::from_micros(100), Role::Server, config).unwrap();
    let initial = Read::Data {
        span: Octets::new(b"EHLO me".to_vec()),
    };
    server.take_below(Time::from_micros(101), initial).unwrap();
    assert!(!server.room_below());

    let bytes = b".test\r\n".to_vec();
    let owner = bytes.as_ptr();
    let end = Read::Data {
        span: Octets::new(bytes),
    };
    let returned = server.take_below(Time::LAST, end).unwrap_err();
    assert!(matches!(&returned, Read::Data {span} if span.bytes().as_ptr() == owner));
    assert_eq!(server.wake(), Some(Time::from_micros(150)));

    let mut other = server.clone();
    let finish = |s: &mut Smtp, rest| {
        assert!(output(s).starts_with(b"220 "));
        assert_eq!(s.wake(), Some(Time::ZERO));
        assert!(s.step(Time::from_micros(102)));
        s.take_below(Time::from_micros(103), rest).unwrap();
        assert_eq!(s.wake(), Some(Time::from_micros(153)));
        output(s)
    };
    let response = finish(&mut server, returned);
    assert!(response.starts_with(b"250-"));
    assert!(other.peer_name().is_none());
    let split = Read::Data {
        span: Octets::new(b".test\r\n".to_vec()),
    };
    assert_eq!(finish(&mut other, split), response);
    assert_eq!(server.peer_name(), Some("me.test"));
    assert_eq!(other.peer_name(), server.peer_name());
}

//! Retry the same command after the greeting is drained.

use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_pop3::{
    Command, Config, Error, Event, Pop3, Read, Role, Write, proto::Command as Request,
};

#[test]
fn a_busy_port_returns_the_user_command_without_advancing_time() {
    let secure = Config {
        secure: true,
        ..Config::default()
    };
    let mut client = Pop3::new(Time::ZERO, Role::Client, secure).unwrap();
    client
        .take_below(
            Time::from_micros(1),
            Read::Data {
                span: Octets::new(b"+OK hello\r\n".to_vec()),
            },
        )
        .unwrap();
    let name = String::from("mrose");
    let address = name.as_ptr();
    let user = Command::Send(Request::User(name));
    let (error, user) = client.take_above(Time::LAST, user).unwrap_err();
    assert_eq!(error, Error::Busy);
    assert!(matches!(&*user, Command::Send(Request::User(s)) if s.as_ptr() == address));
    assert!(matches!(client.give_above(), Some(Event::Reply(..))));
    assert!(client.room_above());
    client.take_above(Time::from_micros(2), *user).unwrap();
    assert!(
        matches!(client.give_below(), Some(Write::Write {span}) if span.bytes() == b"USER mrose\r\n")
    );
    assert_eq!(client.wake(), Some(Time::from_micros(600_000_002)));
}

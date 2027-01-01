//! Public POP3 dialogues.
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_pop3::{
    Command, Config, Entry, Error, Event, Pop3, Read, Role, State, Write,
    proto::{Command as Request, Status},
};
use fictionet_interface_byte_stream::ReceiveEnd;

fn give(s: &mut Pop3, bytes: &[u8]) {
    s.take_below(
        Time::from_micros(1),
        Read::Data {
            span: Octets::new(bytes.to_vec()),
        },
    )
    .unwrap();
}
fn drain(s: &mut Pop3) -> Vec<u8> {
    let mut out = Vec::new();
    while let Some(Write::Write { span }) = s.give_below() {
        out.extend_from_slice(span.bytes());
    }
    out
}
fn send(s: &mut Pop3, cmd: Command) {
    s.take_above(Time::from_micros(1), cmd).unwrap();
}
fn config() -> Config {
    Config {
        secure: true,
        ..Config::default()
    }
}
fn server() -> Pop3 {
    let mut s = Pop3::new(Time::ZERO, Role::Server, config()).unwrap();
    assert!(drain(&mut s).starts_with(b"+OK"));
    s
}
fn open(s: &mut Pop3) {
    give(s, b"USER mrose\r\n");
    assert!(drain(s).starts_with(b"+OK"));
    give(s, b"PASS secret\r\n");
    let Some(Event::Verify(c)) = s.give_above() else {
        panic!()
    };
    assert_eq!(c.username, "mrose");
    assert_eq!(c.password, "secret");
    send(
        s,
        Command::Open(vec![
            Entry {
                uid: "whqtswO00WBw418f9t5JxYwZ".into(),
                octets: 120,
            },
            Entry {
                uid: "QhdPYR:00WBw1Ph7x7".into(),
                octets: 200,
            },
        ]),
    );
    assert!(drain(s).starts_with(b"+OK"));
}

#[test]
fn listing_and_reset_preserve_original_numbers() {
    let mut s = server();
    open(&mut s);
    give(
        &mut s,
        b"STAT\r\nLIST\r\nDELE 1\r\nSTAT\r\nUIDL\r\nRETR 1\r\nRSET\r\nSTAT\r\n",
    );
    assert_eq!(drain(&mut s), b"+OK 2 320\r\n");
    for wanted in [
        b"+OK Listing follows\r\n1 120\r\n2 200\r\n.\r\n".as_slice(),
        b"+OK Marked for deletion\r\n",
        b"+OK 1 200\r\n",
        b"+OK Listing follows\r\n2 QhdPYR:00WBw1Ph7x7\r\n.\r\n",
        b"-ERR Invalid command or message\r\n",
        b"+OK Reset\r\n",
        b"+OK 2 320\r\n",
    ] {
        assert_eq!(s.wake(), Some(Time::ZERO));
        assert!(s.step(Time::from_micros(2)));
        assert_eq!(drain(&mut s), wanted);
    }
}

#[test]
fn only_quit_in_transaction_commits_and_clones_diverge() {
    let mut s = server();
    open(&mut s);
    give(&mut s, b"DELE 1\r\n");
    drain(&mut s);
    give(&mut s, b"DE");
    let mut copy = s.clone();
    for p in [&mut s, &mut copy] {
        give(p, b"LE 2\r\n");
        assert_eq!(drain(p), b"+OK Marked for deletion\r\n");
        assert_eq!(p.wake(), Some(Time::from_micros(600_000_001)));
    }
    s.take_below(Time::from_micros(3), Read::Ended(ReceiveEnd::Truncated))
        .unwrap();
    assert!(matches!(s.give_above(), Some(Event::Closed)));
    assert!(s.give_above().is_none());
    assert_eq!(copy.state(), State::Transaction);
    give(&mut copy, b"QUIT\r\n");
    let Some(Event::Update(marks)) = copy.give_above() else {
        panic!()
    };
    assert_eq!(marks, [1, 2]);
    assert!(copy.give_below().is_none());
    send(&mut copy, Command::Updated(false));
    assert!(drain(&mut copy).starts_with(b"-ERR"));
    assert_eq!(copy.state(), State::Closed);
}

#[test]
fn stls_discards_buffered_commands_and_partial_authentication() {
    let mut s = Pop3::new(Time::ZERO, Role::Server, Config::default()).unwrap();
    drain(&mut s);
    give(&mut s, b"CAPA\r\n");
    let caps = String::from_utf8(drain(&mut s)).unwrap();
    assert!(caps.contains("STLS"));
    assert!(!caps.contains("USER"));
    assert!(!caps.contains("PLAIN"));
    give(&mut s, b"AUTH PLAIN dGVzdAB0ZXN0AHRlc3Q=\r\n");
    assert!(drain(&mut s).starts_with(b"-ERR"));
    give(&mut s, b"STLS\r\nUSER injected\r\nPASS bad\r\n");
    assert!(!s.room_below());
    assert!(drain(&mut s).starts_with(b"+OK"));
    assert!(matches!(s.give_above(), Some(Event::StartTls)));
    send(&mut s, Command::Tls(true));
    assert!(!s.step(Time::from_micros(3)));
    give(&mut s, b"PASS bad\r\n");
    assert!(drain(&mut s).starts_with(b"-ERR"));
    assert!(s.give_above().is_none());
    open(&mut s);
}

#[test]
fn sasl_initial_and_solicited_responses_and_cancellation() {
    let mut s = server();
    give(&mut s, b"AUTH PLAIN\r\n");
    assert_eq!(drain(&mut s), b"+ \r\n");
    let mut other = s.clone();
    give(&mut other, b"*\r\n");
    assert!(drain(&mut other).starts_with(b"-ERR"));
    give(&mut other, b"AUTH PLAIN dGVzdAB0ZXN0AHRlc3Q=\r\n");
    give(&mut s, b"dGVzdAB0ZXN0AHRlc3Q=\r\n");
    for p in [&mut s, &mut other] {
        let Some(Event::Verify(c)) = p.give_above() else {
            panic!()
        };
        assert_eq!(c.username, "test");
        send(p, Command::Open(vec![]));
        drain(p);
        give(p, b"AUTH PLAIN\r\n");
        assert!(drain(p).starts_with(b"-ERR"));
    }
}

#[test]
fn pop_client_receives_a_split_dot_and_preserves_binary_octets() {
    let mut c = Pop3::new(Time::ZERO, Role::Client, config()).unwrap();
    give(&mut c, b"+OK ready\r\n");
    c.give_above();
    for cmd in [Request::User("u".into()), Request::Pass("p".into())] {
        send(&mut c, Command::Send(cmd));
        drain(&mut c);
        give(&mut c, b"+OK welcome\r\n");
        c.give_above();
    }
    send(&mut c, Command::Send(Request::Top(1, 1)));
    assert_eq!(drain(&mut c), b"TOP 1 1\r\n");
    give(&mut c, b"+OK follows\r\nX: y\r\n\r\n.");
    let mut copy = c.clone();
    for p in [&mut c, &mut copy] {
        give(p, b".\xff\r\n.\r\n");
        let Some(Event::Reply(Status::Ok(_), Some(b))) = p.give_above() else {
            panic!()
        };
        assert_eq!(b, b"X: y\r\n\r\n.\xff\r\n");
    }
}

#[test]
fn client_refuses_cleartext_and_forgets_pre_tls_capabilities() {
    let mut c = Pop3::new(Time::ZERO, Role::Client, Config::default()).unwrap();
    give(&mut c, b"+OK ready\r\n");
    c.give_above();
    send(&mut c, Command::Send(Request::Capa));
    drain(&mut c);
    give(&mut c, b"+OK list\r\nSTLS\r\nSASL PLAIN\r\n.\r\n");
    c.give_above();
    assert_eq!(c.capabilities(), ["STLS", "SASL PLAIN"]);
    for r in [
        Request::User("u".into()),
        Request::Auth("PLAIN".into(), None),
    ] {
        assert_eq!(
            c.take_above(Time::from_micros(1), Command::Send(r))
                .unwrap_err()
                .0,
            Error::State
        );
    }
    send(&mut c, Command::Send(Request::Stls));
    drain(&mut c);
    give(&mut c, b"+OK switch\r\n+OK forged\r\n");
    assert!(matches!(c.give_above(), Some(Event::Reply(..))));
    assert!(matches!(c.give_above(), Some(Event::StartTls)));
    send(&mut c, Command::Tls(true));
    assert!(!c.step(Time::from_micros(1)));
    assert_eq!(c.capabilities(), [] as [String; 0]);
}

#[test]
fn malformed_message_cannot_inject_a_second_reply() {
    let mut s = server();
    give(&mut s, b"AUTH PLAIN dGVzdAB0ZXN0AHRlc3Q=\r\n");
    s.give_above();
    let bad = b"\r\nbad\n.\r\n+OK\r\n";
    send(
        &mut s,
        Command::Open(vec![Entry {
            uid: "1".into(),
            octets: bad.len() as u64,
        }]),
    );
    drain(&mut s);
    give(&mut s, b"RETR 1\r\n");
    assert!(matches!(s.give_above(), Some(Event::Retrieve(1, None))));
    let (_, refused) = s
        .take_above(Time::from_micros(1), Command::Message(bad.to_vec()))
        .unwrap_err();
    assert!(matches!(*refused, Command::Message(bytes) if bytes == bad));
    assert!(s.give_below().is_none());
    send(&mut s, Command::Reject);
    assert!(drain(&mut s).starts_with(b"-ERR"));
    give(&mut s, b"DELE 1\nQUIT\r\n");
    assert!(matches!(s.give_above(), Some(Event::Closed)));
}

#[test]
fn timeout_discards_deletion_marks() {
    let mut s = server();
    open(&mut s);
    give(&mut s, b"DELE 1\r\n");
    drain(&mut s);
    assert!(s.step(Time::from_micros(600_000_001)));
    assert!(matches!(s.give_above(), Some(Event::Closed)));
    assert!(matches!(s.give_below(), Some(Write::Close)));
}

#[test]
fn long_auth_initial_response_waits_for_an_empty_challenge() {
    let mut c = Pop3::new(Time::ZERO, Role::Client, config()).unwrap();
    give(&mut c, b"+OK ready\r\n");
    c.give_above();
    send(&mut c, Command::Send(Request::Capa));
    assert_eq!(drain(&mut c), b"CAPA\r\n");
    give(&mut c, b"+OK capabilities\r\nSASL PLAIN\r\n.\r\n");
    c.give_above();
    send(
        &mut c,
        Command::Send(Request::Auth("PLAIN".into(), Some(vec![0; 192]))),
    );
    assert_eq!(drain(&mut c), b"AUTH PLAIN\r\n");
    let mut other = c.clone();
    give(&mut c, b"+ \r\n");
    give(&mut other, b"+ \r\n");
    let line = drain(&mut c);
    assert_eq!(line, drain(&mut other));
    assert_eq!(line, format!("{}\r\n", "A".repeat(256)).as_bytes());
    give(&mut c, b"+OK locked\r\n");
    give(&mut other, b"-ERR no\r\n");
    assert_eq!(c.state(), State::Transaction);
    assert_eq!(other.state(), State::Authorization);
}

#[test]
fn the_update_after_retrieving_and_deleting_two_messages() {
    let mut s = server();
    open(&mut s);
    give(&mut s, b"STAT\r\n");
    assert_eq!(drain(&mut s), b"+OK 2 320\r\n");
    give(&mut s, b"LIST\r\n");
    assert_eq!(
        drain(&mut s),
        b"+OK Listing follows\r\n1 120\r\n2 200\r\n.\r\n"
    );
    for (n, size) in [(1, 120), (2, 200)] {
        give(&mut s, format!("RETR {n}\r\n").as_bytes());
        assert!(matches!(s.give_above(), Some(Event::Retrieve(id, None)) if id == n));
        let bytes = format!("\r\n{}\r\n", "x".repeat(size - 4));
        send(&mut s, Command::Message(bytes.as_bytes().to_vec()));
        assert_eq!(
            drain(&mut s),
            format!("+OK Message follows\r\n{bytes}.\r\n").as_bytes()
        );
        give(&mut s, format!("DELE {n}\r\n").as_bytes());
        assert!(drain(&mut s).starts_with(b"+OK "));
    }
    give(&mut s, b"QUIT\r\n");
    assert!(matches!(s.give_above(), Some(Event::Update(marked)) if marked == [1,2]));
    send(&mut s, Command::Updated(true));
    assert!(drain(&mut s).starts_with(b"+OK "));
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn the_client_stops_at_a_header_overflow_before_the_dot() {
    let mut cfg = config();
    cfg.limits.headers = 6;
    let mut c = Pop3::new(Time::ZERO, Role::Client, cfg).unwrap();
    give(&mut c, b"+OK ready\r\n");
    c.give_above();
    for cmd in [
        Request::User("mrose".into()),
        Request::Pass("secret".into()),
    ] {
        send(&mut c, Command::Send(cmd));
        drain(&mut c);
        give(&mut c, b"+OK done\r\n");
        c.give_above();
    }
    send(&mut c, Command::Send(Request::Retr(1)));
    drain(&mut c);
    give(&mut c, b"+OK mail\r\nX: x\r\n\r\n.\r\n+OK extra\r\n");
    assert!(matches!(c.give_above(), Some(Event::Closed)));
    assert_eq!(c.state(), State::Closed);
    assert!(!c.step(Time::from_micros(1)));
}

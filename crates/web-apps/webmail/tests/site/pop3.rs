//! The maildrop seen over a POP3 connection, including a fork after DELE.
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_pop3::{Config, Event, Pop3, Read, Role, Write};
use fictionet_web_app_webmail::{Webmail, pop3::Session};

const USER: &str = "reader@example.test";
const MAIL: &[u8] = b"From: a@example.test\r\nSubject: Old\r\n\r\n.first\r\n";

fn drain(server: &mut Pop3) -> Vec<u8> {
    let mut bytes = Vec::new();
    while let Some(Write::Write { span }) = server.give_below() {
        bytes.extend_from_slice(span.bytes());
    }
    bytes
}

fn send(server: &mut Pop3, line: &[u8]) {
    server
        .take_below(
            Time::from_micros(1),
            Read::Data {
                span: Octets::new(line.to_vec()),
            },
        )
        .unwrap();
}

fn exchange(server: &mut Pop3, session: &mut Session, mail: &mut Webmail, line: &[u8]) -> Vec<u8> {
    send(server, line);
    while let Some(event) = server.give_above() {
        if let Some(command) = session.answer(mail, event) {
            server.take_above(Time::from_micros(1), command).unwrap();
        }
    }
    drain(server)
}

fn connect(mail: &mut Webmail, success: bool) -> (Pop3, Session) {
    let mut server = Pop3::new(
        Time::ZERO,
        Role::Server,
        Config {
            secure: true,
            ..Config::default()
        },
    )
    .unwrap();
    let mut session = Session::default();
    assert!(drain(&mut server).starts_with(b"+OK"));
    send(&mut server, b"USER reader@example.test\r\n");
    assert_eq!(drain(&mut server), b"+OK Send password\r\n");
    let reply = exchange(&mut server, &mut session, mail, b"PASS sample\r\n");
    if success {
        assert_eq!(reply, b"+OK Maildrop locked\r\n");
    } else {
        assert_eq!(reply, b"-ERR Request failed\r\n");
    }
    (server, session)
}

#[test]
fn retrieval_uses_the_snapshot_and_only_update_removes_a_letter() {
    let mut mail = Webmail::default();
    mail.add_account(USER, "sample").unwrap();
    let first = mail.deliver(USER, MAIL.to_vec()).unwrap();
    let (mut server, mut session) = connect(&mut mail, true);
    connect(&mut mail, false);
    let next = mail
        .deliver(
            USER,
            b"From: b@example.test\r\nSubject: New\r\n\r\nsecond\r\n".to_vec(),
        )
        .unwrap();
    let mut command = |line: &[u8]| exchange(&mut server, &mut session, &mut mail, line);
    assert_eq!(
        command(b"STAT\r\n"),
        format!("+OK 1 {}\r\n", MAIL.len()).as_bytes()
    );
    assert_eq!(
        command(b"UIDL 1\r\n"),
        format!("+OK 1 {first}\r\n").as_bytes()
    );
    assert_eq!(
        command(b"RETR 1\r\n"),
        b"+OK Message follows\r\nFrom: a@example.test\r\nSubject: Old\r\n\r\n..first\r\n.\r\n"
    );
    assert_eq!(command(b"DELE 1\r\n"), b"+OK Marked for deletion\r\n");
    assert!(mail.letter(USER, first).is_some());
    let (mut branch, mut other, mut other_mail) = (server.clone(), session.clone(), mail.clone());
    send(&mut server, b"QUIT\r\n");
    let event = server.give_above().unwrap();
    assert!(matches!(&event,Event::Update(ids) if ids == &[1]));
    assert!(mail.letter(USER, first).is_some());
    server
        .take_above(
            Time::from_micros(1),
            session.answer(&mut mail, event).unwrap(),
        )
        .unwrap();
    assert_eq!(drain(&mut server), b"+OK Goodbye\r\n");
    assert!(mail.letter(USER, first).is_none());
    assert!(mail.letter(USER, next).is_some());
    let (mut again, mut reopened) = connect(&mut mail, true);
    assert_eq!(
        exchange(&mut again, &mut reopened, &mut mail, b"UIDL 1\r\n"),
        format!("+OK 1 {next}\r\n").as_bytes()
    );
    assert_eq!(
        exchange(&mut branch, &mut other, &mut other_mail, b"RSET\r\n"),
        b"+OK Reset\r\n"
    );
    assert_eq!(
        exchange(&mut branch, &mut other, &mut other_mail, b"QUIT\r\n"),
        b"+OK Goodbye\r\n"
    );
    assert_eq!(other_mail.inbox(USER).count(), 2);
    assert_eq!(other_mail.letter(USER, first).unwrap().raw.as_ref(), MAIL);
}

#[test]
fn disconnect_releases_the_maildrop_without_applying_marks() {
    let mut mail = Webmail::default();
    mail.add_account(USER, "sample").unwrap();
    mail.deliver(USER, MAIL.to_vec()).unwrap();
    let (mut server, mut session) = connect(&mut mail, true);
    assert_eq!(
        exchange(&mut server, &mut session, &mut mail, b"DELE 1\r\n"),
        b"+OK Marked for deletion\r\n"
    );
    assert!(server.step(server.wake().unwrap()));
    let event = server.give_above().unwrap();
    assert!(matches!(&event, Event::Closed));
    assert!(session.answer(&mut mail, event).is_none());
    assert_eq!(mail.inbox(USER).count(), 1);
    connect(&mut mail, true);
}

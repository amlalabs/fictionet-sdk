//! Read delivered messages through a server engine and fork a selected session.
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_imap::{Config, Imap, Read, Role, State, Write};
use fictionet_web_app_webmail::{Webmail, imap::Session};

const USER: &str = "reader@example.test";
const FIRST: &[u8] = b"From: a@example.test\r\nSubject: Old\r\n\r\n.first\r\n";

fn drain(server: &mut Imap, bytes: &mut Vec<u8>) {
    while let Some(Write::Write { span }) = server.give_below() {
        bytes.extend_from_slice(span.bytes());
    }
}

fn exchange(server: &mut Imap, session: &mut Session, mail: &Webmail, line: &[u8]) -> Vec<u8> {
    server
        .take_below(
            Time::from_micros(1),
            Read::Data {
                span: Octets::new(line.to_vec()),
            },
        )
        .unwrap();
    let mut output = Vec::new();
    drain(server, &mut output);
    while let Some(event) = server.give_above() {
        for command in session.answer(mail, server.enabled(), event) {
            server.take_above(Time::from_micros(1), command).unwrap();
            drain(server, &mut output);
        }
    }
    output
}

fn connect(mail: &Webmail) -> (Imap, Session) {
    connect_as(mail, USER, "sample")
}

fn connect_as(mail: &Webmail, user: &str, password: &str) -> (Imap, Session) {
    let mut server = Imap::new(
        Time::ZERO,
        Role::Server,
        Config {
            secure: true,
            ..Config::default()
        },
    )
    .unwrap();
    let mut greeting = Vec::new();
    drain(&mut server, &mut greeting);
    assert!(greeting.starts_with(b"* OK"));
    let mut session = Session::default();
    let mut run = |line: &[u8]| exchange(&mut server, &mut session, mail, line);
    assert!(run(b"bad LOGIN \"reader@example.test\" wrong\r\n").starts_with(b"bad NO"));
    assert!(run(b"early SELECT INBOX\r\n").starts_with(b"early BAD"));
    let login = format!("a LOGIN \"{user}\" {password}\r\n");
    assert!(run(login.as_bytes()).starts_with(b"a OK"));
    (server, session)
}

#[test]
fn read_only_selection_returns_the_delivered_octets_in_a_counted_literal() {
    let mut mail = Webmail::default();
    mail.add_account(USER, "sample").unwrap();
    let uid = mail.deliver(USER, FIRST.to_vec()).unwrap();
    let (mut server, mut session) = connect(&mail);
    let reply = exchange(&mut server, &mut session, &mail, b"b SELECT inbox\r\n");
    let reply = String::from_utf8(reply).unwrap();
    assert!(reply.contains("* 1 EXISTS\r\n"));
    assert!(reply.contains("* 0 RECENT\r\n"));
    assert!(reply.contains("* OK [UNSEEN 1]"));
    assert!(reply.contains("b OK [READ-ONLY]"));
    assert_eq!(server.state(), State::Selected(true));
    assert_eq!(server.mailbox().uid_next, Some(uid + 1));
    assert_eq!(server.mailbox().uid_validity, Some(1));
    assert_eq!(server.mailbox().permanent, Some(Vec::new()));
    let reply = exchange(
        &mut server,
        &mut session,
        &mail,
        b"c UID FETCH 1:* (FLAGS RFC822.SIZE BODY.PEEK[])\r\n",
    );
    let mut expected = format!(
        "* 1 FETCH (UID {uid} FLAGS () RFC822.SIZE {0} BODY[] {{{0}}}\r\n",
        FIRST.len()
    )
    .into_bytes();
    expected.extend_from_slice(FIRST);
    expected.extend_from_slice(b")\r\nc OK Completed\r\n");
    assert_eq!(reply, expected);
    assert!(!mail.letter(USER, uid).unwrap().seen);
}

#[test]
fn forks_reselect_independently_and_fetch_by_sequence_or_uid() {
    let mut mail = Webmail::default();
    mail.add_account(USER, "sample").unwrap();
    mail.deliver(USER, FIRST.to_vec()).unwrap();
    let (mut server, mut session) = connect(&mail);
    assert!(
        exchange(
            &mut server,
            &mut session,
            &mail,
            b"b ENABLE IMAP4rev2 CONDSTORE\r\n"
        )
        .starts_with(b"* ENABLED")
    );
    let reply = exchange(&mut server, &mut session, &mail, b"c EXAMINE INBOX\r\n");
    assert_eq!(server.mailbox().name.as_deref(), Some("INBOX"));
    assert!(server.mailbox().no_mod_seq);
    assert!(!String::from_utf8(reply).unwrap().contains("RECENT"));
    let (mut branch, mut other, mut other_mail) = (server.clone(), session.clone(), mail.clone());
    let second = other_mail
        .deliver(
            USER,
            b"From: b@example.test\r\n\r\nonly in the copy\r\n".to_vec(),
        )
        .unwrap();
    let mut run = |line: &[u8]| exchange(&mut branch, &mut other, &other_mail, line);
    assert_eq!(
        run(b"d FETCH * UID\r\n"),
        b"* 1 FETCH (UID 1)\r\nd OK Completed\r\n"
    );
    assert!(
        String::from_utf8(run(b"e SELECT INBOX\r\n"))
            .unwrap()
            .contains("* 2 EXISTS\r\n")
    );
    assert_eq!(
        run(b"f FETCH * UID\r\n"),
        format!("* 2 FETCH (UID {second})\r\nf OK Completed\r\n").as_bytes()
    );
    assert_eq!(
        run(b"g UID FETCH *:1 UID\r\n"),
        format!("* 1 FETCH (UID 1)\r\n* 2 FETCH (UID {second})\r\ng OK Completed\r\n").as_bytes()
    );
    assert_eq!(
        exchange(&mut server, &mut session, &mail, b"h FETCH * UID\r\n"),
        b"* 1 FETCH (UID 1)\r\nh OK Completed\r\n"
    );
    assert_eq!(mail.inbox(USER).count(), 1);
}

#[test]
fn sequence_numbers_skip_archived_letters_and_the_inbox_has_no_modification_history() {
    let mut mail = Webmail::default();
    mail.add_account(USER, "sample").unwrap();
    let archived = mail.deliver(USER, FIRST.to_vec()).unwrap();
    mail.file(USER, archived, fictionet_web_app_webmail::Folder::Archive)
        .unwrap();
    let current = mail
        .deliver(USER, b"From: b@example.test\r\n\r\nsecond\r\n".to_vec())
        .unwrap();
    let (mut server, mut session) = connect(&mail);
    let mut run = |line: &[u8]| exchange(&mut server, &mut session, &mail, line);
    assert!(
        String::from_utf8(run(b"b SELECT INBOX\r\n"))
            .unwrap()
            .contains("* OK [NOMODSEQ]")
    );
    assert!(run(b"c FETCH 1 MODSEQ\r\n").starts_with(b"c BAD"));
    assert_eq!(run(b"d UID FETCH 1 UID\r\n"), b"d OK Completed\r\n");
    assert_eq!(
        run(b"e FETCH 1 UID\r\n"),
        format!("* 1 FETCH (UID {current})\r\ne OK Completed\r\n").as_bytes()
    );
}

pub fn check_first_message(mail: &Webmail, user: &str, password: &str, bytes: &[u8]) {
    let (mut imap, mut session) = connect_as(mail, user, password);
    let selected = exchange(&mut imap, &mut session, mail, b"b EXAMINE INBOX\r\n");
    assert!(selected.windows(10).any(|s| s == b"* 1 EXISTS"));
    let data = exchange(&mut imap, &mut session, mail, b"c FETCH 1 BODY.PEEK[]\r\n");
    assert!(data.windows(bytes.len()).any(|part| part == bytes));
    assert!(data.ends_with(b"c OK Completed\r\n"));
}

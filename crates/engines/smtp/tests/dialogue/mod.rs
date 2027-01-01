//! SMTP conversations from the examples and local delivery variants.
use super::{
    Command, Config, Event, Mail, Message, Recipient, Role, Service, Smtp, Stage, Transfer, accept,
    begin, endpoint, input, output, pair, reject, respond,
};
use fictionet_proto_smtp::{Mx, exchangers};

fn exchange(c: &mut Smtp, command: &[u8], reply: &[u8]) {
    assert_eq!(output(c), command);
    input(c, reply);
}

fn greeting() -> Smtp {
    let mut c = endpoint(
        Role::Client,
        Config {
            name: "bar.com".into(),
            ..Config::default()
        },
    );
    input(
        &mut c,
        b"220 foo.com Simple Mail Transfer Service Ready\r\n",
    );
    exchange(
        &mut c,
        b"EHLO bar.com\r\n",
        b"250-foo.com greets bar.com\r\n250-8BITMIME\r\n250-SIZE\r\n250-DSN\r\n250 HELP\r\n",
    );
    assert!(matches!(c.give_above(), Some(Event::Ready(_))));
    c
}

fn finish(c: &mut Smtp) {
    respond(c, Command::Quit);
    exchange(
        c,
        b"QUIT\r\n",
        b"221 foo.com Service closing transmission channel\r\n",
    );
    assert!(matches!(c.give_above(),Some(Event::Reply(r)) if r.code==221));
    assert!(matches!(c.give_above(), Some(Event::Closed(_))));
}

fn submit(c: &mut Smtp, from: &str, recipients: &[&str], bytes: &[u8]) {
    let mut to = Vec::new();
    for name in recipients {
        to.push(Recipient {
            to: (*name).into(),
            ..Recipient::default()
        });
    }
    let m = Message {
        mail: Mail {
            from: from.into(),
            ..Mail::default()
        },
        recipients: to,
        bytes: bytes.to_vec(),
    };
    respond(c, Command::Send(Box::new(m), Transfer::Data));
    exchange(
        c,
        format!("MAIL FROM:<{from}>\r\n").as_bytes(),
        b"250 OK\r\n",
    );
}

fn content(c: &mut Smtp) {
    exchange(
        c,
        b"DATA\r\n",
        b"354 Start mail input; end with <CRLF>.<CRLF>\r\n",
    );
    exchange(
        c,
        b"Blah blah blah...\r\n...etc. etc. etc.\r\n.\r\n",
        b"250 OK\r\n",
    );
}

#[test]
fn typical_transaction_keeps_both_successful_recipients() {
    let mut c = greeting();
    submit(
        &mut c,
        "Smith@bar.com",
        &["Jones@foo.com", "Green@foo.com", "Brown@foo.com"],
        b"Blah blah blah...\r\n..etc. etc. etc.\r\n",
    );
    exchange(&mut c, b"RCPT TO:<Jones@foo.com>\r\n", b"250 OK\r\n");
    exchange(
        &mut c,
        b"RCPT TO:<Green@foo.com>\r\n",
        b"550 No such user here\r\n",
    );
    exchange(&mut c, b"RCPT TO:<Brown@foo.com>\r\n", b"250 OK\r\n");
    content(&mut c);
    let Some(Event::Results(r)) = c.give_above() else {
        panic!()
    };
    assert_eq!(r.len(), 3);
    assert_eq!(r[0].stage, Stage::Message);
    assert_eq!(r[1].stage, Stage::Recipient);
    assert_eq!(r[1].reply.as_ref().unwrap().code, 550);
    assert_eq!(r[2].stage, Stage::Message);
    finish(&mut c);
}

#[test]
fn aborted_transaction_discards_the_accepted_recipient() {
    let mut s = endpoint(
        Role::Server,
        Config {
            name: "foo.com".into(),
            ..Config::default()
        },
    );
    output(&mut s);
    input(&mut s, b"EHLO bar.com\r\n");
    assert!(output(&mut s).starts_with(b"250-foo.com"));
    begin(&mut s);
    input(&mut s, b"RCPT TO:<Green@foo.com>\r\n");
    assert!(matches!(s.give_above(), Some(Event::Recipient(_))));
    respond(&mut s, Command::Decide(reject()));
    assert!(output(&mut s).starts_with(b"550 "));
    input(&mut s, b"RSET\r\n");
    assert!(output(&mut s).starts_with(b"250 "));
    let mut probe = s.clone();
    input(&mut probe, b"DATA\r\n");
    assert!(output(&mut probe).starts_with(b"503 "));
    input(&mut s, b"QUIT\r\n");
    assert!(output(&mut s).starts_with(b"221 "));
}

#[test]
fn relay_skips_its_own_mx_and_forwards_the_trace() {
    let mut records = [
        Mx {
            host: "xyz.com",
            preference: 10,
            local: false,
            rank: 3,
        },
        Mx {
            host: "foo.com",
            preference: 20,
            local: false,
            rank: 1,
        },
    ];
    assert_eq!(
        exchangers("XYZ.COM", &records).unwrap(),
        ["xyz.com", "foo.com"]
    );
    records[1].local = true;
    assert_eq!(exchangers("XYZ.COM", &records).unwrap(), ["xyz.com"]);
    let message = concat!(
        "Date: Thu, 21 May 1998 05:33:29 -0700\r\n",
        "From: John Q. Public <JQP@bar.com>\r\n",
        "Subject: The Next Meeting of the Board\r\n",
        "To: Jones@xyz.com\r\n\r\nBill:\r\n",
        "The next meeting of the board of directors will be\r\non Tuesday.\r\nJohn.\r\n"
    );
    let mut first = greeting();
    let mut second = endpoint(
        Role::Client,
        Config {
            name: "foo.com".into(),
            ..Config::default()
        },
    );
    input(
        &mut second,
        b"220 xyz.com Simple Mail Transfer Service Ready\r\n",
    );
    exchange(
        &mut second,
        b"EHLO foo.com\r\n",
        b"250 xyz.com is on the air\r\n",
    );
    assert!(matches!(second.give_above(), Some(Event::Ready(_))));
    let trace = "Received: from bar.com by foo.com ; Thu, 21 May 1998\r\n    05:33:29 -0700\r\n";
    for (c, prefix) in [(&mut first, ""), (&mut second, trace)] {
        let bytes = format!("{prefix}{message}");
        submit(c, "JQP@bar.com", &["Jones@XYZ.COM"], bytes.as_bytes());
        exchange(c, b"RCPT TO:<Jones@XYZ.COM>\r\n", b"250 OK\r\n");
        exchange(
            c,
            b"DATA\r\n",
            b"354 Start mail input; end with <CRLF>.<CRLF>\r\n",
        );
        exchange(c, format!("{bytes}.\r\n").as_bytes(), b"250 OK\r\n");
        assert!(
            matches!(c.give_above(),Some(Event::Results(r)) if r[0].reply.as_ref().unwrap().code==250)
        );
        finish(c);
    }
}

#[test]
fn verification_preserves_the_returned_mailbox() {
    let mut c = greeting();
    respond(&mut c, Command::Verify("Crispin".into()));
    exchange(
        &mut c,
        b"VRFY Crispin\r\n",
        b"250 Mark Crispin <Admin.MRC@foo.com>\r\n",
    );
    assert!(
        matches!(c.give_above(),Some(Event::Reply(r)) if r.text=="Mark Crispin <Admin.MRC@foo.com>")
    );
    submit(
        &mut c,
        "EAK@bar.com",
        &["Admin.MRC@foo.com"],
        b"Blah blah blah...\r\n..etc. etc. etc.\r\n",
    );
    exchange(&mut c, b"RCPT TO:<Admin.MRC@foo.com>\r\n", b"250 OK\r\n");
    content(&mut c);
    assert!(
        matches!(c.give_above(),Some(Event::Results(r)) if r[0].reply.as_ref().unwrap().code==250)
    );
    finish(&mut c);
}

#[test]
fn international_verification_requests_a_utf8_reply() {
    let (mut c, _) = pair(Service::Smtp);
    respond(&mut c, Command::Verify("世界".into()));
    exchange(
        &mut c,
        "VRFY 世界 SMTPUTF8\r\n".as_bytes(),
        "250 2.1.5\t世界@example.com\r\n".as_bytes(),
    );
    assert!(
        matches!(c.give_above(), Some(Event::Reply(r)) if r.text.ends_with("世界@example.com"))
    );
}

#[test]
fn local_last_chunk_without_a_recipient_has_no_replies() {
    let (_, mut s) = pair(Service::Lmtp);
    input(&mut s, b"MAIL FROM:<>\r\n");
    assert!(matches!(s.give_above(), Some(Event::Sender(_))));
    accept(&mut s);
    input(&mut s, b"BDAT 6 LAST\r\nQUIT\r\nRSET\r\n");
    assert_eq!(output(&mut s), b"250 2.0.0 OK\r\n");
}

#[test]
fn submission_accepts_a_null_return_but_checks_group_members() {
    let (_, mut s) = pair(Service::Submission);
    input(&mut s, b"AUTH PLAIN dGVzdAB0ZXN0ADEyMzQ=\r\n");
    assert!(matches!(s.give_above(), Some(Event::Verify(_))));
    respond(&mut s, Command::Verified(true));
    assert!(matches!(s.give_above(), Some(Event::Authenticated)));
    assert!(output(&mut s).starts_with(b"235 "));
    input(&mut s, b"MAIL FROM:<>\r\nRCPT TO:<postmaster>\r\nDATA\r\n");
    assert!(matches!(s.give_above(),Some(Event::Sender(m)) if m.from.is_empty()));
    accept(&mut s);
    assert!(matches!(s.give_above(), Some(Event::Recipient(_))));
    respond(&mut s, Command::Decide(super::Decision::Accept));
    assert_eq!(
        output(&mut s),
        b"250 2.0.0 OK\r\n354 End with <CRLF>.<CRLF>\r\n"
    );
    let mut good = s.clone();
    input(
        &mut s,
        b"To: Team: a@example.com, b@local;\r\n\r\nbody\r\n.\r\n",
    );
    assert!(output(&mut s).starts_with(b"554 "));
    assert!(s.give_above().is_none());
    input(
        &mut good,
        b"To: Team: a@example.com, b@example.com;\r\n\r\nbody\r\n.\r\n",
    );
    assert!(matches!(good.give_above(), Some(Event::Message(_))));
}

#[test]
fn eight_bit_body_permission_does_not_cover_enclosed_headers() {
    let (mut c, mut s) = pair(Service::Smtp);
    let bytes = "Content-Type: multipart / mixed; boundary=parts\r\n\r\n--parts\r\nContent-Type: message/rfc822\r\n\r\nSubject: 日本語\r\n\r\nbody\r\n--parts--\r\n";
    let mut m = Message {
        mail: Mail::parse("MAIL FROM:<> BODY=8BITMIME").unwrap(),
        recipients: vec![Recipient::parse("RCPT TO:<postmaster>").unwrap()],
        bytes: bytes.as_bytes().to_vec(),
    };
    let send = Command::Send(Box::new(m.clone()), Transfer::Data);
    assert!(matches!(
        c.take_above(super::Time::from_micros(1), send),
        Err((super::Refusal::Invalid, _))
    ));
    assert_eq!(output(&mut c), b"");
    m.mail.utf8 = true;
    respond(&mut c, Command::Send(Box::new(m), Transfer::Data));
    assert!(output(&mut c).starts_with(b"MAIL FROM:<> BODY=8BITMIME SMTPUTF8\r\n"));
    input(
        &mut s,
        b"MAIL FROM:<> BODY=8BITMIME\r\nRCPT TO:<postmaster>\r\n",
    );
    assert!(matches!(s.give_above(), Some(Event::Sender(_))));
    accept(&mut s);
    assert!(matches!(s.give_above(), Some(Event::Recipient(_))));
    accept(&mut s);
    input(
        &mut s,
        format!("BDAT {} LAST\r\n{bytes}", bytes.len()).as_bytes(),
    );
    assert!(output(&mut s).starts_with(b"554 "));
    assert!(s.give_above().is_none());
}

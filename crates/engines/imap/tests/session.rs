//! Complete IMAP dialogues through the public stream and application ports.
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_imap::{
    Command, Config, Error, Event, Imap, Read, Role, State, Write,
    proto::{Append, Command as C, Data, Literals, Request, Response, Select, Status, Text, Value},
    sasl,
};

fn give(s: &mut Imap, b: &[u8]) {
    s.take_below(
        Time::from_micros(1),
        Read::Data {
            span: Octets::new(b.to_vec()),
        },
    )
    .unwrap();
}
fn drain(s: &mut Imap) -> Vec<u8> {
    let mut out = Vec::new();
    while let Some(Write::Write { span }) = s.give_below() {
        out.extend_from_slice(span.bytes());
    }
    out
}
fn send(s: &mut Imap, c: Command) {
    s.take_above(Time::from_micros(1), c).unwrap();
}
fn done(status: Status, code: Option<&str>) -> Command {
    Command::Finish(Text {
        status,
        code: code.map(|s| s.parse().unwrap()),
        message: "Completed".into(),
    })
}
fn success(s: &mut Imap) {
    send(s, done(Status::Ok, None));
}
fn config() -> Config {
    Config {
        secure: true,
        ..Config::default()
    }
}
fn server() -> Imap {
    let mut s = Imap::new(Time::ZERO, Role::Server, config()).unwrap();
    assert!(drain(&mut s).starts_with(b"* OK"));
    s
}
fn login(s: &mut Imap) {
    give(s, b"A01 AUTHENTICATE PLAIN dGVzdAB0ZXN0AHRlc3Q=\r\n");
    let Some(Event::Verify(c)) = s.give_above() else {
        panic!()
    };
    assert_eq!(c.username, "test");
    assert_eq!(c.password, "test");
    assert_eq!(c.authorization, "test");
    success(s);
    assert!(drain(s).starts_with(b"A01 OK"));
}
fn select(s: &mut Imap) {
    give(s, b"A001 SELECT INBOX\r\n");
    assert!(matches!(
        s.give_above(),
        Some(Event::Request(Request {
            command: C::Select(_),
            ..
        }))
    ));
    for d in [
        Data::Flags(vec!["\\Seen".into()]),
        Data::Exists(3),
        Data::Recent(0),
    ] {
        send(s, Command::Data(d));
        drain(s);
    }
    for code in ["UIDVALIDITY 1", "UIDNEXT 4", "PERMANENTFLAGS (\\Seen)"] {
        send(
            s,
            Command::Notice(Text {
                status: Status::Ok,
                code: Some(code.parse().unwrap()),
                message: "OK".into(),
            }),
        );
        drain(s);
    }
    success(s);
    assert!(drain(s).starts_with(b"A001 OK [READ-WRITE]"));
}

#[test]
fn starttls_drops_pipelined_login_and_rejects_new_plaintext() {
    let mut s = Imap::new(Time::ZERO, Role::Server, Config::default()).unwrap();
    let greeting = String::from_utf8(drain(&mut s)).unwrap();
    assert!(greeting.contains("LOGINDISABLED"));
    assert!(!greeting.contains("AUTH="));
    give(&mut s, b"a LOGIN u p\r\n");
    assert!(drain(&mut s).starts_with(b"a BAD"));
    give(&mut s, b"efgh STARTTLS\r\nb LOGIN attacker pass\r\n");
    assert!(!s.room_below());
    assert!(drain(&mut s).starts_with(b"efgh OK"));
    assert!(matches!(s.give_above(), Some(Event::StartTls)));
    assert!(!s.room_below());
    send(&mut s, Command::Tls(true));
    assert!(!s.step(Time::from_micros(2)));
    assert!(s.give_above().is_none());
    give(&mut s, b"x STARTTLS\r\n");
    assert!(drain(&mut s).starts_with(b"x BAD"));
    login(&mut s);
}

#[test]
fn clone_during_literal_preserves_remaining_count_and_pipeline_order() {
    let mut s = server();
    login(&mut s);
    give(&mut s, b"A APPEND INBOX {8}\r\n");
    assert!(drain(&mut s).starts_with(b"+ "));
    give(&mut s, b"b NO");
    let mut other = s.clone();
    for session in [&mut s, &mut other] {
        give(session, b"OP\r\n\r\nc NOOP\r\n");
        let Some(Event::Request(Request {
            command: C::Append(a),
            ..
        })) = session.give_above()
        else {
            panic!()
        };
        assert_eq!(a.message, b"b NOOP\r\n");
        assert!(!session.room_below());
        assert!(!session.step(Time::from_micros(1)));
        send(session, done(Status::Ok, Some("APPENDUID 38505 3955")));
        assert!(drain(session).starts_with(b"A OK [APPENDUID 38505 3955]"));
        assert_eq!(session.wake(), Some(Time::ZERO));
        assert!(session.step(Time::from_micros(1)));
        assert!(drain(session).starts_with(b"c OK"));
    }
    give(&mut other, b"x LOGOUT\r\n");
    assert_eq!(other.state(), State::Closed);
    assert_eq!(s.state(), State::Authenticated);
}

#[test]
fn idle_push_done_and_expunge() {
    let mut s = server();
    login(&mut s);
    select(&mut s);
    give(&mut s, b"A002 IDLE\r\n");
    assert_eq!(drain(&mut s), b"+ idling\r\n");
    assert!(matches!(s.give_above(), Some(Event::Idle)));
    send(&mut s, Command::Data(Data::Exists(4)));
    assert_eq!(drain(&mut s), b"* 4 EXISTS\r\n");
    send(&mut s, Command::Data(Data::Expunge(2)));
    assert_eq!(drain(&mut s), b"* 2 EXPUNGE\r\n");
    assert_eq!(s.exists(), 3);
    give(&mut s, b"DONE\r\n");
    assert!(drain(&mut s).starts_with(b"A002 OK"));
    assert_eq!(
        s.take_above(Time::from_micros(1), Command::Data(Data::Expunge(1)))
            .unwrap_err()
            .0,
        Error::State
    );
}

#[test]
fn qresync_negotiation_and_conditional_store() {
    let mut s = server();
    login(&mut s);
    let select = b"A142 SELECT INBOX (QRESYNC (3857529045 20010715194032001 1:198))\r\n";
    give(&mut s, select);
    assert!(drain(&mut s).starts_with(b"A142 BAD"));
    give(&mut s, b"a ENABLE ignored QRESYNC UTF8=ACCEPT\r\n");
    assert!(drain(&mut s).starts_with(b"* ENABLED QRESYNC UTF8=ACCEPT\r\n"));
    assert!(s.enabled().condstore);
    give(&mut s, select);
    assert!(matches!(
        s.give_above(),
        Some(Event::Request(Request {
            command: C::Select(Select {
                qresync: Some(_),
                ..
            }),
            ..
        }))
    ));
    send(&mut s, Command::Data(Data::Exists(172)));
    drain(&mut s);
    assert_eq!(
        s.take_above(Time::from_micros(1), done(Status::Ok, None))
            .unwrap_err()
            .0,
        Error::State
    );
    sync_facts(&mut s);
    send(
        &mut s,
        Command::Data(Data::Vanished(true, "1:5,7:8,10:15".parse().unwrap())),
    );
    assert_eq!(drain(&mut s), b"* VANISHED (EARLIER) 1:5,7:8,10:15\r\n");
    assert_eq!(s.exists(), 172);
    success(&mut s);
    drain(&mut s);
    give(
        &mut s,
        b"A150 STORE 1:2 (UNCHANGEDSINCE 96) +FLAGS.SILENT \\Seen\r\n",
    );
    let Some(Event::Request(Request {
        command: C::Store(st),
        ..
    })) = s.give_above()
    else {
        panic!()
    };
    assert_eq!(st.unchanged_since, Some(96));
    assert!(st.silent);
    assert_eq!(
        s.take_above(Time::from_micros(1), Command::Data(Data::Expunge(1)))
            .unwrap_err()
            .0,
        Error::State
    );
    send(
        &mut s,
        Command::Data(Data::Fetch(
            1,
            vec![
                ("UID".into(), Value::Atom("17".into())),
                ("MODSEQ".into(), Value::List(vec![Value::Atom("97".into())])),
            ],
        )),
    );
    assert_eq!(drain(&mut s), b"* 1 FETCH (UID 17 MODSEQ (97))\r\n");
    send(&mut s, done(Status::Ok, Some("MODIFIED 2")));
    assert!(drain(&mut s).starts_with(b"A150 OK [MODIFIED 2]"));
}

fn sync_facts(s: &mut Imap) {
    for d in [Data::Flags(vec!["\\Seen".into()]), Data::Recent(1)] {
        send(s, Command::Data(d));
        drain(s);
    }
    for code in [
        "UIDVALIDITY 3857529045",
        "UIDNEXT 4392",
        "PERMANENTFLAGS (\\Seen)",
        "HIGHESTMODSEQ 20010715194032100",
    ] {
        send(
            s,
            Command::Notice(Text {
                status: Status::Ok,
                code: Some(code.parse().unwrap()),
                message: "OK".into(),
            }),
        );
        drain(s);
    }
}

fn issue(c: &mut Imap, tag: &str, command: C) {
    send(
        c,
        Command::Send(Request {
            tag: tag.into(),
            command,
        }),
    );
}
fn transfer(a: &mut Imap, b: &mut Imap) {
    let data = drain(a);
    assert_ne!(data, [] as [u8; 0]);
    for c in data {
        give(b, &[c]);
    }
}

#[test]
fn client_waits_for_literal_continuation_and_matches_tags() {
    let mut s = Imap::new(
        Time::ZERO,
        Role::Server,
        Config {
            literals: Literals::Sync,
            ..config()
        },
    )
    .unwrap();
    let mut c = Imap::new(Time::ZERO, Role::Client, config()).unwrap();
    transfer(&mut s, &mut c);
    assert!(matches!(
        c.give_above(),
        Some(Event::Reply(Response::Status(_)))
    ));
    issue(&mut c, "a", C::Login("u".into(), "p".into()));
    transfer(&mut c, &mut s);
    assert!(matches!(s.give_above(), Some(Event::Verify(_))));
    success(&mut s);
    transfer(&mut s, &mut c);
    c.give_above();
    issue(
        &mut c,
        "b",
        C::Append(Append {
            mailbox: "INBOX".into(),
            flags: vec![],
            date: None,
            utf8: false,
            message: b"\r\nHello\r\n".to_vec(),
        }),
    );
    assert_eq!(drain(&mut c), b"b APPEND \"INBOX\" {9}\r\n");
    give(&mut c, b"+ ready\r\n");
    assert_eq!(drain(&mut c), b"\r\nHello\r\n\r\n");
    give(&mut c, b"wrong OK completed\r\n");
    assert_eq!(c.state(), State::Closed);
}

#[test]
fn no_client_credentials_before_verified_tls() {
    let mut c = Imap::new(Time::ZERO, Role::Client, Config::default()).unwrap();
    give(
        &mut c,
        b"* OK [CAPABILITY IMAP4rev1 STARTTLS AUTH=PLAIN] hi\r\n",
    );
    c.give_above();
    for command in [
        C::Login("u".into(), "p".into()),
        C::Authenticate("PLAIN".into(), None),
    ] {
        let request = Request {
            tag: "a".into(),
            command,
        };
        let (error, refused) = c
            .take_above(Time::from_micros(1), Command::Send(request.clone()))
            .unwrap_err();
        assert_eq!(error, Error::State);
        assert_eq!(format!("{refused:?}"), "Send");
        assert!(matches!(*refused, Command::Send(original) if original == request));
    }
    issue(&mut c, "a", C::StartTls);
    drain(&mut c);
    give(&mut c, b"a OK switch\r\n* CAPABILITY AUTH=PLAIN\r\n");
    assert!(matches!(c.give_above(), Some(Event::Reply(_))));
    assert!(matches!(c.give_above(), Some(Event::StartTls)));
    send(&mut c, Command::Tls(true));
    assert_eq!(c.capabilities(), [] as [String; 0]);
    assert!(!c.step(Time::from_micros(2)));
}

#[test]
fn plain_without_initial_response_and_cancellation() {
    let mut s = server();
    give(&mut s, b"A01 AUTHENTICATE PLAIN\r\n");
    assert_eq!(drain(&mut s), b"+ \r\n");
    let mut cancelled = s.clone();
    give(&mut cancelled, b"*\r\n");
    assert!(drain(&mut cancelled).starts_with(b"A01 BAD"));
    give(&mut s, b"dGVzdAB0ZXN0AHRlc3Q=\r\n");
    assert!(matches!(s.give_above(), Some(Event::Verify(_))));
}

#[test]
fn scram_proof_and_empty_ack_over_the_two_engines() {
    let mut s = Imap::new(Time::ZERO, Role::Server, config()).unwrap();
    let mut c = Imap::new(Time::ZERO, Role::Client, config()).unwrap();
    transfer(&mut s, &mut c);
    c.give_above();
    let mut auth = sasl::Client::new(
        sasl::Mechanism::ScramSha256,
        sasl::Credentials {
            username: "user".into(),
            authorization: String::new(),
            password: "pencil".into(),
        },
        "rOprNGfwEbeRWgbNEkqO".into(),
        sasl::Limits::default(),
    );
    issue(
        &mut c,
        "a",
        C::Authenticate("SCRAM-SHA-256".into(), Some(auth.respond(&[]).unwrap())),
    );
    transfer(&mut c, &mut s);
    assert!(matches!(s.give_above(), Some(Event::Lookup(..))));
    let record = sasl::Verifier::derive("pencil", b"test salt", 4096).unwrap();
    send(&mut s, Command::Verifier(record, "servernonce".into()));
    for _ in 0..2 {
        transfer(&mut s, &mut c);
        let Some(Event::Challenge(data)) = c.give_above() else {
            panic!()
        };
        send(&mut c, Command::Respond(Some(auth.respond(&data).unwrap())));
        transfer(&mut c, &mut s);
    }
    assert!(matches!(s.give_above(), Some(Event::Authenticated)));
    success(&mut s);
    transfer(&mut s, &mut c);
    assert!(auth.complete());
    assert_eq!(c.state(), State::Authenticated);
}

#[test]
fn timeout_and_bad_framing_end_without_processing_a_suffix() {
    let mut s = server();
    assert_eq!(s.wake(), Some(Time::from_micros(1_800_000_000)));
    let mut bad = s.clone();
    give(&mut bad, b"x NOOP\ny LOGIN u p\r\n");
    assert_eq!(bad.state(), State::Closed);
    assert!(matches!(bad.give_above(), Some(Event::Closed)));
    assert!(s.step(Time::from_micros(1_800_000_000)));
    assert!(drain(&mut s).starts_with(b"* BYE"));
}

fn selected_rev2() -> Imap {
    let mut s = server();
    login(&mut s);
    give(&mut s, b"a ENABLE IMAP4rev2\r\n");
    assert!(drain(&mut s).starts_with(b"* ENABLED IMAP4REV2\r\n"));
    assert!(s.enabled().rev2 && s.enabled().utf8);
    give(&mut s, b"b SELECT inbox\r\n");
    assert!(matches!(s.give_above(), Some(Event::Request(_))));
    assert_eq!(
        s.take_above(Time::from_micros(1), Command::Data(Data::Recent(0)))
            .unwrap_err()
            .0,
        Error::State
    );
    for d in [
        Data::Flags(vec![]),
        Data::Exists(15),
        Data::List(false, vec![], Some('/'), "INBOX".into(), vec![]),
    ] {
        send(&mut s, Command::Data(d));
        drain(&mut s);
    }
    for code in ["UIDVALIDITY 76", "UIDNEXT 3801", "PERMANENTFLAGS ()"] {
        send(
            &mut s,
            Command::Notice(Text {
                status: Status::Ok,
                code: Some(code.parse().unwrap()),
                message: "open".into(),
            }),
        );
        drain(&mut s);
    }
    success(&mut s);
    drain(&mut s);
    assert_eq!(s.mailbox().name.as_deref(), Some("INBOX"));
    assert_eq!(s.mailbox().uid_next, Some(3801));
    s
}

#[test]
fn rev2_selection_and_correlated_search_results() {
    let mut s = selected_rev2();
    for (query, ids, line) in [
        (
            "A282 SEARCH RETURN (MIN COUNT) ALL",
            vec![2, 10, 11],
            "* ESEARCH (TAG \"A282\") MIN 2 COUNT 3\r\n",
        ),
        (
            "A283 SEARCH ALL",
            vec![2, 10, 11],
            "* ESEARCH (TAG \"A283\") ALL 2,10:11\r\n",
        ),
        (
            "A284 SEARCH RETURN (MIN MAX) UNSEEN",
            vec![],
            "* ESEARCH (TAG \"A284\")\r\n",
        ),
        (
            "A285 UID SEARCH RETURN (MIN MAX) ALL",
            vec![7, 3800],
            "* ESEARCH (TAG \"A285\") UID MIN 7 MAX 3800\r\n",
        ),
        ("A286 SEARCH RETURN (SAVE) ALL", vec![1, 2], ""),
        (
            "A287 SEARCH RETURN (ALL COUNT) SEEN",
            vec![],
            "* ESEARCH (TAG \"A287\") COUNT 0\r\n",
        ),
    ] {
        give(&mut s, format!("{query}\r\n").as_bytes());
        assert!(matches!(
            s.give_above(),
            Some(Event::Request(Request {
                command: C::Search(_),
                ..
            }))
        ));
        assert_eq!(
            s.take_above(Time::from_micros(1), done(Status::Ok, None))
                .unwrap_err()
                .0,
            Error::State
        );
        send(&mut s, Command::Data(Data::Search(ids, None)));
        assert_eq!(drain(&mut s), line.as_bytes());
        success(&mut s);
        drain(&mut s);
    }
}

#[test]
fn final_plaintext_status_cannot_enable_rev2() {
    let mut c = Imap::new(Time::ZERO, Role::Client, Config::default()).unwrap();
    give(&mut c, b"* OK [CAPABILITY IMAP4rev1 STARTTLS] hello\r\n");
    c.give_above();
    issue(&mut c, "a", C::StartTls);
    drain(&mut c);
    give(&mut c, b"a OK [CAPABILITY IMAP4rev2 AUTH=PLAIN] switch\r\n");
    assert!(matches!(c.give_above(), Some(Event::Reply(_))));
    assert!(matches!(c.give_above(), Some(Event::StartTls)));
    send(&mut c, Command::Tls(true));
    assert!(!c.enabled().rev2);
    assert!(!c.enabled().utf8);
    assert_eq!(c.capabilities(), [] as [String; 0]);
}

#[test]
fn clones_agree_on_split_client_replies_then_advance_independently() {
    let mut c = Imap::new(Time::ZERO, Role::Client, config()).unwrap();
    give(&mut c, b"* OK [CAPABILITY IMAP4");
    let mut other = c.clone();
    for client in [&mut c, &mut other] {
        give(client, b"rev1 IDLE] hello\r\n");
        assert!(matches!(
            client.give_above(),
            Some(Event::Reply(Response::Status(_)))
        ));
        issue(client, "a", C::Noop);
        assert_eq!(drain(client), b"a NOOP\r\n");
    }
    give(&mut c, b"a OK done\r\n");
    assert!(matches!(
        c.give_above(),
        Some(Event::Reply(Response::Done(..)))
    ));
    issue(&mut c, "b", C::Logout);
    assert_eq!(drain(&mut c), b"b LOGOUT\r\n");
    give(&mut other, b"a NO failed\r\n");
    assert!(matches!(
        other.give_above(),
        Some(Event::Reply(Response::Done(
            _,
            Text {
                status: Status::No,
                ..
            }
        )))
    ));
}

#[test]
fn auth_without_sasl_ir_defers_the_first_response() {
    let mut c = Imap::new(Time::ZERO, Role::Client, config()).unwrap();
    give(&mut c, b"* OK [CAPABILITY IMAP4rev1 AUTH=PLAIN] hello\r\n");
    c.give_above();
    issue(
        &mut c,
        "A01",
        C::Authenticate("PLAIN".into(), Some(b"test\0test\0test".to_vec())),
    );
    assert_eq!(drain(&mut c), b"A01 AUTHENTICATE PLAIN\r\n");
    give(&mut c, b"+ \r\n");
    assert_eq!(drain(&mut c), b"dGVzdAB0ZXN0AHRlc3Q=\r\n");
    give(&mut c, b"A01 OK authenticated\r\n");
    assert_eq!(c.state(), State::Authenticated);
}

#[test]
fn explicit_highest_modseq_takes_priority_until_completion() {
    let mut c = Imap::new(Time::ZERO, Role::Client, config()).unwrap();
    give(
        &mut c,
        b"* PREAUTH [CAPABILITY IMAP4rev1 CONDSTORE] ready\r\n",
    );
    c.give_above();
    issue(
        &mut c,
        "s",
        C::Select(Select {
            mailbox: "INBOX".into(),
            condstore: true,
            examine: false,
            qresync: None,
        }),
    );
    drain(&mut c);
    for line in [
        b"* 2 EXISTS\r\n".as_slice(),
        b"* OK [HIGHESTMODSEQ 96] open\r\n",
        b"s OK selected\r\n",
    ] {
        give(&mut c, line);
        c.give_above();
    }
    assert_eq!(c.mailbox().highest_mod_seq, Some(96));
    for (tag, explicit, expected) in [("a", true, 99), ("b", false, 103)] {
        issue(&mut c, tag, C::Noop);
        drain(&mut c);
        for line in [
            b"* 1 FETCH (UID 6 MODSEQ (103))\r\n",
            b"* 2 FETCH (UID 7 MODSEQ (101))\r\n",
        ] {
            give(&mut c, line);
            c.give_above();
        }
        if explicit {
            give(
                &mut c,
                b"* OK [HIGHESTMODSEQ 99] VANISHED reply with MODSEQ 100 is delayed\r\n",
            );
            c.give_above();
        }
        give(&mut c, format!("{tag} OK done\r\n").as_bytes());
        c.give_above();
        assert_eq!(c.mailbox().highest_mod_seq, Some(expected));
    }
}

#[test]
fn utf8_append_requires_enable_and_stays_inside_its_literal() {
    let mut s = server();
    login(&mut s);
    let message = "Subject: 台北\r\n\r\nhello\r\n";
    let line = format!(
        "b APPEND INBOX UTF8 (~{{{}+}}\r\n{message})\r\n",
        message.len()
    );
    give(&mut s, line.as_bytes());
    assert!(drain(&mut s).starts_with(b"b NO "));
    give(&mut s, b"a ENABLE UTF8=ACCEPT\r\n");
    drain(&mut s);
    give(&mut s, line.as_bytes());
    let Some(Event::Request(Request {
        command: C::Append(p),
        ..
    })) = s.give_above()
    else {
        panic!()
    };
    assert!(p.utf8);
    assert_eq!(p.message, message.as_bytes());
    send(&mut s, done(Status::Ok, Some("APPENDUID 38505 3955")));
    assert_eq!(drain(&mut s), b"b OK [APPENDUID 38505 3955] Completed\r\n");
}

#[test]
fn oversized_headers_and_lines_never_reach_the_store() {
    let mut cfg = config();
    cfg.limits.line = 320;
    cfg.message.headers = 12;
    let mut s = Imap::new(Time::ZERO, Role::Server, cfg).unwrap();
    drain(&mut s);
    login(&mut s);
    let message = "Subject: too long\r\n\r\nbody\r\n";
    let request = format!(
        "a APPEND INBOX {{{}+}}\r\n{message}\r\nb NOOP\r\n",
        message.len()
    );
    give(&mut s, request.as_bytes());
    assert!(drain(&mut s).starts_with(b"a NO "));
    assert!(s.give_above().is_none());
    assert!(s.step(Time::from_micros(2)));
    assert!(drain(&mut s).starts_with(b"b OK "));
    give(
        &mut s,
        format!("x SELECT {}\r\ny SELECT inbox\r\n", "a".repeat(321)).as_bytes(),
    );
    assert!(drain(&mut s).starts_with(b"* BYE [TOOBIG]"));
    assert!(matches!(s.give_above(), Some(Event::Closed)));
}

#[test]
fn first_conditional_operation_reports_highest_modseq() {
    let mut s = server();
    login(&mut s);
    select(&mut s);
    give(&mut s, b"f UID FETCH 1:* FLAGS (CHANGEDSINCE 1)\r\n");
    assert!(matches!(
        s.give_above(),
        Some(Event::Request(Request {
            command: C::Fetch(_),
            ..
        }))
    ));
    assert_eq!(
        s.take_above(Time::from_micros(1), done(Status::Ok, None))
            .unwrap_err()
            .0,
        Error::State
    );
    send(
        &mut s,
        Command::Notice(Text {
            status: Status::Ok,
            code: Some("HIGHESTMODSEQ 42".parse().unwrap()),
            message: "current".into(),
        }),
    );
    drain(&mut s);
    success(&mut s);
    assert!(drain(&mut s).starts_with(b"f OK "));
}

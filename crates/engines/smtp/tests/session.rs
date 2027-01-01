//! Public connection ports and complete conversations.
mod dialogue;

use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_smtp::{
    Authentication, Body, Command, Config, Credentials, Decision, End, Event, Limits, Mail,
    Mechanism, Message, Read, Recipient, Refusal, Reply, Role, Service, Smtp, Stage, Transfer,
    Transport, Verifier, Write,
};

fn endpoint(role: Role, config: Config) -> Smtp {
    Smtp::new(Time::ZERO, role, config).unwrap()
}
fn input(engine: &mut Smtp, data: &[u8]) {
    assert!(engine.room_below());
    engine
        .take_below(
            Time::from_micros(1),
            Read::Data {
                span: Octets::new(data.to_vec()),
            },
        )
        .unwrap();
}
fn output(engine: &mut Smtp) -> Vec<u8> {
    let mut bytes = Vec::new();
    loop {
        engine.step(Time::from_micros(1));
        let Some(Write::Write { span }) = engine.give_below() else {
            break;
        };
        bytes.extend_from_slice(span.bytes());
    }
    bytes
}
fn respond(engine: &mut Smtp, cmd: Command) {
    assert!(engine.room_above());
    assert!(engine.take_above(Time::from_micros(1), cmd).is_ok());
}

fn server(config: Config) -> Smtp {
    let mut server = endpoint(Role::Server, config);
    assert!(output(&mut server).starts_with(b"220 "));
    input(&mut server, b"EHLO foo.example\r\n");
    assert!(output(&mut server).starts_with(b"250-"));
    server
}

fn accept(engine: &mut Smtp) {
    respond(engine, Command::Decide(Decision::Accept));
    assert!(output(engine).starts_with(b"250 "));
}

fn begin(server: &mut Smtp) {
    input(
        server,
        b"MAIL FROM:<Smith@bar.com>\r\nRCPT TO:<Jones@foo.com>\r\n",
    );
    assert!(matches!(server.give_above(),Some(Event::Sender(m)) if m.from=="Smith@bar.com"));
    accept(server);
    assert!(matches!(server.give_above(),Some(Event::Recipient(r)) if r.to=="Jones@foo.com"));
    accept(server);
}

#[test]
fn data_transparency_and_fork_in_the_middle_of_a_line() {
    let mut original = server(Config::default());
    begin(&mut original);
    input(&mut original, b"DATA\r\n");
    assert!(output(&mut original).starts_with(b"354 "));
    input(&mut original, b"Subject: x\r\n\r\n..a\r");
    let mut fork = original.clone();
    let mut other = original.clone();
    for engine in [&mut original, &mut fork] {
        input(engine, b"\n..\r\n.\r\nQUIT\r\n");
        assert!(
            matches!(engine.give_above(),Some(Event::Message(m)) if m.bytes==b"Subject: x\r\n\r\n.a\r\n.\r\n")
        );
        respond(engine, Command::Decide(Decision::Accept));
        assert_eq!(output(engine), b"250 2.0.0 OK\r\n221 2.0.0 Bye\r\n");
        assert!(matches!(
            engine.give_above(),
            Some(Event::Closed(End::Quit))
        ));
    }
    input(&mut other, b"\nb\r\n.\r\n");
    assert!(
        matches!(other.give_above(),Some(Event::Message(m)) if m.bytes.ends_with(b".a\r\nb\r\n"))
    );
}

#[test]
fn bare_line_endings_close_without_another_transaction() {
    let mut ready = server(Config::default());
    begin(&mut ready);
    input(&mut ready, b"DATA\r\n");
    output(&mut ready);
    for bad in [
        b"one\n.\nMAIL FROM:<>\r\n".as_slice(),
        b"a\r.\r\nMAIL FROM:<>\r\n",
        b"\r\n.\nMAIL FROM:<>\r\n",
        b"a\r\r\n.\r\n",
    ] {
        let mut fork = ready.clone();
        input(&mut fork, bad);
        assert!(matches!(
            fork.give_above(),
            Some(Event::Closed(End::Protocol))
        ));
        assert!(!fork.room_below());
        assert_eq!(output(&mut fork), b"");
    }
}

#[test]
fn tls_discards_plaintext_and_requires_fresh_greetings() {
    let mut engine = server(Config {
        transport: Transport::StartTls,
        ..Config::default()
    });
    input(
        &mut engine,
        b"STARTTLS\r\nEHLO attacker.example\r\nMAIL FROM:<>\r\n",
    );
    assert!(engine.give_above().is_none());
    assert!(output(&mut engine).starts_with(b"220 "));
    assert!(matches!(engine.give_above(), Some(Event::StartTls)));
    assert!(!engine.room_below());
    respond(&mut engine, Command::TlsEstablished);
    assert!(engine.peer_name().is_none());
    assert_eq!(output(&mut engine), b"");
    input(&mut engine, b"MAIL FROM:<>\r\nEHLO fresh.example\r\n");
    let answer = String::from_utf8(output(&mut engine)).unwrap();
    assert!(answer.starts_with("503 "));
    assert!(answer.contains("AUTH SCRAM-SHA-256 PLAIN LOGIN"));
    assert!(!answer.contains("STARTTLS"));
    assert_eq!(engine.peer_name(), Some("fresh.example"));
}

#[test]
fn credentials_require_permission_at_both_ends() {
    let mut s = server(Config::default());
    input(&mut s, b"EHLO foo.example\r\nAUTH PLAIN\r\n");
    let answer = String::from_utf8(output(&mut s)).unwrap();
    assert!(!answer.contains("250-AUTH"));
    assert!(answer.contains("538 "));
    let mut c = endpoint(Role::Client, Config::default());
    input(&mut c, b"220 foo.example\r\n");
    output(&mut c);
    input(&mut c, b"250-foo.example\r\n250 AUTH PLAIN\r\n");
    assert!(matches!(c.give_above(), Some(Event::Ready(_))));
    let cmd = Command::Authenticate(Mechanism::Plain, credentials(), String::new());
    assert!(matches!(
        c.take_above(Time::from_micros(1), cmd),
        Err((Refusal::Policy, _))
    ));
    assert_eq!(output(&mut c), b"");
}

#[test]
fn an_unauthenticated_sender_cannot_assert_a_submitter() {
    let mut s = server(Config {
        transport: Transport::Encrypted,
        ..Config::default()
    });
    input(
        &mut s,
        b"MAIL FROM:<john+@example.org> AUTH=user@example.org\r\n",
    );
    let Some(Event::Sender(mail)) = s.give_above() else {
        panic!()
    };
    assert_eq!(mail.auth.as_deref(), Some("<>"));
}

#[test]
fn a_multiline_shutdown_blocks_new_client_commands() {
    let (mut client, _) = pair(Service::Smtp);
    input(&mut client, b"421-mail.example unavailable\r\n");
    assert!(!client.room_above());
    input(&mut client, b"421 Closing connection\r\n");
    assert!(matches!(client.give_above(), Some(Event::Reply(r)) if r.code == 421));
    assert!(matches!(client.give_above(), Some(Event::Closed(_))));
}

#[test]
fn refused_chunks_are_drained_and_require_a_reset() {
    let mut engine = server(Config {
        limits: Limits {
            message: 4,
            ..Limits::default()
        },
        ..Config::default()
    });
    begin(&mut engine);
    input(&mut engine, b"BDAT 6\r\nQU");
    assert_eq!(output(&mut engine), b"");
    input(
        &mut engine,
        b"IT\r\nBDAT 6 LAST\r\nQUIT\r\nRSET\r\nMAIL FROM:<>\r\n",
    );
    let reply = String::from_utf8(output(&mut engine)).unwrap();
    assert_eq!(
        reply,
        "552 5.3.4 Message too large\r\n503 5.5.1 Bad sequence\r\n250 2.0.0 OK\r\n"
    );
    assert!(matches!(engine.give_above(), Some(Event::Sender(_))));
}

#[test]
fn size_is_an_estimate_and_headers_have_a_separate_limit() {
    let mut engine = server(Config {
        limits: Limits {
            headers: 9,
            ..Limits::default()
        },
        ..Config::default()
    });
    input(
        &mut engine,
        b"MAIL FROM:<> SIZE=999999999\r\nMAIL FROM:<> SIZE=1\r\n",
    );
    assert!(output(&mut engine).starts_with(b"552 "));
    assert!(matches!(engine.give_above(), Some(Event::Sender(_))));
    accept(&mut engine);
    input(&mut engine, b"RCPT TO:<postmaster>\r\n");
    assert!(matches!(engine.give_above(), Some(Event::Recipient(_))));
    accept(&mut engine);
    input(&mut engine, b"DATA\r\n");
    output(&mut engine);
    input(&mut engine, b"Subject: too long\r\n\r\nbody\r\n.\r\n");
    assert!(output(&mut engine).starts_with(b"554 "));
    assert!(engine.give_above().is_none());
}

#[test]
fn a_busy_answer_leaves_the_question_and_its_deadline_alone() {
    let mut session = server(Config {
        timeout: 10,
        ..Config::default()
    });
    input(&mut session, b"MAIL FROM:<sam@example.com>\r\n");
    let deadline = Time::from_micros(11);
    assert_eq!(session.wake(), Some(deadline));
    let answer = Command::Decide(Decision::Accept);
    let (reason, answer) = session.take_above(deadline, answer).unwrap_err();
    assert_eq!(reason, Refusal::Busy);
    assert!(matches!(*answer, Command::Decide(Decision::Accept)));
    assert_eq!(session.wake(), Some(deadline));
    assert!(matches!(session.give_above(), Some(Event::Sender(m)) if m.from == "sam@example.com"));

    let mut expired = session.clone();
    session
        .take_above(Time::from_micros(2), (*answer).clone())
        .unwrap();
    assert_eq!(session.wake(), Some(Time::from_micros(12)));
    assert!(output(&mut session).starts_with(b"250 "));

    assert!(expired.room_above());
    let (reason, answer) = expired.take_above(deadline, *answer).unwrap_err();
    assert_eq!(reason, Refusal::Sequence);
    assert!(matches!(*answer, Command::Decide(Decision::Accept)));
    assert!(matches!(
        expired.give_above(),
        Some(Event::Closed(End::Timeout))
    ));
    assert!(matches!(expired.give_below(), Some(Write::Close)));
    assert_eq!(expired.wake(), None);
}

#[test]
fn deadlines_and_stream_backpressure() {
    let config = Config {
        timeout: 10,
        limits: Limits {
            segment: 3,
            ..Limits::default()
        },
        ..Config::default()
    };
    let mut c = endpoint(Role::Client, config);
    assert_eq!(c.wake(), Some(Time::from_micros(10)));
    assert!(
        c.take_below(
            Time::from_micros(1),
            Read::Data {
                span: Octets::new(vec![0; 4])
            }
        )
        .is_err()
    );
    input(&mut c, b"220");
    assert!(!c.step(Time::ZERO));
    assert!(c.step(Time::from_micros(10)));
    assert!(matches!(c.give_above(), Some(Event::Closed(End::Timeout))));
    assert_eq!(c.wake(), None);
}

fn credentials() -> Credentials {
    Credentials {
        authorization: String::new(),
        username: "user".into(),
        password: "pencil".into(),
    }
}

fn send_wire(from: &mut Smtp, to: &mut Smtp) {
    let bytes = output(from);
    for chunk in bytes.chunks(3) {
        input(to, chunk);
    }
}

fn pair(service: Service) -> (Smtp, Smtp) {
    let config = Config {
        service,
        transport: Transport::Encrypted,
        ..Config::default()
    };
    let mut client = endpoint(Role::Client, config.clone());
    let mut server = endpoint(Role::Server, config);
    send_wire(&mut server, &mut client);
    send_wire(&mut client, &mut server);
    send_wire(&mut server, &mut client);
    assert!(matches!(client.give_above(), Some(Event::Ready(_))));
    (client, server)
}

#[test]
fn authentication_is_mutual_for_scram_and_requires_a_password_decision_otherwise() {
    for mechanism in [Mechanism::Plain, Mechanism::Login, Mechanism::ScramSha256] {
        let (mut client, mut server) = pair(Service::Submission);
        respond(
            &mut client,
            Command::Authenticate(mechanism, credentials(), "nonce".into()),
        );
        let mut success = false;
        for _ in 0..6 {
            send_wire(&mut client, &mut server);
            match server.give_above() {
                Some(Event::Lookup { username, .. }) => {
                    assert_eq!(username, "user");
                    let verifier = Verifier::derive("pencil", b"example salt", 4096).unwrap();
                    respond(
                        &mut server,
                        Command::Account(Some((verifier, "suffix".into()))),
                    );
                }
                Some(Event::Verify(c)) => {
                    assert_eq!(c.password, "pencil");
                    respond(&mut server, Command::Verified(true));
                }
                Some(Event::Authenticated) | None => {}
                _ => panic!(),
            }
            send_wire(&mut server, &mut client);
            if matches!(client.give_above(), Some(Event::Authenticated)) {
                success = true;
                break;
            }
        }
        assert!(success);
    }
}

#[test]
fn malformed_base64_and_auth_cancellation_never_verify() {
    let mut server = server(Config {
        authentication: Authentication::AllowPlaintext,
        ..Config::default()
    });
    input(&mut server, b"AUTH PLAIN AAA=BBB\r\nAUTH PLAIN\r\n*\r\n");
    let text = String::from_utf8(output(&mut server)).unwrap();
    assert_eq!(
        text,
        "501 5.5.2 Invalid base64\r\n334 \r\n501 5.7.0 Authentication canceled\r\n"
    );
    assert!(server.give_above().is_none());
}

fn message() -> Message {
    Message {
        mail: Mail {
            from: "ü@example.com".into(),
            utf8: true,
            body: Some(Body::EightBit),
            ..Mail::default()
        },
        recipients: vec![
            Recipient {
                to: "a@example.com".into(),
                ..Recipient::default()
            },
            Recipient {
                to: "b@example.com".into(),
                ..Recipient::default()
            },
            Recipient {
                to: "a@example.com".into(),
                ..Recipient::default()
            },
        ],
        bytes: "Subject: héllo\r\n\r\n.\r\n世界\r\n".as_bytes().to_vec(),
    }
}
fn reject() -> Decision {
    Decision::Reject(Reply {
        code: 550,
        text: "5.1.1 Unknown".into(),
    })
}

#[test]
fn pipeline_maps_mixed_replies_across_data_and_chunk_boundaries() {
    for (service, transfer) in [
        (Service::Smtp, Transfer::Data),
        (Service::Lmtp, Transfer::Chunks(4)),
        (Service::Lmtp, Transfer::Data),
    ] {
        let (mut client, mut server) = pair(service);
        respond(&mut client, Command::Send(Box::new(message()), transfer));
        let envelope = output(&mut client);
        assert_eq!(envelope.split(|&b| b == b'\n').count(), 5);
        input(&mut server, &envelope);
        for i in 0..4 {
            let question = server.give_above();
            assert!(matches!(
                question,
                Some(Event::Sender(_) | Event::Recipient(_))
            ));
            respond(
                &mut server,
                Command::Decide(if i == 2 { reject() } else { Decision::Accept }),
            );
            send_wire(&mut server, &mut client);
        }
        let mut completed = false;
        for _ in 0..20 {
            send_wire(&mut client, &mut server);
            if let Some(Event::Message(m)) = server.give_above() {
                assert_eq!(m.recipients.len(), 2);
                assert_eq!(m.bytes, message().bytes);
                if service == Service::Lmtp {
                    respond(
                        &mut server,
                        Command::Deliver(vec![Decision::Accept, reject()]),
                    );
                } else {
                    respond(&mut server, Command::Decide(Decision::Accept));
                }
                completed = true;
            }
            send_wire(&mut server, &mut client);
            if completed {
                break;
            }
        }
        assert!(completed);
        let Some(Event::Results(outcomes)) = client.give_above() else {
            panic!()
        };
        assert_eq!(outcomes.len(), 3);
        assert_eq!(outcomes[1].stage, Stage::Recipient);
        assert_eq!(outcomes[0].reply.as_ref().unwrap().code, 250);
        assert_eq!(
            outcomes[2].reply.as_ref().unwrap().code,
            if service == Service::Lmtp { 550 } else { 250 }
        );
    }
}

#[test]
fn a_failed_first_local_delivery_resets_after_all_chunk_replies() {
    let (mut client, mut server) = pair(Service::Lmtp);
    respond(
        &mut client,
        Command::Send(Box::new(message()), Transfer::Chunks(1024)),
    );
    input(&mut server, &output(&mut client));
    for _ in 0..4 {
        assert!(matches!(
            server.give_above(),
            Some(Event::Sender(_) | Event::Recipient(_))
        ));
        respond(&mut server, Command::Decide(Decision::Accept));
        send_wire(&mut server, &mut client);
    }
    send_wire(&mut client, &mut server);
    assert!(matches!(server.give_above(), Some(Event::Message(_))));
    respond(
        &mut server,
        Command::Deliver(vec![reject(), Decision::Accept, Decision::Accept]),
    );
    send_wire(&mut server, &mut client);
    let Some(Event::Results(outcomes)) = client.give_above() else {
        panic!()
    };
    assert_eq!(outcomes[0].reply.as_ref().unwrap().code, 550);
    assert_eq!(outcomes[2].reply.as_ref().unwrap().code, 250);
    let mut premature = server.clone();
    input(&mut premature, b"MAIL FROM:<>\r\n");
    assert!(output(&mut premature).starts_with(b"503 "));
    let reset = output(&mut client);
    assert_eq!(reset, b"RSET\r\n");
    input(&mut server, &reset);
    send_wire(&mut server, &mut client);
    assert!(client.room_above());
}

#[test]
fn client_tls_example_renegotiates_extensions_and_forgets_early_replies() {
    let config = Config {
        name: "mail.example.com".into(),
        transport: Transport::StartTls,
        ..Config::default()
    };
    let mut c = endpoint(Role::Client, config);
    input(&mut c, b"220 mail.imc.org SMTP service ready\r\n");
    assert_eq!(output(&mut c), b"EHLO mail.example.com\r\n");
    input(&mut c,b"250-mail.imc.org offers a warm hug of welcome\r\n250-8BITMIME\r\n250-STARTTLS\r\n250-AUTH PLAIN\r\n250 DSN\r\n");
    assert!(matches!(c.give_above(), Some(Event::Ready(_))));
    respond(&mut c, Command::StartTls);
    assert_eq!(output(&mut c), b"STARTTLS\r\n");
    input(&mut c, b"220 Go ahead\r\n250 untrusted reply\r\n");
    assert!(matches!(c.give_above(), Some(Event::StartTls)));
    respond(&mut c, Command::TlsEstablished);
    assert_eq!(output(&mut c), b"EHLO mail.example.com\r\n");
    assert!(c.give_above().is_none());
    input(
        &mut c,
        b"250-mail.imc.org touches your hand gently for a moment\r\n250-8BITMIME\r\n250 DSN\r\n",
    );
    assert!(matches!(c.give_above(), Some(Event::Ready(_))));
    assert!(matches!(
        c.take_above(
            Time::from_micros(1),
            Command::Authenticate(Mechanism::Plain, credentials(), String::new())
        ),
        Err((Refusal::Policy, _))
    ));
}

#[test]
fn submission_auth_example_and_repeat_refusal() {
    let mut s = server(Config {
        service: Service::Submission,
        transport: Transport::Encrypted,
        ..Config::default()
    });
    input(&mut s, b"MAIL FROM:<>\r\n");
    assert!(output(&mut s).starts_with(b"530 "));
    input(&mut s, b"AUTH PLAIN dGVzdAB0ZXN0ADEyMzQ=\r\n");
    let Some(Event::Verify(c)) = s.give_above() else {
        panic!()
    };
    assert_eq!(c.username, "test");
    assert_eq!(c.authorization, "test");
    assert_eq!(c.password, "1234");
    respond(&mut s, Command::Verified(true));
    assert!(matches!(s.give_above(), Some(Event::Authenticated)));
    assert_eq!(output(&mut s), b"235 2.7.0 Authentication successful\r\n");
    input(&mut s, b"AUTH LOGIN\r\nMAIL FROM:<user@local>\r\n");
    let lines = String::from_utf8(output(&mut s)).unwrap();
    assert!(lines.starts_with("503 "));
    assert!(lines.contains("554 "));
}

#[test]
fn overlong_challenge_response_is_drained_as_one_line() {
    let mut s = server(Config {
        transport: Transport::Encrypted,
        limits: Limits {
            sasl: fictionet_proto_sasl::Limits {
                bytes: 128,
                ..Default::default()
            },
            ..Limits::default()
        },
        ..Config::default()
    });
    input(&mut s, b"AUTH PLAIN\r\n");
    assert_eq!(output(&mut s), b"334 \r\n");
    input(&mut s, &[b'A'; 512]);
    input(&mut s, b"QUIT\r\nNOOP\r\n");
    assert_eq!(
        output(&mut s),
        b"500 5.5.6 Authentication line too long\r\n250 2.0.0 OK\r\n"
    );
    assert!(s.give_above().is_none());
}

#[test]
fn ambiguous_chunk_count_does_not_expose_commands() {
    let mut s = server(Config::default());
    begin(&mut s);
    for invalid in [
        b"BDAT +4\r\nQUIT\r\n".as_slice(),
        b"BDAT 4 \xff\r\nQUIT\r\n",
        b"BDAT 18446744073709551616\r\nQUIT\r\n",
    ] {
        let mut copy = s.clone();
        input(&mut copy, invalid);
        assert!(matches!(
            copy.give_above(),
            Some(Event::Closed(End::Protocol))
        ));
        assert_eq!(output(&mut copy), b"");
    }
}

#[test]
fn local_delivery_example_keeps_completed_replies_on_eof() {
    let mut c = endpoint(
        Role::Client,
        Config {
            name: "foo.edu".into(),
            service: Service::Lmtp,
            ..Config::default()
        },
    );
    input(&mut c, b"220 foo.edu LMTP server ready\r\n");
    assert_eq!(output(&mut c), b"LHLO foo.edu\r\n");
    input(&mut c, b"250-foo.edu\r\n250-PIPELINING\r\n250 SIZE\r\n");
    assert!(matches!(c.give_above(), Some(Event::Ready(_))));
    let mail = Mail::parse("MAIL FROM:<chris@bar.com>").unwrap();
    let mut recipients = Vec::new();
    for to in ["pat", "jones", "green"] {
        recipients.push(Recipient {
            to: format!("{to}@foo.edu"),
            ..Recipient::default()
        });
    }
    let msg = Message {
        mail,
        recipients,
        bytes: b"Blah blah blah...\r\n..etc. etc. etc.\r\n".to_vec(),
    };
    respond(&mut c, Command::Send(Box::new(msg), Transfer::Data));
    output(&mut c);
    input(
        &mut c,
        b"250 OK\r\n250 OK\r\n550 No such user here\r\n250 OK\r\n",
    );
    assert_eq!(output(&mut c), b"DATA\r\n");
    input(&mut c, b"354 Start mail input; end with <CRLF>.<CRLF>\r\n");
    assert_eq!(
        output(&mut c),
        b"Blah blah blah...\r\n...etc. etc. etc.\r\n.\r\n"
    );
    input(&mut c, b"250 OK\r\n");
    let mut lost = c.clone();
    lost.take_below(Time::from_micros(1), Read::Closed).unwrap();
    let Some(Event::Results(partial)) = lost.give_above() else {
        panic!()
    };
    assert_eq!(partial[0].reply.as_ref().unwrap().code, 250);
    assert_eq!(partial[1].stage, Stage::Recipient);
    assert_eq!(partial[2].stage, Stage::Interrupted);
    input(&mut c, b"452 <green@foo.edu> is temporarily over quota\r\n");
    let Some(Event::Results(complete)) = c.give_above() else {
        panic!()
    };
    assert_eq!(complete[2].reply.as_ref().unwrap().code, 452);
    assert_eq!(complete[2].recipient.to, "green@foo.edu");
}

#[test]
fn nonextended_fallback_and_no_recipient_reset() {
    let mut c = endpoint(Role::Client, Config::default());
    input(&mut c, b"220 ready\r\n");
    output(&mut c);
    input(&mut c, b"500 unknown\r\n");
    assert_eq!(output(&mut c), b"HELO localhost\r\n");
    input(&mut c, b"250 hello\r\n");
    assert!(matches!(c.give_above(), Some(Event::Ready(_))));
    let msg = Message {
        mail: Mail::default(),
        recipients: vec![Recipient {
            to: "postmaster".into(),
            ..Recipient::default()
        }],
        bytes: vec![],
    };
    respond(&mut c, Command::Send(Box::new(msg), Transfer::Data));
    assert_eq!(output(&mut c), b"MAIL FROM:<>\r\n");
    input(&mut c, b"250 ok\r\n");
    assert_eq!(output(&mut c), b"RCPT TO:<postmaster>\r\n");
    input(&mut c, b"451 try later\r\n");
    assert!(matches!(c.give_above(),Some(Event::Results(r)) if r[0].stage==Stage::Recipient));
    assert_eq!(output(&mut c), b"RSET\r\n");
    input(&mut c, b"250 OK\r\n");
    respond(&mut c, Command::Quit);
    assert_eq!(output(&mut c), b"QUIT\r\n");
}

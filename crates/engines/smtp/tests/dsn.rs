//! Delivery notifications use the envelope rather than message headers.
use fictionet_engine_smtp::{Attempt, Mail, Message, Recipient};
use fictionet_proto_message::{Date, Limits, Message as Parsed};
use fictionet_proto_smtp::{Action, Report, Return};

fn original() -> Message {
    let mail = Mail::parse("MAIL FROM:<Alice@Example.ORG> RET=HDRS ENVID=QQ314159").unwrap();
    let bob = Recipient::parse(
        "RCPT TO:<Bob@Example.COM> NOTIFY=SUCCESS,FAILURE ORCPT=rfc822;Bob@Example.COM",
    )
    .unwrap();
    let ignored = Recipient::parse("RCPT TO:<hidden@example.com> NOTIFY=NEVER").unwrap();
    Message {
        mail,
        recipients: vec![bob, ignored],
        bytes: b"From: unrelated@example.com\r\nSubject: hello\r\n\r\nprivate\r\n".to_vec(),
    }
}
fn failed() -> Attempt {
    Attempt {
        action: Action::Failed,
        status: "5.1.1".parse().unwrap(),
        relay: Some(("mx.example.com".into(), "550 mailbox unknown".into())),
    }
}

#[test]
fn headers_only_preserves_identity_and_honors_never() {
    let date = "Thu, 7 Jul 1994 17:15:49 -0400".parse::<Date>().unwrap();
    let report = original()
        .notification(
            &[Some(failed()), Some(failed())],
            "relay.example.org",
            date,
            "dsn",
        )
        .unwrap()
        .unwrap();
    assert_eq!(report.mail, Mail::default());
    assert_eq!(report.recipients[0].to, "Alice@Example.ORG");
    let parsed = Parsed::parse(&report.bytes, Limits::default()).unwrap();
    assert_eq!(
        parsed.media.parameter("report-type"),
        Some("delivery-status")
    );
    assert_eq!(parsed.parts.len(), 3);
    assert_eq!(parsed.parts[1].media.kind, "message/delivery-status");
    let status = Report::parse(std::str::from_utf8(parsed.parts[1].body).unwrap()).unwrap();
    assert_eq!(status.envid.as_deref(), Some("QQ314159"));
    assert_eq!(status.deliveries.len(), 1);
    let delivery = &status.deliveries[0];
    assert_eq!(delivery.remote.as_deref(), Some("dns; mx.example.com"));
    assert_eq!(delivery.original.as_deref(), Some("rfc822;Bob@Example.COM"));
    assert_eq!(parsed.parts[2].media.kind, "text/rfc822-headers");
    let text = std::str::from_utf8(&report.bytes).unwrap();
    assert!(!text.contains("private"));
    assert!(!text.contains("hidden"));
    assert_eq!(
        report
            .notification(&[Some(failed())], "relay.example.org", date, "other")
            .unwrap(),
        None
    );
}

#[test]
fn full_failure_includes_the_original_and_refuses_delimiter_collisions() {
    let date = "21 Nov 97 09:55 GMT".parse::<Date>().unwrap();
    let mut msg = original();
    msg.mail.ret = Some(Return::Full);
    let report = msg
        .notification(&[Some(failed()), None], "relay.example.org", date, "dsn")
        .unwrap()
        .unwrap();
    let parsed = Parsed::parse(&report.bytes, Limits::default()).unwrap();
    assert_eq!(parsed.parts[2].parts[0].raw, msg.bytes);
    msg.bytes.extend_from_slice(b"--dsn--\r\n");
    assert!(
        msg.notification(&[Some(failed()), None], "relay.example.org", date, "dsn")
            .is_err()
    );
}

#[test]
fn international_status_and_returned_headers_follow_the_return_path() {
    let date = "21 Nov 97 09:55 GMT".parse::<Date>().unwrap();
    let mut msg = original();
    msg.mail.utf8 = true;
    msg.recipients[0] =
        Recipient::parse(r"RCPT TO:<李@example.net> ORCPT=utf-8;李\x{2B}tag@example.net").unwrap();
    assert_eq!(
        msg.recipients[0].original.as_deref(),
        Some("utf-8;李+tag@example.net")
    );
    let wire = msg.recipients[0].write().unwrap();
    let wire = std::str::from_utf8(&wire).unwrap();
    assert!(wire.contains(r"ORCPT=utf-8;\x{674E}\x{2B}tag@example.net"));
    msg.bytes = "Subject: 你好\r\n\r\nbody\r\n".as_bytes().to_vec();
    for sender in ["alice@example.com", "李@example.com"] {
        msg.mail.from = sender.into();
        let report = msg
            .notification(&[Some(failed()), None], "relay.example.org", date, "dsn")
            .unwrap()
            .unwrap();
        assert_eq!(report.mail.utf8, !sender.is_ascii());
        assert_eq!(report.bytes.is_ascii(), sender.is_ascii());
        let parsed = Parsed::parse(&report.bytes, Limits::default()).unwrap();
        let status = &parsed.parts[1];
        assert_eq!(status.media.kind, "message/global-delivery-status");
        let machine =
            Report::parse(std::str::from_utf8(&status.decoded().unwrap()).unwrap()).unwrap();
        assert_eq!(machine.deliveries[0].recipient, "utf-8; 李@example.net");
        assert_eq!(parsed.parts[2].media.kind, "message/global-headers");
        assert_eq!(
            parsed.parts[2].decoded().unwrap(),
            "Subject: 你好\r\n".as_bytes()
        );
    }
}

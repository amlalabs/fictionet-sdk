//! SMTP command and delivery examples.
use fictionet_proto_smtp::{
    Action, Body, Error, Mail, Mx, Notify, Recipient, Reply, Report, Retry, RouteError, Status,
    exchangers,
};

#[test]
fn extended_mail_examples_preserve_case_and_decode_xtext() {
    let size = Mail::parse("MAIL FROM:<ned@thor.innosoft.com> SIZE=500000").unwrap();
    assert_eq!(size.size, Some(500_000));
    let body = Mail::parse("MAIL FROM:<ned@ymir.claremont.edu> BODY=8BITMIME").unwrap();
    assert_eq!(body.body, Some(Body::EightBit));
    for wire in [
        "MAIL FROM:<e=mc2@example.com> AUTH=e+3Dmc2@example.com",
        "MAIL FROM:<john+@example.org> AUTH=<>",
        "MAIL FROM:<Alice@Example.ORG> RET=HDRS ENVID=QQ314159",
        "MAIL FROM:<用户@例子.test> SMTPUTF8",
        "MAIL FROM:<>",
    ] {
        let mail = Mail::parse(wire).unwrap();
        assert_eq!(mail.write().unwrap(), format!("{wire}\r\n").as_bytes());
    }
    let rcpt = Recipient::parse(
        "RCPT TO:<Bob@Example.COM> NOTIFY=SUCCESS,FAILURE ORCPT=rfc822;Bob@Example.COM",
    )
    .unwrap();
    assert_eq!(rcpt.original.as_deref(), Some("rfc822;Bob@Example.COM"));
    assert!(rcpt.requests(&body, Notify::Success));
    assert!(!rcpt.requests(&Mail::default(), Notify::Failure));
}

#[test]
fn obsolete_routes_and_quoted_paths_keep_the_mailbox() {
    let mail = Mail::parse("mail from:<@ONE,@TWO:JOE@THREE>").unwrap();
    assert_eq!(mail.from, "JOE@THREE");
    let rcpt = Recipient::parse("RcPt To:<\"ab> c\"@[IPv6:2001:db8::1]>").unwrap();
    assert_eq!(rcpt.to, "\"ab> c\"@[IPv6:2001:db8::1]");
    assert_eq!(
        Recipient::parse("RCPT TO:<postMASTER>").unwrap().to,
        "postMASTER"
    );
}

#[test]
fn reject_duplicate_or_malformed_parameters_and_command_injection() {
    for s in [
        "MAIL FROM:<> SIZE=1 size=1",
        "MAIL FROM:<> BODY=8BITMIME BODY=7BIT",
        "MAIL FROM:<> SMTPUTF8 smtputf8",
        "MAIL FROM:<> RET=HDRS RET=FULL",
    ] {
        assert_eq!(Mail::parse(s), Err(Error::Duplicate));
    }
    for s in [
        "MAIL FROM:<> SIZE=+1",
        "MAIL FROM:<> ENVID=+0A",
        "MAIL FROM:<> AUTH=not-a-mailbox",
        "MAIL FROM:<> AUTH=<user@example.com>",
        "MAIL FROM:<> AUTH=abc@@example.com",
        "MAIL FROM:<ü@example.com>",
        "MAIL FROM:<> SMTPUTF8=yes",
        "MAIL FROM:<a..b@a.b>",
        "MAIL FROM:<a@b_c>",
    ] {
        assert!(Mail::parse(s).is_err());
    }
    assert!(Recipient::parse("RCPT TO:<a@b> NOTIFY=FAILURE,NEVER").is_err());
    let r = Recipient {
        to: "a@example.com>\r\nDATA\r\n<evil".into(),
        ..Recipient::default()
    };
    assert!(r.write().is_err());
}

#[test]
fn enhanced_replies_keep_the_primary_class() {
    let (r, more) = Reply::line("550 5.1.1 Mailbox \"nosuchuser\" does not exist").unwrap();
    assert!(!more);
    assert_eq!(
        r.status(),
        Some(Status {
            class: 5,
            subject: 1,
            detail: 1
        })
    );
    assert_eq!(Reply::line("550 4.1.1 wrong").unwrap().0.status(), None);
    for s in ["1.0.0", "2.0.00", "5.1.1234", "4. 2.0", "4.1.2.3"] {
        assert!(s.parse::<Status>().is_err());
    }
    let multi = Reply {
        code: 250,
        text: "foo.edu\nPIPELINING\nSIZE".into(),
    };
    assert_eq!(
        multi.write().unwrap(),
        b"250-foo.edu\r\n250-PIPELINING\r\n250 SIZE\r\n"
    );
}

#[test]
fn delivery_report_timeout_example() {
    let body = "Reporting-MTA: dns; cs.utk.edu\r\n\r\nOriginal-Recipient: rfc822;louisl@larry.slip.umd.edu\r\nFinal-Recipient: rfc822;louisl@larry.slip.umd.edu\r\nAction: failed\r\nStatus: 4.0.0\r\nDiagnostic-Code: smtp; 426 connection timed out\r\nLast-Attempt-Date: Thu, 7 Jul 1994 17:15:49 -0400\r\n";
    let report = Report::parse(body).unwrap();
    assert_eq!(report.deliveries[0].action, Action::Failed);
    assert_eq!(Report::parse(&report.write().unwrap()).unwrap(), report);
    assert!(Report::parse("Reporting-MTA: dns; cs.utk.edu\r\n\r\nStatus: 4.0.0").is_err());
}

#[test]
fn mx_preference_random_ties_null_mx_and_relay_loops() {
    let name = "example.net";
    let mx = Mx {
        host: "a.example.net",
        preference: 10,
        rank: 9,
        local: false,
    };
    let local = Mx {
        host: "local.example.net",
        preference: 20,
        local: true,
        ..mx
    };
    let answers = [
        local,
        Mx {
            preference: 20,
            ..mx
        },
        mx,
        Mx {
            host: "b.example.net",
            rank: 1,
            ..mx
        },
        Mx {
            preference: 5,
            host: "first.example.net",
            ..mx
        },
    ];
    assert_eq!(
        exchangers(name, &answers).unwrap(),
        ["first.example.net", "b.example.net", "a.example.net"]
    );
    assert_eq!(exchangers(name, &[local]), Err(RouteError::Loop));
    assert_eq!(exchangers(name, &[]).unwrap(), [name]);
    assert_eq!(
        exchangers(
            name,
            &[Mx {
                host: ".",
                preference: 0,
                ..mx
            }]
        ),
        Err(RouteError::NoMail)
    );
    assert_eq!(
        exchangers(name, &[Mx { host: "bad@", ..mx }]),
        Err(RouteError::Invalid)
    );
}

#[test]
fn temporary_failures_back_off_and_expire_without_clock_overflow() {
    let p = Retry::default();
    assert_eq!(p.next(10, 10, 1), Some(1810));
    assert_eq!(p.next(10, 1810, 2), Some(5410));
    assert_eq!(p.next(0, 120_000, 99), Some(134_400));
    assert_eq!(p.next(0, 431_000, 99), None);
    assert_eq!(p.next(u64::MAX, u64::MAX, 1), None);
}

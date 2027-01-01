//! Stored mail and freshly composed mail.
use fictionet_proto_message::{
    Address, Content, Date, Draft, Error, Limits, Mailbox, Media, Message, Part, Transfer,
    addresses, decode_words, encode_words, message_ids,
};

#[test]
fn obsolete_addresses_and_dates() {
    let a = addresses("Mary Smith <@node.test:mary@example.net>, , jdoe@test  . example").unwrap();
    assert!(
        matches!(&a[..],[Address::Mailbox(m),Address::Mailbox(j)] if m.local=="mary" && j.domain=="test.example")
    );
    let date = "21 Nov 97 09:55:06 GMT".parse::<Date>().unwrap();
    assert_eq!(date.to_string(), "Fri, 21 Nov 1997 09:55:06 +0000");
    let old = "Fri, 21 Nov 1997 09(comment):   55  :  06 -0600"
        .parse::<Date>()
        .unwrap();
    assert_eq!(old.offset, Some(-360));
    assert!("Mon, 21 Nov 1997 09:55:06 GMT".parse::<Date>().is_err());
    assert!("29 Feb 1900 00:00 GMT".parse::<Date>().is_err());
    assert_eq!(
        message_ids("<1234   @   local(blah)  .machine .example> <a@b>"),
        ["1234@local.machine.example", "a@b"]
    );
}

#[test]
fn field_order_folding_and_group_members() {
    let wire=b"From  : John Doe <jdoe@machine(comment).  example>\r\nTo: A: \"Jane, M\" <j@x>,\r\n \"a,b\"@[IPv6:::1];, B:;\r\nX: 1\r\nX: 2\r\n\r\n\xff";
    let m = Message::parse(wire, Limits::default()).unwrap();
    assert_eq!(m.raw, wire);
    assert_eq!(m.body, b"\xff");
    assert_eq!(m.fields[3].raw, b"X: 2\r\n");
    let a = addresses(&m.field("to").unwrap().unfolded()).unwrap();
    assert!(
        matches!(&a[..],[Address::Group{members,..},Address::Group{members:b,..}] if members.len()==2&&b.is_empty())
    );
}

#[test]
fn encoded_words_and_extended_parameters() {
    assert_eq!(
        decode_words("=?ISO-8859-1?Q?a?= \t =?ISO-8859-2?Q?_b?="),
        "a b"
    );
    assert_eq!(
        decode_words("=?iso-8859-1?q?this=20is=20some=20text?="),
        "this is some text"
    );
    let s = "日本語 é".repeat(50);
    assert_eq!(decode_words(&encode_words(&s)), s);
    let m = Media::parse(
        "application/x-stuff; title*2=\"isn't it!\"; title*0*=us-ascii'en'This%20is%20even%20more%20; title*1*=%2A%2A%2Afun%2A%2A%2A%20",
    );
    assert_eq!(
        m.parameter("title"),
        Some("This is even more ***fun*** isn't it!")
    );
}

#[test]
fn outer_boundary_ends_truncated_multipart() {
    let b=b"Content-Type: multipart/mixed; boundary=top\r\n\r\nintro\r\n--top\r\nContent-Type: multipart/mixed; boundary=deep\r\n\r\n--deep\r\n\r\none\r\n--top\r\n\r\ntwo\r\n--top--\r\nend";
    let m = Message::parse(b, Limits::default()).unwrap();
    assert_eq!(m.parts[0].parts[0].body, b"one");
    assert_eq!(m.parts[1].body, b"two");
    for limit in [
        Limits {
            depth: 1,
            ..Limits::default()
        },
        Limits {
            parts: 3,
            ..Limits::default()
        },
        Limits {
            headers: 50,
            ..Limits::default()
        },
    ] {
        assert_eq!(Message::parse(b, limit), Err(Error::Limit));
    }
}

fn draft() -> Draft {
    Draft {
        from: Mailbox {
            name: Some("John Doe".into()),
            local: "jdoe".into(),
            domain: "machine.example".into(),
        },
        date: "Fri, 21 Nov 1997 09:55:06 -0600".parse().unwrap(),
        to: addresses("Mary Smith <mary@example.net>").unwrap(),
        cc: vec![],
        reply_to: vec![],
        subject: "Saying Hello".into(),
        id: Some("1234@local.machine.example".into()),
        references: vec![],
        in_reply_to: vec![],
        body: Part {
            filename: None,
            content: Content::Data {
                media: "text/plain".into(),
                transfer: Transfer::SevenBit,
                bytes: b"This is a message just to say hello.\r\nSo, \"Hello\".\r\n".to_vec(),
            },
        },
    }
}

#[test]
fn mixed_attachments_and_enclosed_message_round_trip() {
    let mut d = draft();
    d.subject = "A subject with spaces 日本語".repeat(8);
    let file = "résumé;长.txt".repeat(5);
    let bytes: Vec<u8> = (0..=255).collect();
    let mut parts = vec![Part {
        filename: None,
        content: Content::Message(Box::new(draft())),
    }];
    for transfer in [Transfer::Base64, Transfer::QuotedPrintable] {
        parts.push(Part {
            filename: Some(file.clone()),
            content: Content::Data {
                media: "application/octet-stream".into(),
                transfer,
                bytes: bytes.clone(),
            },
        });
    }
    d.body.content = Content::Multipart {
        subtype: "mixed".into(),
        boundary: "simple boundary".into(),
        parts,
    };
    let wire = d.write().unwrap();
    let m = Message::parse(&wire, Limits::default()).unwrap();
    assert_eq!(
        decode_words(&m.field("Subject").unwrap().unfolded()),
        d.subject
    );
    assert_eq!(m.parts[0].parts[0].raw, draft().write().unwrap());
    for part in &m.parts[1..] {
        assert_eq!(part.filename(), Some(file.as_str()));
        assert_eq!(part.decoded().unwrap(), bytes);
    }
}

#[test]
fn writing_refuses_bad_framing() {
    let mut d = draft();
    d.subject.push_str("\r\nBcc: x");
    assert_eq!(d.write(), Err(Error::Header));
    let mut d = draft();
    d.from.local = "name..here".into();
    assert_eq!(d.write(), Err(Error::Address));
    let mut d = draft();
    let mut part = d.body.clone();
    if let Content::Data { bytes, .. } = &mut part.content {
        *bytes = b"--outer-extra".to_vec();
    }
    d.body.content = Content::Multipart {
        subtype: "mixed".into(),
        boundary: "outer".into(),
        parts: vec![part],
    };
    assert_eq!(d.write(), Err(Error::Boundary));
}

#[test]
fn encoded_subject_and_address_examples() {
    let s = "=?ISO-8859-1?B?SWYgeW91IGNhbiByZWFkIHRoaXMgeW8=?= =?ISO-8859-2?B?dSB1bmRlcnN0YW5kIHRoZSBleGFtcGxlLg==?=";
    assert_eq!(
        decode_words(s),
        "If you can read this you understand the example."
    );
    let list = addresses("=?ISO-8859-1?Q?Patrik_F=E4ltstr=F6m?= <paf@nada.kth.se>").unwrap();
    assert!(matches!(&list[0],Address::Mailbox(m) if m.name.as_deref()==Some("Patrik Fältström")));
    let list = addresses(r#""A < B" <"x<y"@example.net>"#).unwrap();
    assert!(matches!(&list[0],Address::Mailbox(m) if m.local==r#""x<y""#));
}

#[test]
fn attachment_dates_and_transport_padding() {
    let bytes=b"Content-Type: image/jpeg\r\nContent-Disposition: attachment; filename=genome.jpeg;\r\n modification-date=\"Wed, 12 Feb 1997 16:29:51 -0500\";\r\nContent-Transfer-Encoding: quoted-printable\r\n\r\n=FF= \t\r\n=00=20 \r\n";
    let part = Message::parse(bytes, Limits::default()).unwrap();
    assert_eq!(part.filename(), Some("genome.jpeg"));
    let modified = part
        .disposition
        .as_ref()
        .unwrap()
        .parameter("modification-date")
        .unwrap();
    assert_eq!(modified.parse::<Date>().unwrap().day, 12);
    assert_eq!(part.decoded().unwrap(), b"\xff\0 \r\n");
}

#[test]
fn digest_default_and_outer_comments() {
    let bytes=b"Content-Type: multipart/digest (weekly); boundary=\"digest\"\r\n\r\n--digest \t\r\n\r\nSubject: one\r\n\r\ntext\r\n--digest--\r\n";
    let msg = Message::parse(bytes, Limits::default()).unwrap();
    assert_eq!(msg.parts[0].media.kind, "message/rfc822");
    assert_eq!(msg.parts[0].parts[0].body, b"text");
}

#[test]
fn structured_mime_comments_do_not_change_the_type_or_encoding() {
    let raw = b"Content-Type: text (note) / plain; charset=utf-8\r\nContent-Transfer-Encoding: (nested (comment)) base64\r\n\r\nYQ==";
    let msg = Message::parse(raw, Limits::default()).unwrap();
    assert_eq!(msg.raw, raw);
    assert_eq!(msg.media.kind, "text/plain");
    assert_eq!(msg.decoded().unwrap(), b"a");
}

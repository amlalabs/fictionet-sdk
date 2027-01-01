//! Public codec transcripts and framing boundaries.
use fictionet_proto_imap::{
    Attribute, Command, Data, Decoder, Error, Frame, Limits, Literals, Mode, Progress, Request,
    Response, SequenceSet, Value, decode_mailbox, encode_mailbox, message,
};
use fictionet_proto_message::Message;

fn frame(bytes: &[u8], mode: Mode) -> Result<Frame, Error> {
    let mut d = Decoder::new(Limits::default());
    for (i, &c) in bytes.iter().enumerate() {
        if let Progress::Complete(f) = d.push(mode, c)? {
            assert_eq!(i + 1, bytes.len());
            return Ok(f);
        }
    }
    Err(Error::Syntax)
}
fn command(line: &str) -> Result<Request, Error> {
    frame(line.as_bytes(), Mode::Request(Literals::Plus))?.request(true)
}
fn reply(line: &[u8]) -> Response {
    frame(line, Mode::Response).unwrap().response().unwrap()
}

#[test]
fn published_commands_round_trip() {
    for line in [
        "abcd CAPABILITY",
        "a002 NOOP",
        "A001 NAMESPACE",
        "a042 ID NIL",
        "t2 LIST \"\" \"%\" RETURN (SPECIAL-USE)",
        "t3 LIST (SPECIAL-USE) \"\" \"*\"",
        "C01 ENABLE CONDSTORE",
        "a UID MOVE 42:69 foo",
        "A003 UID EXPUNGE 3000:3002",
        "A01 AUTHENTICATE PLAIN dGVzdAB0ZXN0AHRlc3Q=",
        "A001 LOGIN {11+}\r\nFRED FOOBAR {7+}\r\nfat man",
        "A142 SELECT INBOX (QRESYNC (3857529045 20010715194032001 1:198))",
        "A150 STORE 1:2 (UNCHANGEDSINCE 96) +FLAGS.SILENT \\Seen",
        "s100 UID FETCH 300:500 (FLAGS) (CHANGEDSINCE 12345 VANISHED)",
        "a SEARCH RETURN (ALL) MODSEQ 1234",
        "a SEARCH OR NOT MODSEQ 720162338 LARGER 50000",
        "A003 FETCH 4 ALL",
        "a001 FETCH 1 (BODY.PEEK[HEADER.FIELDS (DATE FROM)]<0.90> UID)",
        "A APPEND INBOX UTF8 (~{4+}\r\né\r\n)",
    ] {
        let request = command(&format!("{line}\r\n")).unwrap();
        let encoded = request.encode(Literals::Plus).unwrap().concat();
        assert_eq!(
            command(std::str::from_utf8(&encoded).unwrap()),
            Ok(request),
            "{line}"
        );
    }
}

#[test]
fn published_responses_round_trip() {
    for line in [
        "* NAMESPACE ((\"\" \"/\")) NIL NIL",
        "* ID (\"name\" \"Cyrus\" \"version\" \"1.5\" \"os\" \"sunos\")",
        "* OK [COPYUID 432432 42:69 1202:1229]",
        "* LIST (\\Sent \\HasNoChildren) \"/\" SentMail",
        "* OK [HIGHESTMODSEQ 715194045007]",
        "* VANISHED (EARLIER) 1:5,7:8,10:15",
        "* 14 FETCH (UID 1305 FLAGS (\\Seen \\Deleted))",
        "* SEARCH 2 5 6 (MODSEQ 1234)",
        "* ESEARCH (TAG \"a\") UID COUNT 0",
        "* ENABLED CONDSTORE",
        "* 3 RECENT",
        "* 22 EXPUNGE",
        "* 23 EXISTS",
        "A142 OK [READ-WRITE] SELECT completed",
        "* OK informational text {30}",
    ] {
        let r = reply(format!("{line}\r\n").as_bytes());
        assert_eq!(reply(&r.encode().unwrap()), r, "{line}");
    }
}

#[test]
fn binary_fetch_does_not_split_on_newlines_or_zero() {
    let bytes = b"* 1 FETCH (BINARY[1] ~{5}\r\n\0\r\n.) UID 17)\r\n";
    let Response::Data(Data::Fetch(1, items)) = reply(bytes) else {
        panic!()
    };
    assert_eq!(items[0].1, Value::Binary(b"\0\r\n.)".to_vec()));
    assert_eq!(items[1].1, Value::Atom("17".into()));
}

#[test]
fn synchronizing_zero_and_minus_cutoff() {
    let mut d = Decoder::new(Limits::default());
    for &c in b"a APPEND x {0}\r" {
        assert!(matches!(
            d.push(Mode::Request(Literals::Minus), c),
            Ok(Progress::More)
        ));
    }
    assert!(matches!(
        d.push(Mode::Request(Literals::Minus), 10),
        Ok(Progress::Continue(0))
    ));
    assert!(matches!(
        frame(b"a APPEND x {4097+}\r\n", Mode::Request(Literals::Minus)),
        Err(Error::TooBig)
    ));
    let bytes = format!("a APPEND x {{4096+}}\r\n{}\r\n", "a".repeat(4096));
    assert!(frame(bytes.as_bytes(), Mode::Request(Literals::Minus)).is_ok());
}

#[test]
fn malformed_commands_and_ambiguous_sets_are_rejected() {
    for s in [
        "+bad NOOP",
        "a+ NOOP",
        "x ENABLE",
        "x LOGIN u",
        "x ID (\"Name\" NIL \"name\" NIL)",
        "a UID FETCH 0 FLAGS",
        "b FETCH 5 (BODY[MIME])",
        "c UID FETCH 1:* FLAGS (VANISHED)",
        "a SELECT x (QRESYNC (1 2 (1:4 80:82)))",
        "b STORE * FLAGS (\\Recent)",
        "d AUTHENTICATE PLAIN =AAA",
        "e UID SEARCH",
        "f LIST (RECURSIVEMATCH) \"\" *",
        "g FETCH 1:* (MODSEQ) (CHANGEDSINCE 9223372036854775808)",
    ] {
        assert!(command(&format!("{s}\r\n")).is_err(), "{s}");
    }
    assert!(matches!(command("a NOOP\n"), Err(Error::LineEnding)));
    assert!(matches!(
        command("a NOOP\rb NOOP\r\n"),
        Err(Error::LineEnding)
    ));
    let set: SequenceSet = "1:4294967295".parse().unwrap();
    assert_eq!(set.ascending_len(), Some(u32::MAX));
}

#[test]
fn modified_utf7_example_and_invalid_shifts() {
    let wire = "~peter/mail/台北/日本語";
    let encoded = "~peter/mail/&U,BTFw-/&ZeVnLIqe-";
    assert_eq!(encode_mailbox(wire), encoded);
    assert_eq!(decode_mailbox(encoded).unwrap(), wire);
    assert_eq!(decode_mailbox("&-").unwrap(), "&");
    assert!(decode_mailbox("&AGE-").is_err());
}

#[test]
fn envelope_defaults_mime_and_partial_headers() {
    let raw=b"From: Pat <pat@example.com>\r\nSubject: hello\r\nContent-Type: multipart/mixed; boundary=x\r\n\r\n--x\r\nContent-Type: text/plain\r\nContent-Transfer-Encoding: base64\r\n\r\naGk=\r\n--x--\r\n";
    let msg = Message::parse(raw, fictionet_proto_message::Limits::default()).unwrap();
    let Value::List(env) = message::envelope(&msg) else {
        panic!()
    };
    assert_eq!(env.len(), 10);
    assert_eq!(env[2], env[3]);
    assert_eq!(env[2], env[4]);
    let Value::List(parts) = message::structure(&msg, true) else {
        panic!()
    };
    assert_eq!(parts[1], Value::Quoted("MIXED".into()));
    for (part, value) in [
        ("BINARY[1]", Value::Literal(b"hi".to_vec())),
        ("BINARY.SIZE[1]", Value::Atom("2".into())),
        (
            "BODY[HEADER.FIELDS (SUBJECT)]<9.5>",
            Value::Literal(b"hello".to_vec()),
        ),
        ("BODY[3]", Value::Atom("NIL".into())),
    ] {
        let Attribute::Section(s) = part.parse().unwrap() else {
            panic!()
        };
        assert_eq!(message::section(&msg, &s).unwrap(), value);
    }
}

#[test]
fn ordinary_literal_is_exact_even_when_it_looks_like_a_command() {
    let Command::Append(a) = command("a APPEND INBOX {8+}\r\nb NOOP\r\n\r\n")
        .unwrap()
        .command
    else {
        panic!()
    };
    assert_eq!(a.message, b"b NOOP\r\n");
}

#[test]
fn decoded_text_counts_and_slices_use_crlf() {
    let raw = b"Content-Type: text/plain\r\nContent-Transfer-Encoding: quoted-printable\r\n\r\na=0Ab=0Dc\r\n";
    let msg = Message::parse(raw, fictionet_proto_message::Limits::default()).unwrap();
    for (name, expected) in [
        ("BINARY[1]", Value::Literal(b"a\r\nb\r\nc\r\n".to_vec())),
        ("BINARY[1]<1.4>", Value::Literal(b"\r\nb\r".to_vec())),
        ("BINARY.SIZE[1]", Value::Atom("9".into())),
    ] {
        let Attribute::Section(s) = name.parse().unwrap() else {
            panic!()
        };
        assert_eq!(message::section(&msg, &s).unwrap(), expected);
    }
}

#[test]
fn invalid_fetch_items_and_unresolved_result_sets_are_rejected() {
    for line in [
        "* 1 FETCH (UID 0)",
        "* 1 FETCH (MODSEQ ())",
        "* 1 FETCH (MODSEQ (0))",
        "* 1 FETCH (FLAGS NIL)",
        "* 1 FETCH (RFC822.SIZE -3)",
        "* VANISHED 5:*",
        "* VANISHED (EARLIER) $",
        "* ESEARCH (TAG \"X\") ALL *",
    ] {
        assert!(
            frame(format!("{line}\r\n").as_bytes(), Mode::Response)
                .unwrap()
                .response()
                .is_err(),
            "{line}"
        );
    }
}

#[test]
fn append_and_fetch_dates_have_fixed_width() {
    for date in ["17-Jul-1996 02:44:25 -0700", " 7-Feb-2020 23:59:59 +0100"] {
        let req = command(&format!(
            "a APPEND INBOX (\\Seen) \"{date}\" {{2+}}\r\n\r\n\r\n"
        ))
        .unwrap();
        assert!(matches!(req.command, Command::Append(p) if p.date.as_deref()==Some(date)));
        let line = format!("* 1 FETCH (INTERNALDATE \"{date}\")\r\n");
        assert_eq!(reply(line.as_bytes()).encode().unwrap(), line.as_bytes());
    }
    for date in [
        "7-Feb-2020 23:59:59 +0100",
        "22-Jan-1999 58:00:00 +0000",
        "bad",
    ] {
        assert!(command(&format!("a APPEND INBOX \"{date}\" {{2+}}\r\n\r\n\r\n")).is_err());
    }
}

#[test]
fn quoted_field_names_select_the_original_folded_header() {
    let request = command("a FETCH 1 BODY.PEEK[HEADER.FIELDS (\"Subject\" From)]\r\n").unwrap();
    let Command::Fetch(f) = request.command else {
        panic!()
    };
    let [Attribute::Section(section)] = f.items.as_slice() else {
        panic!()
    };
    let raw = b"Subject: folded\r\n header\r\nTo: me\r\nFrom: someone\r\n\r\nbody\r\n";
    let msg = Message::parse(raw, fictionet_proto_message::Limits::default()).unwrap();
    assert_eq!(
        message::section(&msg, section).unwrap(),
        Value::Literal(b"Subject: folded\r\n header\r\nFrom: someone\r\n\r\n".to_vec())
    );
}

#[test]
fn bodystructure_uses_the_parsed_transfer_encoding_and_language_list() {
    let raw = b"Content-Type: text / plain\r\nContent-Transfer-Encoding: base64 (MIME)\r\nContent-Language: en, fr\r\n\r\naGk=\r\n";
    let msg = Message::parse(raw, fictionet_proto_message::Limits::default()).unwrap();
    let Value::List(fields) = message::structure(&msg, true) else {
        panic!()
    };
    assert_eq!(fields[0], Value::Quoted("TEXT".into()));
    assert_eq!(fields[5], Value::Quoted("BASE64".into()));
    assert_eq!(
        fields[10],
        Value::List(vec![Value::Quoted("en".into()), Value::Quoted("fr".into())])
    );
}

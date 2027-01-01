//! POP3 wire examples.
use fictionet_proto_pop3::{Block, Command, Error, Limits, Status, message, unique_id};

#[test]
fn requests_and_status_lines_from_the_dialogues() {
    let limits = Limits::default();
    for s in [
        "USER mrose",
        "PASS secret",
        "STAT",
        "LIST 2",
        "RETR 1",
        "TOP 1 10",
        "DELE 2",
        "UIDL",
        "CAPA",
        "STLS",
        "AUTH PLAIN dGVzdAB0ZXN0AHRlc3Q=",
        "AUTH PLAIN",
        "RSET",
        "NOOP",
        "QUIT",
    ] {
        let wire = format!("{s}\r\n");
        let cmd = Command::parse(wire.as_bytes(), limits).unwrap();
        assert_eq!(cmd.encode(limits).unwrap(), wire.as_bytes());
    }
    for s in [
        "+OK 2 320",
        "-ERR no such message, only 2 messages in maildrop",
        "+ ",
        "+ VXNlcm5hbWU6",
    ] {
        let wire = format!("{s}\r\n");
        assert_eq!(
            Status::parse(wire.as_bytes(), limits)
                .unwrap()
                .encode(limits)
                .unwrap(),
            wire.as_bytes()
        );
    }
    assert_eq!(
        Command::parse(b"PASS a b\r\n", limits),
        Ok(Command::Pass("a b".into()))
    );
}

#[test]
fn dot_transparency_top_and_header_boundary() {
    let limits = Limits::default();
    let raw = b"Subject: test\r\n\r\n.\r\n..two\r\n\xff\r\n";
    assert_eq!(
        message(raw, Some(0), limits).unwrap(),
        b"Subject: test\r\n\r\n.\r\n"
    );
    assert_eq!(
        message(raw, Some(1), limits).unwrap(),
        b"Subject: test\r\n\r\n..\r\n.\r\n"
    );
    let mut block = Block::default();
    let mut result = None;
    for row in message(raw, None, limits)
        .unwrap()
        .split_inclusive(|&c| c == 10)
    {
        assert!(result.is_none());
        result = block.push(row, true, limits).unwrap();
    }
    assert_eq!(result.as_deref(), Some(raw.as_slice()));
}

#[test]
fn reject_truncation_overflow_and_bad_base64() {
    let limits = Limits {
        headers: 4,
        ..Limits::default()
    };
    assert_eq!(message(b"X: x\r\n\r\n", None, limits), Err(Error::Limit));
    assert_eq!(
        message(b"\r\nx\n.\r\n", None, limits),
        Err(Error::LineEnding)
    );
    assert!(message(b"\r\nx\r.\r\n", None, limits).is_err());
    for s in [
        "RETR 0",
        "DELE 4294967296",
        "TOP 1 -1",
        "AUTH PLAIN =AAA",
        "USER a\r\nQUIT",
    ] {
        assert!(Command::parse(format!("{s}\r\n").as_bytes(), limits).is_err());
    }
    assert!(unique_id("whqtswO00WBw418f9t5JxYwZ"));
    assert!(!unique_id(&"X".repeat(71)));
    assert!(!unique_id("two words"));
}

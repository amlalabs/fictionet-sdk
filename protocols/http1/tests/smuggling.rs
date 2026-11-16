//! Ambiguous framing is refused independently of input boundaries.
use fictionet_codec::{Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_http1::http1::{Error, Event, Message};

fn ends(bytes: &[u8], cut: usize) -> Result<Vec<usize>, Error> {
    let mut reader = Message::<4096>::request();
    let mut ends = Vec::new();
    let mut offset = 0usize;
    let (before, after) = bytes.split_at(cut);
    for bytes in [before, after] {
        let mut source = Piece::new(bytes);
        loop {
            let progress = reader.step(Time(0), &mut source).is_some();
            let mut emitted = false;
            while let Some(event) = reader.next() {
                emitted = true;
                if matches!(event?, Fed::Last(Event::End)) {
                    ends.push(
                        offset.saturating_add(bytes.len().saturating_sub(source.as_ref().len())),
                    );
                    reader.reset();
                }
            }
            if !progress && !emitted {
                break;
            }
        }
        offset = offset.saturating_add(bytes.len());
    }
    reader.end()?;
    Ok(ends)
}

#[test]
fn valid_message_boundaries_follow_the_declared_length() -> Result<(), Error> {
    let body = b"GET /hidden HTTP/1.1\r\nHost: hidden\r\n\r\n";
    let head = format!(
        "POST / HTTP/1.1\r\nHost: example\r\nContent-Length: {}\r\n\r\n",
        body.len()
    );
    let next = b"GET /next HTTP/1.1\r\nHost: example\r\n\r\n";
    let mut wire = head.into_bytes();
    wire.extend_from_slice(body);
    let boundary = wire.len();
    wire.extend_from_slice(next);
    for cut in 0..=wire.len() {
        let positions = ends(&wire, cut)?;
        assert!(positions.len() == 2);
        assert!(positions.first().copied() == Some(boundary));
        assert!(positions.last().copied() == Some(wire.len()));
    }
    Ok(())
}

#[test]
fn ambiguous_or_malformed_framing_is_refused_at_every_cut() {
    for fields in [
        "Content-Length: 1\r\nContent-Length: 2",
        "Content-Length: 1, 2",
        "Content-Length: +1",
        "Content-Length: 1 0",
        "Content-Length: 18446744073709551616",
        "Transfer-Encoding: chunked\r\nContent-Length: 0",
        "Content-Length: 0\r\nTransfer-Encoding: chunked",
        "Transfer-Encoding: chunked, gzip",
        "Transfer-Encoding: chunked, chunked",
        "Transfer-Encoding: gzip",
        "Transfer-Encoding: gzip, chunked",
        "Transfer-Encoding: chunked;foo=bar",
        "Transfer-Encoding: ",
        "Transfer-Encoding : chunked",
        " Content-Length: 0",
        "Host: duplicate",
        "Content-Length: 0\r\n\tContent-Length: 8",
    ] {
        let wire = format!(
            "POST / HTTP/1.1\r\nHost: example\r\n{fields}\r\n\r\n0\r\n\r\nGET /hidden HTTP/1.1\r\nHost: hidden\r\n\r\n"
        );
        for cut in 0..=wire.len() {
            assert!(ends(wire.as_bytes(), cut).is_err());
        }
    }
}

#[test]
fn malformed_targets_hosts_and_chunk_endings_are_refused() {
    for wire in [
        &b"GET / HTTP/1.1\r\n\r\n"[..],
        b"GET / HTTP/1.1\r\nHost: [1::2::3]\r\n\r\n",
        b"GET / HTTP/1.1\r\nHost: name:65536\r\n\r\n",
        b"CONNECT /path HTTP/1.1\r\nHost: example\r\n\r\n",
        b"GET * HTTP/1.1\r\nHost: example\r\n\r\n",
        b"GET http:///path HTTP/1.1\r\nHost: example\r\n\r\n",
        b"GET /#fragment HTTP/1.1\r\nHost: example\r\n\r\n",
        b"GET / HTTP/1.1\nHost: example\r\n\r\n",
        b"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        b"POST / HTTP/1.1\r\nHost:\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nxX\n0\r\n\r\n",
    ] {
        for cut in 0..=wire.len() {
            assert!(ends(wire, cut).is_err());
        }
    }
}

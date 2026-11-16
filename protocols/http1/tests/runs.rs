//! Input boundaries and visible runs preserve the same message and remainder.

use fictionet_codec::{Fed, Parse};
use fictionet_core::{FromIter, Piece, SM, Source, Time};
use fictionet_proto_http1::http1::{Error, Event, Message, Method};

fn drain<const CAP: usize, I: Source<u8>>(
    parser: &mut Message<CAP>,
    input: &mut I,
    events: &mut Vec<Fed<Event>>,
) -> Result<(), Error> {
    loop {
        let progress = parser.step(Time(0), input).is_some();
        let mut emitted = false;
        while let Some(event) = parser.next() {
            emitted = true;
            let event = event?;
            if let Fed::More(Event::Body(span)) = event {
                if let Some(Fed::More(Event::Body(previous))) = events.last_mut() {
                    assert!(previous.end <= span.start);
                    if previous.end == span.start {
                        previous.end = span.end;
                        continue;
                    }
                }
            }
            events.push(event);
        }
        if !progress && !emitted {
            return Ok(());
        }
    }
}

fn read<'a, const CAP: usize>(
    mut parser: Message<CAP>,
    pieces: impl Iterator<Item = &'a [u8]>,
    runs: bool,
) -> Result<(Vec<Fed<Event>>, usize), Error> {
    let mut events = Vec::new();
    let mut used = 0usize;
    for bytes in pieces {
        let left = if runs {
            let mut input = Piece::new(bytes);
            drain(&mut parser, &mut input, &mut events)?;
            input.len()
        } else {
            let mut input = FromIter(bytes.iter().copied());
            drain(&mut parser, &mut input, &mut events)?;
            input.0.len()
        };
        used = used.saturating_add(bytes.len().saturating_sub(left));
    }
    parser.end()?;
    drain(&mut parser, &mut Piece::new(&[][..]), &mut events)?;
    Ok((events, used))
}

fn cuts<const CAP: usize>(bytes: &[u8], response: bool) {
    let make = || {
        if response {
            Message::<CAP>::response(Method::Other)
        } else {
            Message::<CAP>::request()
        }
    };
    let whole = read(make(), core::iter::once(bytes), true);
    assert_eq!(read(make(), core::iter::once(bytes), false), whole);
    for cut in 0..=bytes.len() {
        let (before, after) = bytes.split_at(cut);
        assert_eq!(read(make(), [before, after].into_iter(), true), whole);
    }
    for size in [1, 2, 3, 7, 31, 32, 33, 64, 65] {
        assert_eq!(read(make(), bytes.chunks(size), true), whole);
    }
}

#[test]
fn messages_and_errors_are_independent_of_cuts_and_runs() {
    for (bytes, response) in [
        (&b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n"[..], false),
        (&b"OPTIONS * HTTP/1.1\r\nHost: example.com\r\n\r\n"[..], false),
        (&b"CONNECT example.com:443 HTTP/1.1\r\nHost: example.com:443\r\n\r\n"[..], false),
        (&b"GET http://example.com/a?q=x HTTP/1.1\r\nHost: example.com\r\n\r\n"[..], false),
        (&b"POST / HTTP/1.1\r\nHost: example.com\r\nContent-Length: 3\r\n\r\nabcnext"[..], false),
        (&b"POST / HTTP/1.1\r\nHost: example.com\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\nX-End: yes\r\n\r\n"[..], false),
        (&b"GET / HTTP/1.0\r\n\r\n"[..], false),
        (&b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"[..], true),
        (&b"HTTP/1.1 204 No Content\r\n\r\n"[..], true),
        (&b"HTTP/1.0 200 OK\r\n\r\nbody"[..], true),
        (&b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\n\r\n"[..], true),
        (&b"GET / HTTP/1.1\r\nHost: [::1]:80\r\nX-Value: \t abc \t\r\n\r\n"[..], false),
        (&b"GET / HTTP/1.1\r\nHost: example.com\r\nContent-Length: 1, 2\r\n\r\n"[..], false),
        (&b"GET / HTTP/1.1\r\nHost: example.com\r\nTransfer-Encoding: gzip\r\n\r\n"[..], false),
    ] {
        cuts::<4096>(bytes, response);
        for at in 0..bytes.len() {
            for replacement in [0, 9, 10, 13, 32, 33, 35, 44, 47, 48, 49, 58, 59, 64, 65, 90, 91, 93, 97, 122, 127, 255] {
                let mut changed = bytes.to_vec();
                if let Some(byte) = changed.get_mut(at) { *byte = replacement; }
                cuts::<4096>(&changed, response);
            }
            let mut dropped = bytes.to_vec();
            dropped.remove(at);
            cuts::<4096>(&dropped, response);
            let mut doubled = bytes.to_vec();
            if let Some(byte) = bytes.get(at) { doubled.insert(at, *byte); }
            cuts::<4096>(&doubled, response);
        }
        cuts::<0>(bytes, response);
        cuts::<1>(bytes, response);
        cuts::<2>(bytes, response);
        cuts::<3>(bytes, response);
        cuts::<4>(bytes, response);
        cuts::<31>(bytes, response);
        cuts::<32>(bytes, response);
        cuts::<64>(bytes, response);
    }
    let mut long = b"GET /long HTTP/1.1\r\nHost: example.com\r\nCookie: ".to_vec();
    long.extend(core::iter::repeat_n(b'x', 3900));
    long.extend_from_slice(b"\r\n\r\n");
    cuts::<4096>(&long, false);
}

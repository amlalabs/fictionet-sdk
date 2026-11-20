//! Reads one message head with the decoder and reports what a parser that
//! only reads heads (httparse) would: the start-line's parts and the field
//! lines, a refusal, or no decision yet. The wire is read whole, cut at
//! every octet and fed an octet at a time, and every reading must agree.

use super::run::{CONFIG, Roomy};
use fictionet_proto_http1::http1::{Asked, Decoder, Event};

pub type Fields = Vec<(Vec<u8>, Vec<u8>)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Head {
    Request {
        method: Vec<u8>,
        target: Vec<u8>,
        version: (u8, u8),
        fields: Fields,
    },
    Response {
        version: (u8, u8),
        status: u16,
        reason: Vec<u8>,
        fields: Fields,
    },
    /// The decoder refused the head, for this reason.
    Refused(String),
    /// The octets end before the decoder decided.
    Waiting,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Request,
    Response,
}

fn fields<const H: usize, const L: usize>(decoder: &Decoder<H, L>, segment: &[u8]) -> Fields {
    let octets = decoder.octets(segment);
    (0..decoder.fields())
        .map(|i| {
            let field = decoder.field(i).expect("a field below the count");
            (
                field.name.of(octets).expect("a name").to_vec(),
                field.value.of(octets).expect("a value").to_vec(),
            )
        })
        .collect()
}

/// The first head in `pieces`, read in order. A response is read as the
/// answer to `asked`.
pub fn first_head(pieces: &[&[u8]], side: Side, asked: Asked) -> Head {
    let mut decoder = Box::new(
        match side {
            Side::Request => Roomy::server(CONFIG),
            Side::Response => Roomy::client(CONFIG),
        }
        .expect("limits that fit"),
    );
    match side {
        Side::Request => decoder.request(),
        Side::Response => decoder.response(asked),
    }
    for piece in pieces {
        let mut rest: &[u8] = piece;
        loop {
            let step = decoder.step(rest);
            match step.event {
                Some(Event::RequestHead) => {
                    let octets = decoder.octets(rest);
                    let head = *decoder.request_head();
                    return Head::Request {
                        method: head.method.of(octets).expect("a method").to_vec(),
                        target: head.target.of(octets).expect("a target").to_vec(),
                        version: (head.version.major, head.version.minor),
                        fields: fields(&decoder, rest),
                    };
                }
                Some(Event::ResponseHead) => {
                    let octets = decoder.octets(rest);
                    let head = *decoder.response_head();
                    return Head::Response {
                        version: (head.version.major, head.version.minor),
                        status: head.status,
                        reason: head.reason.of(octets).expect("a reason").to_vec(),
                        fields: fields(&decoder, rest),
                    };
                }
                Some(Event::RejectedHead(why)) => return Head::Refused(format!("{why:?}")),
                Some(Event::RejectedResponse(why)) => {
                    return Head::Refused(format!("response {why:?}"));
                }
                Some(other) => panic!("an event before the head: {other:?}"),
                None => {}
            }
            rest = &rest[step.consumed..];
            if rest.is_empty() || step.stop.is_some() {
                break;
            }
        }
    }
    Head::Waiting
}

/// The first head of `wire`, the same however the wire is cut.
pub fn head_at_every_cut(wire: &[u8], side: Side, asked: Asked) -> Head {
    let whole = first_head(&[wire], side, asked);
    for cut in 1..wire.len() {
        let (left, right) = wire.split_at(cut);
        assert_eq!(
            first_head(&[left, right], side, asked),
            whole,
            "cut at {cut} of {:?}",
            String::from_utf8_lossy(wire)
        );
    }
    let octets: Vec<&[u8]> = wire.chunks(1).collect();
    assert_eq!(
        first_head(&octets, side, asked),
        whole,
        "octet by octet: {:?}",
        String::from_utf8_lossy(wire)
    );
    whole
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// `wire` with `Host: h` as the last field line of its head, when the head
/// ends (CRLF CRLF) and has no Host line, and whether it was added. A
/// server refuses an HTTP/1.1 request without Host (RFC 9112 3.2), which a
/// parser of heads does not check; with the field added, every other
/// difference shows. No line of the head changes what it is next to.
pub fn with_host(wire: &[u8]) -> (Vec<u8>, bool) {
    let Some(end) = find(wire, b"\r\n\r\n") else {
        return (wire.to_vec(), false);
    };
    let head = &wire[..end + 2];
    let has_host = head
        .split(|b| *b == b'\n')
        .skip(1)
        .any(|line| line.len() >= 5 && line[..5].eq_ignore_ascii_case(b"host:"));
    if has_host {
        return (wire.to_vec(), false);
    }
    let mut out = wire[..end + 2].to_vec();
    out.extend_from_slice(b"Host: h\r\n");
    out.extend_from_slice(&wire[end + 2..]);
    (out, true)
}

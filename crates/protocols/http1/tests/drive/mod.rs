//! Drives a decoder over a wire given in pieces, and records what it
//! reports with adjacent content joined (content cuts carry no meaning:
//! RFC 9112 2.2, 6.3, 7.1).

use fictionet_proto_http1::http1::{
    After, Asked, BodyKind, Config, Decoder, Event, Form, FramingError, Limits, RequestError,
    Version,
};

pub const LIMITS: Limits = Limits {
    max_target: 64,
    max_header: 256,
    max_method: 16,
    max_trailer: 64,
    max_field_line: 128,
    max_status_line: 90,
};

pub const CONFIG: Config = Config {
    limits: LIMITS,
    max_content: 1 << 20,
};

pub type Small = Decoder<512, 128>;

pub type Fields = Vec<(Vec<u8>, Vec<u8>)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seen {
    Request {
        method: Vec<u8>,
        target: Vec<u8>,
        form: Form,
        version: Version,
        host_info: Option<Vec<u8>>,
        kind: BodyKind,
        close: bool,
        expect_continue: bool,
        fields: Fields,
    },
    Rejected(RequestError, Vec<u8>),
    Response {
        version: Version,
        status: u16,
        reason: Vec<u8>,
        kind: BodyKind,
        after: After,
        fields: Fields,
    },
    RejectedResponse(Option<FramingError>),
    Content(Vec<u8>),
    End(Fields),
    Broken(RequestError),
    /// The message stopped after this many octets of the wire. The count
    /// says where the rest of the stream starts, so it is zero when the
    /// connection closes and there is none.
    Stop(After, usize),
}

fn fields<const H: usize, const L: usize>(decoder: &Decoder<H, L>, segment: &[u8]) -> Fields {
    let octets = decoder.octets(segment);
    (0..decoder.fields())
        .map(|i| {
            let field = decoder.field(i).expect("a field below the count");
            (
                field
                    .name
                    .of(octets)
                    .expect("a name in the octets")
                    .to_vec(),
                field
                    .value
                    .of(octets)
                    .expect("a value in the octets")
                    .to_vec(),
            )
        })
        .collect()
}

fn stop(after: After, offset: usize) -> Seen {
    Seen::Stop(after, if after == After::Close { 0 } else { offset })
}

fn push(seen: &mut Vec<Seen>, next: Seen) {
    if let (Some(Seen::Content(have)), Seen::Content(more)) = (seen.last_mut(), &next) {
        have.extend_from_slice(more);
        return;
    }
    seen.push(next);
}

/// What `decoder` reports for the wire `pieces`, one message after another
/// while each is followed by the next (`After::Next`). `responses` gives
/// the methods asked, in order; without it the decoder reads requests.
/// `eof` says the stream ends after the pieces.
pub fn read<const H: usize, const L: usize>(
    decoder: &mut Decoder<H, L>,
    pieces: &[&[u8]],
    responses: Option<&[Asked]>,
    eof: bool,
) -> Vec<Seen> {
    let mut seen = Vec::new();
    let mut message = 0usize;
    let mut offset = 0usize;
    let mut live = true;
    let start = |decoder: &mut Decoder<H, L>, message: usize| match responses {
        Some(asked) => match asked.get(message) {
            Some(asked) => {
                decoder.response(*asked);
                true
            }
            None => false,
        },
        None => {
            decoder.request();
            true
        }
    };
    live = live && start(decoder, message);
    for piece in pieces {
        let mut rest: &[u8] = piece;
        while live {
            let step = decoder.step(rest);
            assert!(step.consumed <= rest.len(), "a step takes a prefix");
            match step.event {
                Some(Event::RequestHead) => {
                    let octets = decoder.octets(rest);
                    let head = *decoder.request_head();
                    push(
                        &mut seen,
                        Seen::Request {
                            method: head.method.of(octets).expect("a method").to_vec(),
                            target: head.target.of(octets).expect("a target").to_vec(),
                            form: head.form,
                            version: head.version,
                            host_info: head
                                .host_info
                                .map(|s| s.of(octets).expect("a host").to_vec()),
                            kind: head.kind,
                            close: head.close,
                            expect_continue: head.expect_continue,
                            fields: fields(decoder, rest),
                        },
                    );
                }
                Some(Event::RejectedHead(error)) => {
                    let octets = decoder.octets(rest);
                    let method = decoder.request_head().method;
                    push(
                        &mut seen,
                        Seen::Rejected(error, method.of(octets).expect("a method").to_vec()),
                    );
                }
                Some(Event::ResponseHead) => {
                    let octets = decoder.octets(rest);
                    let head = *decoder.response_head();
                    push(
                        &mut seen,
                        Seen::Response {
                            version: head.version,
                            status: head.status,
                            reason: head.reason.of(octets).expect("a reason").to_vec(),
                            kind: head.kind,
                            after: head.after,
                            fields: fields(decoder, rest),
                        },
                    );
                }
                Some(Event::RejectedResponse(error)) => {
                    push(&mut seen, Seen::RejectedResponse(error))
                }
                Some(Event::Content(span)) => {
                    assert!(!span.is_empty(), "content is never empty");
                    assert!(
                        span.end <= step.consumed,
                        "content is among the octets taken"
                    );
                    push(
                        &mut seen,
                        Seen::Content(span.of(rest).expect("content").to_vec()),
                    );
                }
                Some(Event::EndBody) => push(&mut seen, Seen::End(fields(decoder, rest))),
                Some(Event::BrokenBody(error)) => push(&mut seen, Seen::Broken(error)),
                None => {}
            }
            offset += step.consumed;
            rest = &rest[step.consumed..];
            if let Some(after) = step.stop {
                push(&mut seen, stop(after, offset));
                message += 1;
                live = after == After::Next && start(decoder, message);
                if live && rest.is_empty() {
                    break;
                }
                continue;
            }
            if step.event.is_none() {
                assert!(
                    rest.is_empty(),
                    "a step with no event takes the whole segment"
                );
                break;
            }
        }
    }
    if live && eof {
        let step = decoder.end();
        match step.event {
            Some(Event::RejectedHead(error)) => {
                let method = decoder.request_head().method;
                let octets = decoder.octets(&[]);
                push(
                    &mut seen,
                    Seen::Rejected(error, method.of(octets).expect("a method").to_vec()),
                );
            }
            Some(Event::EndBody) => push(&mut seen, Seen::End(fields(decoder, &[]))),
            Some(other) => panic!("the end of the stream reported {other:?}"),
            None => {}
        }
        push(&mut seen, stop(step.stop.expect("the end stops"), offset));
    }
    seen
}

pub fn server(pieces: &[&[u8]], eof: bool) -> Vec<Seen> {
    let mut decoder = Small::server(CONFIG).expect("limits that fit");
    read(&mut decoder, pieces, None, eof)
}

pub fn client(pieces: &[&[u8]], asked: &[Asked], eof: bool) -> Vec<Seen> {
    let mut decoder = Small::client(CONFIG).expect("limits that fit");
    read(&mut decoder, pieces, Some(asked), eof)
}

/// Asserts that the wire cut at every position, in single octets and in
/// pieces of several sizes, is reported as the whole wire is. Gives the
/// report.
pub fn same_at_every_cut(wire: &[u8], asked: Option<&[Asked]>, eof: bool) -> Vec<Seen> {
    let run = |pieces: &[&[u8]]| match asked {
        Some(asked) => client(pieces, asked, eof),
        None => server(pieces, eof),
    };
    let whole = run(&[wire]);
    for cut in 0..=wire.len() {
        let (left, right) = wire.split_at(cut);
        assert_eq!(run(&[left, right]), whole, "cut at {cut}");
    }
    for size in [1usize, 2, 3, 7, 31, 64, 65] {
        let pieces: Vec<&[u8]> = wire.chunks(size).collect();
        assert_eq!(run(&pieces), whole, "pieces of {size}");
    }
    whole
}

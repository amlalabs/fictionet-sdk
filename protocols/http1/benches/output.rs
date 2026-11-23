//! HTTP head writing: the encoder against two references that write the
//! same octets. "copy" only copies the pieces into the room, as a writer
//! does with words and fields a type has already checked. "copy+httparse"
//! copies them and has httparse read the head back: the syntax a sender
//! must meet, checked by the fastest reader. The encoder checks that
//! syntax and the sender rules of RFC 9110 and RFC 9112 besides (one Host,
//! framing that matches the body, Connection and Expect lists). One call
//! writes one head into a room that lasts across calls.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_http1::http1::{
    BodyKind, ClientSendCtx, Encoder, Known, Limits, SendContext, ServerSendCtx, Version,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// A head's start-line words and its fields.
struct Head {
    words: [&'static [u8]; 3],
    fields: &'static [(&'static [u8], &'static [u8])],
    request: bool,
}

/// The browser's GET of the input bench, field for field.
const BROWSER: Head = Head {
    words: [
        b"GET",
        b"/api/v1/users/12345/profile?fields=name,email,avatar",
        b"http://www.example.com/api/v1/users/12345/profile?fields=name,email,avatar",
    ],
    fields: &[
        (b"Host", b"www.example.com"),
        (
            b"User-Agent",
            b"Mozilla/5.0 (X11; Linux x86_64; rv:134.0) Gecko/20100101 Firefox/134.0",
        ),
        (
            b"Accept",
            b"text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        ),
        (b"Accept-Language", b"en-US,en;q=0.5"),
        (b"Accept-Encoding", b"gzip, deflate, br"),
        (b"Connection", b"keep-alive"),
        (
            b"Cookie",
            b"session=abcdef0123456789abcdef0123456789; theme=dark; lang=en",
        ),
        (b"Upgrade-Insecure-Requests", b"1"),
        (b"Cache-Control", b"max-age=0"),
    ],
    request: true,
};

/// The engine bench's GET.
const SMALL: Head = Head {
    words: [b"GET", b"/index.html", b"http://example.test/index.html"],
    fields: &[
        (b"Host", b"example.test"),
        (b"User-Agent", b"bench"),
        (b"Accept", b"*/*"),
    ],
    request: true,
};

/// The engine bench's answer, with no content: an encoder that frames
/// content waits for it before it takes the next head.
const ANSWER: Head = Head {
    words: [b"200", b"OK", b""],
    fields: &[(b"Content-Length", b"0"), (b"Content-Type", b"text/plain")],
    request: false,
};

/// The limits this side reads within, which its trailer sections keep to.
const LIMITS: Limits = Limits {
    max_target: 8192,
    max_header: 65536,
    max_method: 32,
    max_trailer: 8192,
    max_field_line: 8192,
    max_status_line: 8234,
};

type Writer = Encoder<Known, 64>;

/// The encoder: the start-line, each field, then the head as a whole.
#[inline(never)]
fn encoder(encoder: &mut Writer, room: &mut [u8], head: &Head) -> usize {
    let started = if head.request {
        encoder.request_line(room, head.words[0], head.words[1], Version::HTTP_11)
    } else {
        encoder.status_line(room, Version::HTTP_11, 200, head.words[1])
    };
    if started.is_err() {
        return 0;
    }
    for (name, value) in head.fields {
        if encoder.field(room, name, value).is_err() {
            return 0;
        }
    }
    let context = if head.request {
        SendContext::Request(ClientSendCtx {
            target_uri: head.words[2],
            peer_is_11: true,
            to_proxy: false,
            server_wide: false,
            persistent: true,
            waits_for_100: false,
            server_rejected_higher_version: false,
        })
    } else {
        SendContext::Response(ServerSendCtx {
            method: b"GET",
            request_version: Version::HTTP_11,
            request_te: None,
            request_upgrade: None,
            get_length: None,
            upgrade_acceptable: b"",
            persistent: true,
            has_clock: false,
            clock_now: None,
            before_content_read: true,
            client_needs_downgrade: false,
            closes: false,
        })
    };
    let kind = if head.request {
        BodyKind::None
    } else {
        BodyKind::Length(0)
    };
    encoder.head(room, context, kind).unwrap_or_default()
}

/// Copies `bytes` into `room` at `at`; gives where they end.
#[inline]
fn put(room: &mut [u8], at: usize, bytes: &[u8]) -> usize {
    let end = at + bytes.len();
    room[at..end].copy_from_slice(bytes);
    end
}

/// The same octets, copied piece by piece.
#[inline(never)]
fn copy(room: &mut [u8], head: &Head) -> usize {
    let mut at = if head.request {
        let at = put(room, 0, head.words[0]);
        let at = put(room, at, b" ");
        let at = put(room, at, head.words[1]);
        put(room, at, b" HTTP/1.1\r\n")
    } else {
        let at = put(room, 0, b"HTTP/1.1 ");
        let at = put(room, at, head.words[0]);
        let at = put(room, at, b" ");
        let at = put(room, at, head.words[1]);
        put(room, at, b"\r\n")
    };
    for (name, value) in head.fields {
        at = put(room, at, name);
        at = put(room, at, b": ");
        at = put(room, at, value);
        at = put(room, at, b"\r\n");
    }
    put(room, at, b"\r\n")
}

/// The same octets, then read back by httparse: the length when they are
/// a complete head.
#[inline(never)]
fn copy_httparse(room: &mut [u8], head: &Head) -> usize {
    let length = copy(room, head);
    let bytes = &room[..length];
    let mut fields = [httparse::EMPTY_HEADER; 16];
    let parsed = if head.request {
        httparse::Request::new(&mut fields).parse(bytes)
    } else {
        httparse::Response::new(&mut fields).parse(bytes)
    };
    match parsed {
        Ok(httparse::Status::Complete(n)) if n == length => length,
        _ => 0,
    }
}

fn head_named(name: &str) -> &'static Head {
    match name {
        "browser GET" => &BROWSER,
        "small GET" => &SMALL,
        "200 answer" => &ANSWER,
        _ => panic!("no head {name}"),
    }
}

const CASES: &[(&str, &str)] = &[
    ("browser GET", "encoder"),
    ("browser GET", "copy"),
    ("browser GET", "copy+httparse"),
    ("small GET", "encoder"),
    ("small GET", "copy"),
    ("small GET", "copy+httparse"),
    ("200 answer", "encoder"),
    ("200 answer", "copy"),
    ("200 answer", "copy+httparse"),
];

struct Case(&'static str, &'static str);

impl std::fmt::Display for Case {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.0, self.1)
    }
}

#[divan::bench(args = CASES.iter().map(|&(head, writer)| Case(head, writer)))]
fn write(bencher: Bencher, case: &Case) {
    let head = head_named(case.0);
    let mut room = vec![0u8; 1024];
    let mut writer = Writer::new(Known, LIMITS);
    let mut reference = vec![0u8; 1024];
    let expected = copy(&mut reference, head);
    let write_one = |room: &mut [u8], writer: &mut Writer| match case.1 {
        "encoder" => encoder(writer, room, head),
        "copy" => copy(room, head),
        "copy+httparse" => copy_httparse(room, head),
        _ => panic!("no writer {}", case.1),
    };
    assert_eq!(write_one(&mut room, &mut writer), expected, "{case}");
    assert_eq!(
        room[..expected],
        reference[..expected],
        "{case}: the same octets"
    );
    let mut wrong = 0u64;
    Bench::new(bencher).case(case).bytes(expected).run(|| {
        if write_one(black_box(&mut room), &mut writer) != expected {
            wrong += 1;
        }
    });
    assert_eq!(wrong, 0, "{case}: every call wrote the head");
}

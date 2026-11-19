//! HTTP/1.1 writing, against a reference writer that does the work hyper's
//! encoder does: each field name checked to be a token and each value to
//! hold no control character but HTAB (what `http`'s `HeaderName` and
//! `HeaderValue` check when a head is built), the start-line and the field
//! lines copied out, and a chunk-size line in hex before each chunk. One
//! call writes one message; the encoder and the buffers last across calls.
//! What each writer wrote is checked outside the timing: httparse reads the
//! same head from both, and the decoder the same body.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_http1::http1::{
    BodyKind, ClientSendCtx, Encoder, Known, SendContext, ServerSendCtx, Version,
};
use std::fmt;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

type Fields = &'static [(&'static [u8], &'static [u8])];

/// A browser's GET, the fields of the input benchmark's head.
const REQUEST_FIELDS: Fields = &[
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
];
const TARGET: &[u8] = b"/api/v1/users/12345/profile?fields=name,email,avatar";
const TARGET_URI: &[u8] =
    b"http://www.example.com/api/v1/users/12345/profile?fields=name,email,avatar";

/// A typical API response head.
const RESPONSE_FIELDS: Fields = &[
    (b"Content-Type", b"application/json; charset=utf-8"),
    (b"Content-Length", b"1234"),
    (b"Cache-Control", b"private, max-age=0, no-cache"),
    (b"Server", b"fictionet"),
    (b"Vary", b"Accept-Encoding"),
    (b"X-Request-Id", b"5f1c2a4e-9d3b-4c8a-b7e6-0123456789ab"),
    (
        b"Strict-Transport-Security",
        b"max-age=63072000; includeSubDomains",
    ),
    (b"X-Content-Type-Options", b"nosniff"),
];
const RESPONSE_LENGTH: usize = 1234;

/// The chunked body: this many chunks of this size.
const CHUNKS: usize = 64;
const CHUNK: usize = 1024;

const fn client() -> SendContext<'static> {
    SendContext::Request(ClientSendCtx {
        target_uri: TARGET_URI,
        peer_is_11: true,
        to_proxy: false,
        server_wide: false,
        persistent: true,
        waits_for_100: false,
        server_rejected_higher_version: true,
    })
}

const fn server() -> SendContext<'static> {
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
        before_content_read: false,
        client_needs_downgrade: false,
        closes: false,
    })
}

type Sender = Encoder<Known, 32>;

/// The octets written for one message: the head's room and the framing
/// octets around the content (the content itself is the caller's).
struct Out {
    room: Vec<u8>,
    framing: Vec<u8>,
}

impl Out {
    fn new() -> Self {
        Self {
            room: vec![0u8; 4096],
            framing: Vec::with_capacity(CHUNKS * 16 + 16),
        }
    }
}

/// The encoder: a GET head with no body. Gives the head's length.
fn encoder_request(encoder: &mut Sender, out: &mut Out) -> usize {
    let room = &mut out.room[..];
    encoder
        .request_line(room, b"GET", TARGET, Version::HTTP_11)
        .expect("a request-line");
    for (name, value) in REQUEST_FIELDS {
        encoder.field(room, name, value).expect("a field");
    }
    encoder
        .head(room, client(), BodyKind::None)
        .expect("a request head")
}

/// The encoder: the response head and its Content-Length body (the content
/// is not copied; the encoder is told its length).
fn encoder_response(encoder: &mut Sender, out: &mut Out) -> usize {
    let room = &mut out.room[..];
    encoder
        .status_line(room, Version::HTTP_11, 200, b"OK")
        .expect("a status-line");
    for (name, value) in RESPONSE_FIELDS {
        encoder.field(room, name, value).expect("a field");
    }
    let head = encoder
        .head(room, server(), BodyKind::Length(RESPONSE_LENGTH as u64))
        .expect("a response head");
    let mut scratch = [0u8; 32];
    let before = encoder
        .content(RESPONSE_LENGTH, &mut scratch)
        .expect("the content");
    let after = encoder.content_end(&mut scratch).expect("its end");
    let end = encoder.finish(&mut scratch).expect("the end");
    head + before + after + end
}

/// The encoder: the chunk-size lines and chunk ends of a chunked body, and
/// its last chunk. The head is written once, outside the timing; the
/// framing octets go to `out.framing`.
fn encoder_chunks(encoder: &mut Sender, out: &mut Out) -> usize {
    let mut scratch = [0u8; 32];
    out.framing.clear();
    for _ in 0..CHUNKS {
        let before = encoder.content(CHUNK, &mut scratch).expect("a chunk");
        out.framing.extend_from_slice(&scratch[..before]);
        let after = encoder.content_end(&mut scratch).expect("its end");
        out.framing.extend_from_slice(&scratch[..after]);
    }
    let end = encoder.finish(&mut scratch).expect("the last chunk");
    out.framing.extend_from_slice(&scratch[..end]);
    out.framing.len()
}

/// tchar (RFC 9110 5.6.2), as `http`'s `HeaderName` table has it.
const fn tchars() -> [bool; 256] {
    let mut table = [false; 256];
    let mut i = 0;
    while i < 256 {
        let b = i as u8;
        table[i] = b.is_ascii_alphanumeric()
            || matches!(
                b,
                b'!' | b'#'
                    | b'$'
                    | b'%'
                    | b'&'
                    | b'\''
                    | b'*'
                    | b'+'
                    | b'-'
                    | b'.'
                    | b'^'
                    | b'_'
                    | b'`'
                    | b'|'
                    | b'~'
            );
        i += 1;
    }
    table
}

static TCHAR: [bool; 256] = tchars();

fn token(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(|b| TCHAR[*b as usize])
}

/// What `http`'s `HeaderValue::from_bytes` takes: no control character
/// but HTAB.
fn value_ok(bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| (b >= 32 && b != 127) || b == b'\t')
}

/// A request-target: visible ASCII, as `http`'s `Uri` parser takes it.
fn target_ok(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(|&b| b > 32 && b < 127)
}

fn field_lines(out: &mut Vec<u8>, fields: Fields) {
    for (name, value) in fields {
        assert!(token(name) && value_ok(value), "a valid field");
        out.extend_from_slice(name);
        out.extend_from_slice(b": ");
        out.extend_from_slice(value);
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"\r\n");
}

/// The reference: the GET head, checked and copied out.
fn reference_request(out: &mut Out) -> usize {
    let head = &mut out.framing;
    head.clear();
    assert!(token(b"GET") && target_ok(TARGET), "a valid request-line");
    head.extend_from_slice(b"GET ");
    head.extend_from_slice(TARGET);
    head.extend_from_slice(b" HTTP/1.1\r\n");
    field_lines(head, REQUEST_FIELDS);
    head.len()
}

/// The reference: the response head; a Content-Length body needs no more.
fn reference_response(out: &mut Out) -> usize {
    let head = &mut out.framing;
    head.clear();
    head.extend_from_slice(b"HTTP/1.1 200 OK\r\n");
    field_lines(head, RESPONSE_FIELDS);
    head.len()
}

/// The reference: a hex chunk-size line before each chunk, CRLF after it,
/// and the last chunk.
fn reference_chunks(out: &mut Out) -> usize {
    let framing = &mut out.framing;
    framing.clear();
    for _ in 0..CHUNKS {
        let mut digits = [0u8; 16];
        let mut at = digits.len();
        let mut left = CHUNK;
        loop {
            at -= 1;
            digits[at] = b"0123456789ABCDEF"[left & 15];
            left >>= 4;
            if left == 0 {
                break;
            }
        }
        framing.extend_from_slice(&digits[at..]);
        framing.extend_from_slice(b"\r\n");
        framing.extend_from_slice(b"\r\n");
    }
    framing.extend_from_slice(b"0\r\n\r\n");
    framing.len()
}

/// The head httparse reads from `octets`: the start-line's parts and the
/// fields.
fn read_back(octets: &[u8]) -> Vec<Vec<u8>> {
    let mut headers = [httparse::EMPTY_HEADER; 32];
    let mut parts = Vec::new();
    if octets.starts_with(b"HTTP/") {
        let mut response = httparse::Response::new(&mut headers);
        let n = response.parse(octets).expect("a response head");
        assert_eq!(n, httparse::Status::Complete(octets.len()));
        parts.push(response.code.expect("a code").to_string().into_bytes());
        parts.extend(
            response
                .headers
                .iter()
                .flat_map(|h| [h.name.as_bytes().to_vec(), h.value.to_vec()]),
        );
    } else {
        let mut request = httparse::Request::new(&mut headers);
        let n = request.parse(octets).expect("a request head");
        assert_eq!(n, httparse::Status::Complete(octets.len()));
        parts.push(request.method.expect("a method").as_bytes().to_vec());
        parts.push(request.path.expect("a path").as_bytes().to_vec());
        parts.extend(
            request
                .headers
                .iter()
                .flat_map(|h| [h.name.as_bytes().to_vec(), h.value.to_vec()]),
        );
    }
    parts
}

/// The content and end a chunked body's framing gives, with `CHUNK`
/// octets of content placed after each chunk-size line.
fn chunked_content(framing: &[u8]) -> usize {
    let mut body = Vec::new();
    let mut rest = framing;
    for _ in 0..CHUNKS {
        let line = rest.windows(2).position(|w| w == b"\r\n").expect("a line") + 2;
        body.extend_from_slice(&rest[..line]);
        body.extend(std::iter::repeat_n(b'x', CHUNK));
        assert_eq!(&rest[line..line + 2], b"\r\n");
        body.extend_from_slice(b"\r\n");
        rest = &rest[line + 2..];
    }
    body.extend_from_slice(rest);
    let mut total = 0usize;
    let mut at = 0usize;
    loop {
        match httparse::parse_chunk_size(&body[at..]).expect("a chunk-size line") {
            httparse::Status::Complete((line, 0)) => {
                assert_eq!(&body[at + line..], b"\r\n", "the end of the body");
                return total;
            }
            httparse::Status::Complete((line, size)) => {
                let size = usize::try_from(size).expect("a small chunk");
                total += size;
                at += line + size + 2;
            }
            httparse::Status::Partial => panic!("a cut chunk-size line"),
        }
    }
}

#[derive(Clone, Copy)]
struct Case {
    workload: &'static str,
    writer: &'static str,
}

impl fmt::Display for Case {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.workload, self.writer)
    }
}

const fn case(workload: &'static str, writer: &'static str) -> Case {
    Case { workload, writer }
}

const CASES: &[Case] = &[
    case("request head", "encoder"),
    case("request head", "reference"),
    case("response head", "encoder"),
    case("response head", "reference"),
    case("chunk framing", "encoder"),
    case("chunk framing", "reference"),
];

#[divan::bench(args = CASES)]
fn write(bencher: Bencher, case: &Case) {
    let mut encoder = Box::new(Sender::new(Known));
    let mut out = Out::new();
    let call: fn(&mut Sender, &mut Out) -> usize = match (case.workload, case.writer) {
        ("request head", "encoder") => encoder_request,
        ("request head", "reference") => |_, out| reference_request(out),
        ("response head", "encoder") => encoder_response,
        ("response head", "reference") => |_, out| reference_response(out),
        ("chunk framing", "encoder") => encoder_chunks,
        ("chunk framing", "reference") => |_, out| reference_chunks(out),
        _ => panic!("no case {case}"),
    };
    if case.workload == "chunk framing" && case.writer == "encoder" {
        encoder
            .request_line(&mut out.room, b"POST", TARGET, Version::HTTP_11)
            .expect("a request-line");
        encoder
            .field(&mut out.room, b"Host", b"www.example.com")
            .expect("a field");
        encoder
            .field(&mut out.room, b"Transfer-Encoding", b"chunked")
            .expect("a field");
        encoder
            .head(&mut out.room, client(), BodyKind::Chunked)
            .expect("a head");
    }
    // The checks, outside the timing: both writers give heads httparse reads
    // as the same, and chunk framing that carries the same content.
    let written = call(&mut encoder, &mut out);
    let expected = match case.workload {
        "chunk framing" => {
            assert_eq!(chunked_content(&out.framing[..written]), CHUNKS * CHUNK);
            written
        }
        _ => {
            // The response encoder's count includes its body's framing,
            // which is empty for a Content-Length body.
            let octets = match case.writer {
                "encoder" => &out.room[..written],
                _ => &out.framing[..written],
            };
            let mut reference = Out::new();
            let theirs = match case.workload {
                "request head" => reference_request(&mut reference),
                _ => reference_response(&mut reference),
            };
            assert_eq!(read_back(octets), read_back(&reference.framing[..theirs]));
            written
        }
    };
    let chunked = case.workload == "chunk framing" && case.writer == "encoder";
    let mut wrong = 0u64;
    let mut bench = Bench::new(bencher).case(case).items(1);
    // Difftest finding 4: the encoder allocates for every head it ends
    // (`Headers::new` copies the head and its rows into new vectors, and
    // the checks build more), so its head rows are not steady state until
    // that is fixed. Its chunk framing and the reference are.
    let allocates = case.writer == "encoder" && case.workload != "chunk framing";
    if !allocates {
        bench = bench.steady_state();
    }
    if chunked {
        // The encoder is between messages after its body; each call takes
        // one whose chunked head is written, outside the timing.
        bench.run_with(
            || {
                let mut fresh = Sender::new(Known);
                let mut room = [0u8; 512];
                fresh
                    .request_line(&mut room, b"POST", TARGET, Version::HTTP_11)
                    .expect("a request-line");
                fresh
                    .field(&mut room, b"Host", b"www.example.com")
                    .expect("a field");
                fresh
                    .field(&mut room, b"Transfer-Encoding", b"chunked")
                    .expect("a field");
                fresh
                    .head(&mut room, client(), BodyKind::Chunked)
                    .expect("a head");
                fresh
            },
            |mut fresh| {
                if call(&mut fresh, black_box(&mut out)) != expected {
                    wrong += 1;
                }
            },
        );
    } else {
        bench.run(|| {
            if call(&mut encoder, black_box(&mut out)) != expected {
                wrong += 1;
            }
        });
    }
    assert_eq!(wrong, 0, "{case}: every call wrote the same message");
}

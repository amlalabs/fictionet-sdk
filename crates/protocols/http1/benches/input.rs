//! HTTP request reading on the workloads used to measure input runs, and on
//! hostile ones, against httparse where it reads the same thing. One call
//! is one reader over one workload's bytes; the server's decoder is made
//! once per case and reads every call's requests, as an engine's does.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::Fed;
use fictionet_codec::parse::Feed;
use fictionet_codec::parse::Parse;
use fictionet_core::Piece;
use fictionet_proto_http1::http1::{self, After, Config, Decoder, Event, Limits};
use std::fmt;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const HEAD: &[u8] = b"GET /api/v1/users/12345/profile?fields=name,email,avatar HTTP/1.1\r\n\
Host: www.example.com\r\n\
User-Agent: Mozilla/5.0 (X11; Linux x86_64; rv:134.0) Gecko/20100101 Firefox/134.0\r\n\
Accept: text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8\r\n\
Accept-Language: en-US,en;q=0.5\r\n\
Accept-Encoding: gzip, deflate, br\r\n\
Connection: keep-alive\r\n\
Cookie: session=abcdef0123456789abcdef0123456789; theme=dark; lang=en\r\n\
Upgrade-Insecure-Requests: 1\r\n\
Cache-Control: max-age=0\r\n\
\r\n";

/// A server's decoder with room for a 64 KiB header section.
type Server = Decoder<81920, 22000>;

const CONFIG: Config = Config {
    limits: Limits {
        max_target: 8000,
        max_header: 65536,
        max_method: 32,
        max_trailer: 8192,
        max_field_line: 16384,
        max_status_line: 8042,
    },
    max_content: u64::MAX,
};

/// Reads requests back to back from `segments`, until one does not end or
/// the segments run out; gives a count of what it saw (fields and content
/// octets) and how many requests ended.
fn requests<'a>(decoder: &mut Server, segments: impl Iterator<Item = &'a [u8]>) -> (usize, usize) {
    let mut seen = 0usize;
    let mut ended = 0usize;
    decoder.request();
    for segment in segments {
        let mut rest = segment;
        loop {
            let step = decoder.step(rest);
            match step.event {
                Some(Event::RequestHead) => seen = seen.wrapping_add(decoder.fields()),
                Some(Event::Content(span)) => seen = seen.wrapping_add(span.len()),
                Some(Event::EndBody) => {}
                Some(_) => return (seen, ended),
                None => {}
            }
            rest = &rest[step.consumed..];
            match step.stop {
                Some(After::Next) => {
                    ended += 1;
                    decoder.request();
                    if rest.is_empty() {
                        break;
                    }
                }
                Some(_) => return (seen, ended),
                None => {
                    if step.event.is_none() {
                        break;
                    }
                }
            }
        }
    }
    (seen, ended)
}

/// Requests from one segment.
#[inline(never)]
fn reader(decoder: &mut Server, bytes: &[u8]) -> usize {
    requests(decoder, std::iter::once(bytes)).0
}

/// The same octets, one to a segment.
#[inline(never)]
fn reader_octets(decoder: &mut Server, bytes: &[u8]) -> usize {
    requests(decoder, bytes.chunks(1)).0
}

/// The same octets in segments of 1460, a TCP payload on Ethernet.
#[inline(never)]
fn reader_packets(decoder: &mut Server, bytes: &[u8]) -> usize {
    requests(decoder, bytes.chunks(1460)).0
}

/// httparse on one head, with room for `N` fields.
fn httparse_fields<const N: usize>(bytes: &[u8]) -> (usize, usize) {
    let mut headers = [httparse::EMPTY_HEADER; N];
    let mut request = httparse::Request::new(&mut headers);
    match request.parse(bytes) {
        Ok(httparse::Status::Complete(n)) => (request.headers.len(), n),
        _ => (0, 0),
    }
}

#[inline(never)]
fn httparse_head(_: &mut Server, bytes: &[u8]) -> usize {
    httparse_fields::<32>(bytes).0
}

/// httparse with room for the many-fields head.
#[inline(never)]
fn httparse_many(_: &mut Server, bytes: &[u8]) -> usize {
    httparse_fields::<1100>(bytes).0
}

/// httparse on heads back to back (they have no bodies).
#[inline(never)]
fn httparse_pipelined(_: &mut Server, bytes: &[u8]) -> usize {
    let mut at = 0usize;
    let mut total = 0usize;
    while at < bytes.len() {
        let (fields, n) = httparse_fields::<32>(&bytes[at..]);
        if n == 0 {
            return total;
        }
        total = total.wrapping_add(fields);
        at += n;
    }
    total
}

/// Reads chunk lines back to back, each given its bytes by `feed`; gives
/// the sum of their sizes.
fn chunk_lines_from(mut feed: impl FnMut(&mut http1::ChunkLine)) -> usize {
    let mut total = 0usize;
    loop {
        let mut line = http1::ChunkLine::new(u64::MAX, false);
        feed(&mut line);
        match line.next() {
            Some(Ok(Fed::Last(http1::ChunkSize::Exact(n)))) => {
                total = total.wrapping_add(n as usize);
            }
            Some(Ok(Fed::Last(http1::ChunkSize::TooLarge))) => total = total.wrapping_add(1),
            _ => return total,
        }
    }
}

/// Chunk lines from an input that shows its runs.
#[inline(never)]
fn chunk_lines(_: &mut Server, bytes: &[u8]) -> usize {
    let mut input = Piece::new(bytes);
    chunk_lines_from(|line| {
        line.feed(&mut input);
    })
}

/// The same chunk lines from an input that shows no run: one byte at a time.
#[inline(never)]
fn chunk_lines_bytewise(_: &mut Server, bytes: &[u8]) -> usize {
    let mut input = bytes.iter().copied();
    chunk_lines_from(|line| {
        while !line.full() {
            let Some(byte) = input.next() else {
                break;
            };
            line.byte(byte);
        }
    })
}

/// A reader under test: it takes the bytes and gives a count that depends on them.
type Reader = fn(&mut Server, &[u8]) -> usize;

fn reader_named(name: &str) -> Reader {
    match name {
        "decoder" => reader,
        "by octet" => reader_octets,
        "by packet" => reader_packets,
        "httparse" => httparse_head,
        "httparse many" => httparse_many,
        "httparse pipelined" => httparse_pipelined,
        "runs" => chunk_lines,
        "bytewise" => chunk_lines_bytewise,
        _ => panic!("no reader {name}"),
    }
}

/// One workload's bytes, and the count every reader of it must give.
fn workload(name: &str) -> (Vec<u8>, usize) {
    match name {
        "browser head" => {
            let bytes = HEAD.to_vec();
            let fields = httparse_fields::<32>(&bytes).0;
            (bytes, fields)
        }
        "long cookie head" => {
            let mut long =
                b"GET /search?q=parsers HTTP/1.1\r\nHost: www.example.com\r\nCookie: ".to_vec();
            long.extend(
                std::iter::repeat_n(b"session=abcdef0123456789; ".iter().copied(), 150).flatten(),
            );
            long.extend_from_slice(b"\r\nAccept: */*\r\n\r\n");
            let fields = httparse_fields::<32>(&long).0;
            (long, fields)
        }
        "head and body" => {
            let head =
                b"POST /upload HTTP/1.1\r\nHost: www.example.com\r\nContent-Length: 65536\r\n\r\n";
            let mut post = head.to_vec();
            post.extend(std::iter::repeat_n(b'x', 65536));
            (post, httparse_fields::<32>(head).0 + 65536)
        }
        "chunk sizes" => {
            let sizes: Vec<u8> = std::iter::repeat_n(b"1a2b\r\n".iter().copied(), 1000)
                .flatten()
                .collect();
            (sizes, 1000 * 0x1a2b)
        }
        "chunk extensions" => {
            let extensions: Vec<u8> = std::iter::repeat_n(
                b"1a;name=\"a quoted value that runs for some sixty-odd bytes, give or take\" ; other = token\r\n"
                    .iter()
                    .copied(),
                200,
            )
            .flatten()
            .collect();
            (extensions, 200 * 0x1a)
        }
        "chunk zeros" => {
            let mut zeros = Vec::new();
            for _ in 0..8 {
                zeros.extend(std::iter::repeat_n(b'0', 4096));
                zeros.extend_from_slice(b"1\r\n");
            }
            (zeros, 8)
        }
        // Hostile inputs: a head of a thousand fields, a body of 4096
        // one-byte chunks, a hundred small requests back to back, a head
        // that fills the header limit with the shortest field lines, and
        // one that passes it.
        "many fields" => {
            let mut many = b"GET /many HTTP/1.1\r\nHost: www.example.com\r\n".to_vec();
            for i in 0..1000 {
                many.extend_from_slice(
                    format!("X-Field-{i:04}: value of a moderate length\r\n").as_bytes(),
                );
            }
            many.extend_from_slice(b"\r\n");
            let fields = httparse_fields::<1100>(&many).0;
            assert_eq!(fields, 1001);
            (many, fields)
        }
        "tiny chunks" => {
            let head =
                b"POST /tiny HTTP/1.1\r\nHost: www.example.com\r\nTransfer-Encoding: chunked\r\n\r\n";
            let mut tiny = head.to_vec();
            for _ in 0..4096 {
                tiny.extend_from_slice(b"1\r\nx\r\n");
            }
            tiny.extend_from_slice(b"0\r\n\r\n");
            (tiny, httparse_fields::<32>(head).0 + 4096)
        }
        "pipelined" => {
            let one = b"GET /item/42 HTTP/1.1\r\nHost: www.example.com\r\nAccept: */*\r\n\r\n";
            let pipelined: Vec<u8> = std::iter::repeat_n(one.iter().copied(), 100)
                .flatten()
                .collect();
            (pipelined, 100 * httparse_fields::<32>(one).0)
        }
        "full head" => {
            let mut full = b"GET /full HTTP/1.1\r\nHost: www.example.com\r\n".to_vec();
            full.extend(std::iter::repeat_n(b"a:\r\n".iter().copied(), 16370).flatten());
            full.extend_from_slice(b"\r\n");
            // Host and every empty field fit under the limit.
            (full, 1 + 16370)
        }
        "head over limit" => {
            let mut over = b"GET /over HTTP/1.1\r\nHost: www.example.com\r\n".to_vec();
            over.extend(std::iter::repeat_n(b"a:\r\n".iter().copied(), 20000).flatten());
            over.extend_from_slice(b"\r\n");
            // The head is refused before any of it is passed up.
            (over, 0)
        }
        _ => panic!("no workload {name}"),
    }
}

/// A workload and one of its readers.
struct Case {
    workload: &'static str,
    reader: &'static str,
}

impl fmt::Display for Case {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.workload, self.reader)
    }
}

const fn case(workload: &'static str, reader: &'static str) -> Case {
    Case { workload, reader }
}

const CASES: &[Case] = &[
    case("browser head", "decoder"),
    case("browser head", "by octet"),
    case("browser head", "httparse"),
    case("long cookie head", "decoder"),
    case("long cookie head", "by octet"),
    case("long cookie head", "httparse"),
    case("head and body", "decoder"),
    case("head and body", "by packet"),
    case("head and body", "by octet"),
    case("chunk sizes", "runs"),
    case("chunk sizes", "bytewise"),
    case("chunk extensions", "runs"),
    case("chunk extensions", "bytewise"),
    case("chunk zeros", "runs"),
    case("chunk zeros", "bytewise"),
    case("many fields", "decoder"),
    case("many fields", "by packet"),
    case("many fields", "by octet"),
    case("many fields", "httparse many"),
    case("tiny chunks", "decoder"),
    case("tiny chunks", "by packet"),
    case("tiny chunks", "by octet"),
    case("pipelined", "decoder"),
    case("pipelined", "by packet"),
    case("pipelined", "httparse pipelined"),
    case("full head", "decoder"),
    case("full head", "by packet"),
    case("head over limit", "decoder"),
    case("head over limit", "by packet"),
];

#[divan::bench(args = CASES)]
fn read(bencher: Bencher, case: &Case) {
    let (bytes, expected) = workload(case.workload);
    let parse = reader_named(case.reader);
    let mut decoder = Box::new(Server::server(CONFIG).expect("limits that fit the decoder"));
    assert_eq!(parse(&mut decoder, &bytes), expected, "{case}");
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if parse(&mut decoder, black_box(&bytes)) != expected {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "{case}: every call saw the same requests");
}

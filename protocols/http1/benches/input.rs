//! HTTP request reading on the workloads used to measure input runs, and on
//! hostile ones.

use fictionet_codec::Fed;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_http1::http1::{self, After, Config, Decoder, Event, Limits};
use std::hint::black_box;
use std::io::{self, Write};
use std::time::Instant;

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

/// A server's decoder with room for a 64 KiB header section. It is made
/// once and reads every request of a run, as an engine's does.
type Server = Decoder<81920, 22000>;

const CONFIG: Config = Config {
    limits: Limits {
        max_target: 8000,
        max_header: 65536,
        max_method: 32,
        max_trailer: 8192,
        max_field_line: 16384,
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

fn measure<W: Write>(
    output: &mut W,
    decoder: &mut Server,
    name: &str,
    bytes: &[u8],
    rounds: u32,
    parse: Reader,
) -> io::Result<()> {
    for _ in 0..rounds / 10 {
        black_box(parse(decoder, black_box(bytes)));
    }
    let mut best = f64::MAX;
    let mut count = 0usize;
    for _ in 0..5 {
        let start = Instant::now();
        for _ in 0..rounds {
            count = black_box(parse(decoder, black_box(bytes)));
        }
        best = best.min(start.elapsed().as_nanos() as f64 / f64::from(rounds));
    }
    writeln!(
        output,
        "{name:12} {best:10.1} ns {:7.2} GB/s  (saw {count})",
        bytes.len() as f64 / best
    )
}

/// Reads the chunk lines in `bytes`, back to back, through the shared driver
/// from `input`; gives the sum of their sizes.
fn chunk_lines_from<I: Source<u8>>(input: &mut I) -> usize {
    let mut total = 0usize;
    loop {
        let mut line = http1::ChunkLine::new(u64::MAX, false);
        line.step(Time(0), input);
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
    chunk_lines_from(&mut Piece::new(bytes))
}

/// The same chunk lines from an input that shows no run: one byte at a time.
#[inline(never)]
fn chunk_lines_bytewise(_: &mut Server, bytes: &[u8]) -> usize {
    chunk_lines_from(&mut fictionet_core::FromIter(bytes.iter().copied()))
}

/// A reader under test: it takes the bytes and gives a count that depends on them.
type Reader = fn(&mut Server, &[u8]) -> usize;

/// One workload: its name, its bytes, how many rounds, and the readers.
struct Workload<'a> {
    name: &'static str,
    bytes: &'a [u8],
    rounds: u32,
    readers: &'a [(&'static str, Reader)],
}

fn main() -> io::Result<()> {
    let mut long = b"GET /search?q=parsers HTTP/1.1\r\nHost: www.example.com\r\nCookie: ".to_vec();
    long.extend(std::iter::repeat_n(b"session=abcdef0123456789; ".iter().copied(), 150).flatten());
    long.extend_from_slice(b"\r\nAccept: */*\r\n\r\n");
    let mut post =
        b"POST /upload HTTP/1.1\r\nHost: www.example.com\r\nContent-Length: 65536\r\n\r\n".to_vec();
    post.extend(std::iter::repeat_n(b'x', 65536));
    let sizes: Vec<u8> = std::iter::repeat_n(b"1a2b\r\n".iter().copied(), 1000)
        .flatten()
        .collect();
    let extensions: Vec<u8> = std::iter::repeat_n(
        b"1a;name=\"a quoted value that runs for some sixty-odd bytes, give or take\" ; other = token\r\n"
            .iter()
            .copied(),
        200,
    )
    .flatten()
    .collect();
    let mut zeros = Vec::new();
    for _ in 0..8 {
        zeros.extend(std::iter::repeat_n(b'0', 4096));
        zeros.extend_from_slice(b"1\r\n");
    }
    // Hostile inputs: a head of a thousand fields, a body of 4096 one-byte
    // chunks, a hundred small requests back to back, a head that fills the
    // header limit with the shortest field lines, and one that passes it.
    let mut many = b"GET /many HTTP/1.1\r\nHost: www.example.com\r\n".to_vec();
    for i in 0..1000 {
        many.extend_from_slice(
            format!("X-Field-{i:04}: value of a moderate length\r\n").as_bytes(),
        );
    }
    many.extend_from_slice(b"\r\n");
    let mut tiny =
        b"POST /tiny HTTP/1.1\r\nHost: www.example.com\r\nTransfer-Encoding: chunked\r\n\r\n"
            .to_vec();
    for _ in 0..4096 {
        tiny.extend_from_slice(b"1\r\nx\r\n");
    }
    tiny.extend_from_slice(b"0\r\n\r\n");
    let pipelined: Vec<u8> = std::iter::repeat_n(
        b"GET /item/42 HTTP/1.1\r\nHost: www.example.com\r\nAccept: */*\r\n\r\n"
            .iter()
            .copied(),
        100,
    )
    .flatten()
    .collect();
    let mut full = b"GET /full HTTP/1.1\r\nHost: www.example.com\r\n".to_vec();
    full.extend(std::iter::repeat_n(b"a:\r\n".iter().copied(), 16370).flatten());
    full.extend_from_slice(b"\r\n");
    let mut over = b"GET /over HTTP/1.1\r\nHost: www.example.com\r\n".to_vec();
    over.extend(std::iter::repeat_n(b"a:\r\n".iter().copied(), 20000).flatten());
    over.extend_from_slice(b"\r\n");
    let message: &[(&str, Reader)] = &[
        ("decoder", reader),
        ("by octet", reader_octets),
        ("httparse", httparse_head),
    ];
    let fields: &[(&str, Reader)] = &[
        ("decoder", reader),
        ("by packet", reader_packets),
        ("by octet", reader_octets),
        ("httparse", httparse_many),
    ];
    let back_to_back: &[(&str, Reader)] = &[
        ("decoder", reader),
        ("by packet", reader_packets),
        ("httparse", httparse_pipelined),
    ];
    let body: &[(&str, Reader)] = &[
        ("decoder", reader),
        ("by packet", reader_packets),
        ("by octet", reader_octets),
    ];
    let hostile: &[(&str, Reader)] = &[("decoder", reader), ("by packet", reader_packets)];
    let chunk: &[(&str, Reader)] = &[("runs", chunk_lines), ("bytewise", chunk_lines_bytewise)];
    let workloads = [
        Workload {
            name: "browser head",
            bytes: HEAD,
            rounds: 1_000_000,
            readers: message,
        },
        Workload {
            name: "long cookie head",
            bytes: &long,
            rounds: 200_000,
            readers: message,
        },
        Workload {
            name: "head and body",
            bytes: &post,
            rounds: 20_000,
            readers: body,
        },
        Workload {
            name: "chunk sizes",
            bytes: &sizes,
            rounds: 2_000,
            readers: chunk,
        },
        Workload {
            name: "chunk extensions",
            bytes: &extensions,
            rounds: 2_000,
            readers: chunk,
        },
        Workload {
            name: "chunk zeros",
            bytes: &zeros,
            rounds: 2_000,
            readers: chunk,
        },
        Workload {
            name: "many fields",
            bytes: &many,
            rounds: 5_000,
            readers: fields,
        },
        Workload {
            name: "tiny chunks",
            bytes: &tiny,
            rounds: 5_000,
            readers: body,
        },
        Workload {
            name: "pipelined",
            bytes: &pipelined,
            rounds: 20_000,
            readers: back_to_back,
        },
        Workload {
            name: "full head",
            bytes: &full,
            rounds: 1_000,
            readers: hostile,
        },
        Workload {
            name: "head over limit",
            bytes: &over,
            rounds: 1_000,
            readers: hostile,
        },
    ];
    // `input <workload> [<reader>]` runs only the named ones, for counting
    // instructions; cargo's own flags start with "--".
    let mut picks = std::env::args().skip(1).filter(|a| !a.starts_with("--"));
    let workload = picks.next();
    let only = picks.next();
    let mut decoder = Box::new(Server::server(CONFIG).expect("limits that fit the decoder"));
    let mut output = io::stdout().lock();
    for w in workloads {
        if workload.as_deref().is_some_and(|p| p != w.name) {
            continue;
        }
        writeln!(output, "{}: {} bytes", w.name, w.bytes.len())?;
        for (name, read) in w.readers {
            if only.as_deref().is_some_and(|p| p != *name) {
                continue;
            }
            measure(&mut output, &mut decoder, name, w.bytes, w.rounds, *read)?;
        }
    }
    Ok(())
}

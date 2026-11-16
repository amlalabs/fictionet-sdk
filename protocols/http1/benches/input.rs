//! HTTP request parsing with the same workloads used to measure input runs.

use fictionet_codec::Fed;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_http1::http1;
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

#[inline(never)]
fn reader(bytes: &[u8]) -> usize {
    let mut parser = http1::Message::<8192>::request();
    let mut input = Piece::new(bytes);
    let mut seen = 0usize;
    loop {
        let progress = parser.step(Time(0), &mut input).is_some();
        let mut output = false;
        while let Some(found) = parser.next() {
            output = true;
            match found {
                Ok(Fed::More(http1::Event::Field { .. })) => seen = seen.wrapping_add(1),
                Ok(Fed::More(http1::Event::Body(span))) => seen = seen.wrapping_add(span.len()),
                Ok(Fed::Last(_)) | Err(_) => return seen,
                Ok(_) => {}
            }
        }
        if !progress && !output {
            return seen;
        }
    }
}

#[inline(never)]
fn httparse_head(bytes: &[u8]) -> usize {
    let mut headers = [httparse::EMPTY_HEADER; 32];
    let mut request = httparse::Request::new(&mut headers);
    match request.parse(bytes) {
        Ok(httparse::Status::Complete(_)) => request.headers.len(),
        _ => 0,
    }
}

fn measure<W: Write>(
    output: &mut W,
    name: &str,
    bytes: &[u8],
    rounds: u32,
    parse: fn(&[u8]) -> usize,
) -> io::Result<()> {
    for _ in 0..rounds / 10 {
        black_box(parse(black_box(bytes)));
    }
    let mut best = f64::MAX;
    for _ in 0..5 {
        let start = Instant::now();
        for _ in 0..rounds {
            black_box(parse(black_box(bytes)));
        }
        best = best.min(start.elapsed().as_nanos() as f64 / f64::from(rounds));
    }
    writeln!(
        output,
        "{name:12} {best:10.1} ns {:7.2} GB/s",
        bytes.len() as f64 / best
    )
}

fn main() -> io::Result<()> {
    let mut long = b"GET /search?q=parsers HTTP/1.1\r\nHost: www.example.com\r\nCookie: ".to_vec();
    long.extend(std::iter::repeat_n(b"session=abcdef0123456789; ".iter().copied(), 150).flatten());
    long.extend_from_slice(b"\r\nAccept: */*\r\n\r\n");
    let mut post =
        b"POST /upload HTTP/1.1\r\nHost: www.example.com\r\nContent-Length: 65536\r\n\r\n".to_vec();
    post.extend(std::iter::repeat_n(b'x', 65536));
    let mut output = io::stdout().lock();
    for (name, bytes, rounds) in [
        ("browser head", HEAD, 1_000_000),
        ("long cookie head", long.as_slice(), 200_000),
        ("head and body", post.as_slice(), 20_000),
    ] {
        writeln!(output, "{name}: {} bytes", bytes.len())?;
        measure(&mut output, "SM reader", bytes, rounds, reader)?;
        if bytes.len() < post.len() {
            measure(&mut output, "httparse", bytes, rounds, httparse_head)?;
        }
    }
    Ok(())
}

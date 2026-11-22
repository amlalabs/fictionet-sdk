//! Paired benchmarks against the h2 crate (0.4.20, its `unstable` codec):
//! the same frames read and decoded by both, on the same bytes.
//!
//! What one call is, on both sides:
//!
//! * `headers_c4`: the three request HEADERS frames of RFC 7541 Appendix
//!   C.4 (Huffman strings, one compression context), read and decoded to
//!   their header lists on a fresh context.
//! * `headers_c6`: the three response HEADERS frames of RFC 7541 Appendix
//!   C.6 (Huffman, a 256-octet table, so entries are evicted). The first
//!   block starts with a dynamic table size update to 256, so both
//!   decoders start at the default 4,096 and reach C.6's table themselves.
//! * `control`: 64 frames as a connection sees them between requests:
//!   SETTINGS with three entries, PING, WINDOW_UPDATE on the connection
//!   and on a stream, RST_STREAM, and DATA of 1,024 octets, read to their
//!   numbers and payload positions.
//! * `data_16k`: four DATA frames of 16,384 octets read.
//!
//! Our side is the frame parser of `fictionet-proto-http2` and the engine's
//! HPACK decoder (`hpack::Table`). h2's side is its `Codec` reading from an
//! in-memory transport: its frame reader and HPACK decoder. The engine has
//! no frame input yet, so the stream-state and flow-control work after
//! the read is on neither side. h2 also builds an `http::HeaderMap` and
//! validates each name and value as it decodes, and copies the transport's
//! bytes into its read buffer; ours decodes into a fixed field buffer and
//! leaves field validation to the engine's receive path, which does not
//! exist yet. Those costs are h2's own read path, and are in its numbers.
//!
//! Each call starts from a fresh context made outside the timing on both
//! sides (`run_with`); the call hands the context back, so divan drops it
//! outside the timing too. Every result is checked once before timing against
//! the lists RFC 7541 gives, on both sides; the timed calls return the
//! field and frame counts, checked after.

use std::io;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::Parse;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_engine_http2::hpack::{Fields, Table};
use fictionet_proto_http2::http2::{Frame, Payload};
use futures_core::Stream;
use h2::Codec;
use h2::frame::Frame as H2Frame;
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

fn main() {
    fictionet_bench_support::main();
}

/// The octets of a hex string, spaces ignored.
fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            _ => panic!("not a hex digit"),
        })
        .collect();
    digits
        .chunks(2)
        .map(|pair| pair[0] << 4 | pair[1])
        .collect()
}

/// A frame header and payload.
fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let length = payload.len() as u32;
    let mut out = vec![
        (length >> 16) as u8,
        (length >> 8) as u8,
        length as u8,
        kind,
        flags,
    ];
    out.extend_from_slice(&stream.to_be_bytes());
    out.extend_from_slice(payload);
    out
}

const END_HEADERS: u8 = 4;
const END_STREAM: u8 = 1;

/// HEADERS frames on streams 1, 3, 5 carrying `blocks`.
fn headers_frames(blocks: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for (i, block) in blocks.iter().enumerate() {
        out.extend(frame(1, END_HEADERS | END_STREAM, 1 + 2 * i as u32, block));
    }
    out
}

type List = Vec<(Vec<u8>, Vec<u8>)>;

fn owned(fields: &[(&str, &str)]) -> List {
    fields
        .iter()
        .map(|(n, v)| (n.as_bytes().to_vec(), v.as_bytes().to_vec()))
        .collect()
}

struct Workload {
    wire: Vec<u8>,
    frames: usize,
    /// For HEADERS workloads, each frame's header list.
    lists: Vec<List>,
    /// DATA octets the frames carry.
    data: usize,
}

fn c4() -> Workload {
    let blocks = [
        "8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff",
        "8286 84be 5886 a8eb 1064 9cbf",
        "8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf",
    ]
    .map(hex);
    let first = [
        (":method", "GET"),
        (":scheme", "http"),
        (":path", "/"),
        (":authority", "www.example.com"),
    ];
    let mut second = first.to_vec();
    second.push(("cache-control", "no-cache"));
    let third = [
        (":method", "GET"),
        (":scheme", "https"),
        (":path", "/index.html"),
        (":authority", "www.example.com"),
        ("custom-key", "custom-value"),
    ];
    Workload {
        wire: headers_frames(&blocks),
        frames: 3,
        lists: vec![owned(&first), owned(&second), owned(&third)],
        data: 0,
    }
}

fn c6() -> Workload {
    let mut first = hex("3fe1 01");
    first.extend(hex(
        "4882 6402 5885 aec3 771a 4b61 96d0 7abe 9410 54d4 44a8 2005 9504 0b81 \
         66e0 82a6 2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 e9ae 82ae 43d3",
    ));
    let blocks = [
        first,
        hex("4883 640e ffc1 c0bf"),
        hex(
            "88c1 6196 d07a be94 1054 d444 a820 0595 040b 8166 e084 a62d 1bff c05a \
             839b d9ab 77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b 3960 d5af 2708 7f36 \
             72c1 ab27 0fb5 291f 9587 3160 65c0 03ed 4ee5 b106 3d50 07",
        ),
    ];
    let private = ("cache-control", "private");
    let date1 = ("date", "Mon, 21 Oct 2013 20:13:21 GMT");
    let location = ("location", "https://www.example.com");
    let lists = vec![
        owned(&[(":status", "302"), private, date1, location]),
        owned(&[(":status", "307"), private, date1, location]),
        owned(&[
            (":status", "200"),
            private,
            ("date", "Mon, 21 Oct 2013 20:13:22 GMT"),
            location,
            ("content-encoding", "gzip"),
            (
                "set-cookie",
                "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1",
            ),
        ]),
    ];
    Workload {
        wire: headers_frames(&blocks),
        frames: 3,
        lists,
        data: 0,
    }
}

fn control() -> Workload {
    let mut wire = Vec::new();
    let mut data = 0;
    let settings = [0, 3, 0, 0, 0, 100, 0, 4, 0, 1, 0, 0, 0, 6, 0, 0, 0x40, 0];
    let content = vec![0x5a; 1024];
    for i in 0..8u32 {
        wire.extend(frame(4, 0, 0, &settings));
        wire.extend(frame(6, 0, 0, &u64::from(i).to_be_bytes()));
        wire.extend(frame(8, 0, 0, &65_535u32.to_be_bytes()));
        wire.extend(frame(8, 0, 2 * i + 1, &1024u32.to_be_bytes()));
        wire.extend(frame(3, 0, 2 * i + 1, &8u32.to_be_bytes()));
        for _ in 0..3 {
            wire.extend(frame(0, 0, 2 * i + 1, &content));
            data += content.len();
        }
    }
    Workload {
        wire,
        frames: 64,
        lists: Vec::new(),
        data,
    }
}

fn data_16k() -> Workload {
    let content = vec![0xa5; 16384];
    let mut wire = Vec::new();
    for _ in 0..4 {
        wire.extend(frame(0, 0, 1, &content));
    }
    Workload {
        wire,
        frames: 4,
        lists: Vec::new(),
        data: 4 * 16384,
    }
}

// ===== Ours =====

/// What our side reads: frames, field counts and DATA octets.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Default)]
struct Read {
    frames: usize,
    fields: usize,
    data: usize,
}

/// Reads every frame of `wire`, decoding HEADERS fragments on `table`;
/// `each` sees each decoded list.
fn ours(
    parser: &mut fictionet_proto_http2::http2::FrameParser,
    table: &mut Table,
    out: &mut Fields,
    wire: &[u8],
    mut each: impl FnMut(&Fields),
) -> Read {
    let mut read = Read::default();
    let mut at = 0;
    while at < wire.len() {
        let mut input = Piece::new(&wire[at..]);
        parser.step(Time(0), &mut input);
        let Some(Ok(fed)) = parser.next() else {
            panic!("a frame the RFC allows was refused")
        };
        let found = fed.found();
        let start = at;
        at += input.start();
        parser.reset();
        read.frames += 1;
        match found.payload {
            Payload::Headers { fragment, .. } => {
                let block = &wire[start + fragment.start..start + fragment.end];
                if table.decode(block, out).is_err() {
                    panic!("a valid block was refused");
                }
                read.fields += out.len();
                each(out);
            }
            Payload::Data { data, .. } => read.data += data.end - data.start,
            _ => {}
        }
    }
    read
}

struct OurContext {
    parser: fictionet_proto_http2::http2::FrameParser,
    table: Table,
    out: Fields,
}

fn our_context() -> OurContext {
    let Some(table) = Table::new(4096, 4096) else {
        panic!("a valid table")
    };
    OurContext {
        parser: Frame::parser(fictionet_proto_http2::http2::DEFAULT_FRAME_SIZE as u32),
        table,
        out: Fields::with_budget(1 << 16),
    }
}

fn our_lists(workload: &Workload) -> (Read, Vec<List>) {
    let mut context = our_context();
    let mut lists = Vec::new();
    let read = ours(
        &mut context.parser,
        &mut context.table,
        &mut context.out,
        &workload.wire,
        |fields| {
            lists.push(
                (0..fields.len())
                    .map(|i| {
                        let (n, v) = fields.field(i);
                        (n.to_vec(), v.to_vec())
                    })
                    .collect(),
            );
        },
    );
    (read, lists)
}

// ===== h2 =====

/// An in-memory transport holding the frames, read from the front.
struct Memory {
    bytes: Vec<u8>,
    at: usize,
}

impl AsyncRead for Memory {
    fn poll_read(
        self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        let n = buf.remaining().min(this.bytes.len() - this.at);
        buf.put_slice(&this.bytes[this.at..this.at + n]);
        this.at += n;
        Poll::Ready(Ok(()))
    }
}

impl AsyncWrite for Memory {
    fn poll_write(
        self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Poll::Ready(Ok(buf.len()))
    }
    fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
    fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

type H2Codec = Codec<Memory, bytes::Bytes>;

fn h2_context(wire: &[u8]) -> H2Codec {
    Codec::new(Memory {
        bytes: wire.to_vec(),
        at: 0,
    })
}

/// A decoded h2 HEADERS frame as one list: pseudo-header fields first, in
/// the order h2 keeps them, then the regular fields.
fn h2_list(pseudo: h2::frame::Pseudo, map: http::HeaderMap) -> List {
    let mut list = Vec::new();
    if let Some(method) = pseudo.method {
        list.push((b":method".to_vec(), method.as_str().as_bytes().to_vec()));
    }
    if let Some(scheme) = pseudo.scheme {
        list.push((b":scheme".to_vec(), scheme.as_bytes().to_vec()));
    }
    if let Some(path) = pseudo.path {
        list.push((b":path".to_vec(), path.as_bytes().to_vec()));
    }
    if let Some(authority) = pseudo.authority {
        list.push((b":authority".to_vec(), authority.as_bytes().to_vec()));
    }
    if let Some(status) = pseudo.status {
        list.push((b":status".to_vec(), status.as_str().as_bytes().to_vec()));
    }
    for (name, value) in &map {
        list.push((name.as_str().as_bytes().to_vec(), value.as_bytes().to_vec()));
    }
    list
}

/// Reads `frames` frames from `codec`; `each` takes each HEADERS frame.
fn theirs(
    codec: &mut H2Codec,
    frames: usize,
    mut each: impl FnMut(h2::frame::Pseudo, http::HeaderMap),
) -> Read {
    let mut cx = Context::from_waker(Waker::noop());
    let mut read = Read::default();
    for _ in 0..frames {
        let Poll::Ready(Some(Ok(found))) = Pin::new(&mut *codec).poll_next(&mut cx) else {
            panic!("h2 did not read a frame")
        };
        read.frames += 1;
        match found {
            H2Frame::Headers(headers) => {
                let (pseudo, map) = headers.into_parts();
                read.fields += map.len()
                    + usize::from(pseudo.method.is_some())
                    + usize::from(pseudo.scheme.is_some())
                    + usize::from(pseudo.path.is_some())
                    + usize::from(pseudo.authority.is_some())
                    + usize::from(pseudo.status.is_some());
                each(pseudo, map);
            }
            H2Frame::Data(data) => read.data += data.payload().len(),
            _ => {}
        }
    }
    read
}

/// RFC 7541's lists, with the pseudo-header fields in the order `h2_list`
/// gives them, for comparing with h2.
fn h2_order(list: &List) -> List {
    let rank = |name: &[u8]| match name {
        b":method" => 0,
        b":scheme" => 1,
        b":path" => 2,
        b":authority" => 3,
        b":status" => 4,
        _ => 5,
    };
    let mut sorted = list.clone();
    sorted.sort_by_key(|(name, _)| rank(name));
    sorted
}

/// Checks both sides against the workload once, before any timing.
fn check(workload: &Workload) {
    let (read, lists) = our_lists(workload);
    assert_eq!(read.frames, workload.frames);
    assert_eq!(read.data, workload.data);
    assert_eq!(lists, workload.lists, "our decoder against RFC 7541");
    let mut codec = h2_context(&workload.wire);
    let mut theirs_lists = Vec::new();
    let read = theirs(&mut codec, workload.frames, |pseudo, map| {
        theirs_lists.push(h2_list(pseudo, map));
    });
    assert_eq!(read.frames, workload.frames);
    assert_eq!(read.data, workload.data);
    let expected: Vec<List> = workload.lists.iter().map(h2_order).collect();
    assert_eq!(theirs_lists, expected, "h2's decoder against RFC 7541");
}

fn workload(name: &str) -> Workload {
    match name {
        "headers_c4" => c4(),
        "headers_c6" => c6(),
        "control" => control(),
        "data_16k" => data_16k(),
        _ => panic!("no such workload"),
    }
}

const WORKLOADS: [&str; 4] = ["headers_c4", "headers_c6", "control", "data_16k"];

#[divan::bench(args = WORKLOADS)]
fn fictionet(bencher: Bencher, name: &str) {
    let work = workload(name);
    check(&work);
    let expected = our_lists(&work).0;
    let mut wrong = 0usize;
    Bench::new(bencher)
        .case(name)
        .bytes(work.wire.len())
        .run_with(our_context, |mut context| {
            let read = ours(
                &mut context.parser,
                &mut context.table,
                &mut context.out,
                &work.wire,
                |_| {},
            );
            wrong += usize::from(read != expected);
            (read, context)
        });
    assert_eq!(wrong, 0, "a timed call read something else");
}

#[divan::bench(args = WORKLOADS)]
fn h2(bencher: Bencher, name: &str) {
    let work = workload(name);
    check(&work);
    let expected = theirs(&mut h2_context(&work.wire), work.frames, |_, _| {});
    let mut wrong = 0usize;
    Bench::new(bencher)
        .case(name)
        .bytes(work.wire.len())
        .run_with(
            || h2_context(&work.wire),
            |mut codec| {
                let read = theirs(&mut codec, work.frames, |_, _| {});
                wrong += usize::from(read != expected);
                (read, codec)
            },
        );
    assert_eq!(wrong, 0, "a timed call read something else");
}

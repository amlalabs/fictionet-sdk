//! Runs drawn from a seed: some plain requests, and in most runs one with
//! something odd or wrong in it ([`super::odd`]).

use super::odd;
use super::reading::trimmed;
use super::reply::{Framing, Reply};
use super::run::{Message, Run};
use crate::dst::plan::Rng;

/// The run of `seed`.
#[must_use]
pub fn draw(seed: u64) -> Run {
    let mut rng = Rng::new(seed);
    let rng = &mut rng;
    let mut run = Run {
        late: rng.chance(30),
        ..Run::default()
    };
    for _ in 0..rng.range(1, 4) {
        run.messages.push(request(rng));
    }
    if rng.chance(70) {
        let (name, change) = rng.pick(&odd::CHANGES);
        let index = rng.range(0, run.messages.len() as u64 - 1) as usize;
        change(rng, &mut run.messages[index]);
        run.odd = Some((index, name));
    }
    if rng.chance(80) {
        run.messages.push(last());
        run.stays = true;
    } else if rng.chance(70) {
        run.missing = rng.range(1, run.octets().len() as u64 - 1) as usize;
    }
    let length = run.octets().len() as u64;
    for _ in 0..rng.pick(&[0, 1, 2, 5, 20]) {
        run.cuts.push(rng.range(1, length) as usize);
    }
    run
}

/// A request that a server answers and closes after, so that an answer to it
/// shows that the connection was open and in step.
fn last() -> Message {
    let mut message = Message::new("GET", b"/last", "1.1");
    message.field(b"Host: example.test");
    message.field(b"Connection: close");
    message
}

/// Octets of `set`.
fn some(rng: &mut Rng, set: &[u8], least: u64, most: u64) -> Vec<u8> {
    let length = rng.range(least, most);
    (0..length).map(|_| rng.pick(set)).collect()
}

/// A plain request.
fn request(rng: &mut Rng) -> Message {
    let methods = [
        "GET", "HEAD", "POST", "PUT", "DELETE", "OPTIONS", "PATCH", "REPORT",
    ];
    let method = methods[rng.weighted(&[30, 12, 25, 12, 6, 6, 6, 3])];
    let version = if rng.chance(85) { "1.1" } else { "1.0" };
    let mut message = Message::new(method, &target(rng), version);
    let host = rng.pick(&["example.test", "example.test:8080", "127.0.0.1", "[::1]:80"]);
    let mut fields = vec![format!("{}: {host}", rng.pick(&["Host", "host", "HOST"])).into_bytes()];
    for _ in 0..rng.pick(&[0, 1, 2, 5]) {
        fields.push(field(rng));
    }
    if version == "1.0" || rng.chance(20) {
        let options = rng.pick(&["keep-alive", "Keep-Alive", "x-a, keep-alive"]);
        fields.push(format!("Connection: {options}").into_bytes());
    }
    for _ in 0..fields.len() {
        let next = rng.range(0, fields.len() as u64 - 1) as usize;
        message.field(&fields.remove(next));
    }
    let has_body = match method {
        "POST" | "PUT" | "PATCH" => rng.chance(90),
        _ => rng.chance(5),
    };
    if has_body {
        body(rng, &mut message, version);
    }
    message
}

/// The octets of paths and queries.
const PATH: &[u8] = b"abcXYZ019-_~!$&'()*+,;=:@/";

/// The target that asks for some answer.
pub fn reply(rng: &mut Rng) -> Vec<u8> {
    let reply = Reply {
        status: rng.pick(&[200, 200, 201, 204, 304, 404, 500]),
        framing: rng.pick(&[
            Framing::Length,
            Framing::Length,
            Framing::Chunked,
            Framing::Close,
        ]),
        length: rng.pick(&[0, 1, 10, 255, 256, 257, 700]),
    };
    reply.target()
}

/// A path, and maybe a query.
pub fn path(rng: &mut Rng) -> Vec<u8> {
    let mut path = b"/p".to_vec();
    path.extend(some(rng, PATH, 0, 12));
    if rng.chance(20) {
        path.extend_from_slice(b"%2Fq");
    }
    if rng.chance(30) {
        path.push(b'?');
        path.extend(some(rng, PATH, 0, 12));
    }
    path
}

fn target(rng: &mut Rng) -> Vec<u8> {
    if rng.chance(50) {
        return reply(rng);
    }
    let mut target = Vec::new();
    if rng.chance(20) {
        target.extend_from_slice(rng.pick(&[&b"http://other.test"[..], b"http://other.test:81"]));
    }
    target.extend(path(rng));
    target
}

/// The octets of field values, some of them outside of ASCII.
const VALUE: &[u8] = b"abcXYZ019 \t,;=\"()<>@:/?{}[]\\%\x80\xff\xc3\xa9";

/// A field value.
pub fn value(rng: &mut Rng) -> Vec<u8> {
    trimmed(&some(rng, VALUE, 0, 20)).to_vec()
}

fn field(rng: &mut Rng) -> Vec<u8> {
    let name = rng.pick(&[
        "X-A",
        "x-a",
        "X-B",
        "Accept",
        "Content-Type",
        "TE",
        "x!#$%&'*+.^`|~",
        "Q",
    ]);
    let space = [&b""[..], b" ", b" ", b"   "];
    let mut line = format!("{name}:").into_bytes();
    line.extend_from_slice(rng.pick(&space));
    line.extend(value(rng));
    line.extend_from_slice(rng.pick(&space));
    line
}

/// Adds content, delimited in one of the two ways.
fn body(rng: &mut Rng, message: &mut Message, version: &str) {
    if version == "1.1" && rng.chance(20) {
        message.field(rng.pick(&[&b"Expect: 100-continue"[..], b"expect: 100-Continue"]));
        message.waits = rng.chance(70);
    }
    if version == "1.0" || rng.chance(50) {
        sized(rng, message);
    } else {
        chunked(rng, message);
    }
}

/// Content of a request.
pub fn content(rng: &mut Rng, least: u64, most: u64) -> Vec<u8> {
    // Content that looks like the protocol shows a reader out of step.
    some(rng, b"\r\n0a5 GET/:", least, most)
}

/// Adds content with its length.
fn sized(rng: &mut Rng, message: &mut Message) {
    let most = rng.pick(&[0, 1, 30, 600]);
    let content = content(rng, 0, most);
    message.field(format!("Content-Length: {}", content.len()).as_bytes());
    message.body.push(content);
}

/// Adds content in chunks: for each its line, its data and the end of that,
/// and then the last chunk, the trailer fields and the empty line.
pub fn chunked(rng: &mut Rng, message: &mut Message) {
    message.field(rng.pick(&[
        &b"Transfer-Encoding: chunked"[..],
        b"Transfer-Encoding: chunked",
        b"transfer-encoding: Chunked",
    ]));
    for _ in 0..rng.range(0, 3) {
        let most = rng.pick(&[1, 20, 200]);
        let data = content(rng, 1, most);
        let mut line = match rng.range(0, 3) {
            0 => format!("{:X}", data.len()),
            1 => format!("000{:x}", data.len()),
            _ => format!("{:x}", data.len()),
        };
        line.push_str(extension(rng));
        message.body.push(format!("{line}\r\n").into_bytes());
        message.body.push(data);
        message.body.push(b"\r\n".to_vec());
    }
    let zeros = rng.pick(&["0", "0", "000"]);
    let line = format!("{zeros}{}\r\n", extension(rng));
    message.body.push(line.into_bytes());
    for _ in 0..rng.pick(&[0, 0, 1, 2]) {
        let mut line = b"T-".to_vec();
        line.extend(field(rng));
        line.extend_from_slice(b"\r\n");
        message.body.push(line);
    }
    message.body.push(b"\r\n".to_vec());
}

const fn extension(rng: &mut Rng) -> &'static str {
    rng.pick(&["", "", "", "", ";a", ";a=b", ";a=\"b;\\\"c\"", ";a;b=1"])
}

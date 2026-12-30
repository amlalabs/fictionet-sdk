//! What can be odd about a request: something wrong, or right but seldom seen.
//! Each is on its own, so that a fault of a server shows under one name.

use super::draw::chunked;
use super::run::Message;
use crate::dst::plan::Rng;

type Change = fn(&mut Rng, &mut Message);

/// Every change that makes a plain request odd.
pub const CHANGES: [(&str, Change); 55] = [
    ("an empty line before the request", |rng, m| {
        let lines = rng.pick(&[1, 1, 2]);
        m.head.insert(0, b"\r\n".repeat(lines));
    }),
    ("a tab around a value", |rng, m| {
        m.field(rng.pick(&[&b"X-A:\tb"[..], b"X-A: b\t", b"X-A: \tb \t", b"X-A:\t"]));
    }),
    ("a request after a close", |rng, m| {
        m.remove("connection");
        m.field(rng.pick(&[&b"Connection: close"[..], b"connection: Close"]));
    }),
    ("close among other options", |rng, m| {
        m.remove("connection");
        m.field(rng.pick(&[
            &b"Connection: x-a, close"[..],
            b"Connection: keep-alive, close",
            b"Connection: close, keep-alive",
            b"Connection: keep-alive\r\nConnection: close",
        ]));
    }),
    ("HTTP/1.0 without keep-alive", |_, m| {
        m.request_line(b"GET /old HTTP/1.0");
        m.remove("connection");
        m.unframe();
    }),
    ("LF alone ends a line", |rng, m| {
        let line = any_line(rng, m);
        let end = line.len() - 2;
        line.remove(end);
    }),
    ("CR in a field value", |_, m| m.field(b"X-A: a\rb")),
    ("CR before the end of a line", |_, m| m.field(b"X-A: a\r")),
    ("NUL in a field value", |_, m| m.field(b"X-A: a\0b")),
    ("a control character in a field value", |rng, m| {
        m.field(rng.pick(&[&b"X-A: a\x01b"[..], b"X-A: \x0bb", b"X-A: a\x7f"]));
    }),
    ("whitespace before the first field", |rng, m| {
        let line = rng.pick(&[&b" X-A: b\r\n"[..], b"\tb\r\n", b" \r\n"]);
        let at = m.head.iter().position(|line| line != b"\r\n").unwrap_or(0);
        m.head.insert(at + 1, line.to_vec());
    }),
    ("whitespace before a colon", |rng, m| {
        m.field(rng.pick(&[&b"X-A : b"[..], b"X-A\t: b", b"Content-Length : 5"]));
    }),
    ("a folded value", |rng, m| {
        m.field(rng.pick(&[
            &b"X-A: a\r\n b"[..],
            b"X-A:\r\n\tb",
            b"X-A: a  \r\n  b\r\n c",
        ]));
    }),
    ("a field line without a colon", |_, m| m.field(b"X-A")),
    ("no field name", |_, m| m.field(b": a")),
    ("a field name that is no token", |rng, m| {
        m.field(rng.pick(&[&b"X(A): b"[..], b"X A: b", b"X\x80: b", b"X/A: b"]));
    }),
    ("no Host", |_, m| m.remove("host")),
    ("two Hosts", |rng, m| {
        m.field(rng.pick(&[&b"Host: example.test"[..], b"Host: other.test"]));
    }),
    ("a Host that is no host", |rng, m| {
        m.remove("host");
        m.field(rng.pick(&[
            &b"Host: a b"[..],
            b"Host: a/b",
            b"Host: a@b",
            b"Host: a, b/",
            b"Host: [::1",
            b"Host: a:8x",
            b"Host: a:1:2",
            b"Host: a%zz",
            b"Host: a?b",
        ]));
    }),
    ("an empty Host", |_, m| {
        m.remove("host");
        m.field(b"Host:");
    }),
    ("more space in the request line", |rng, m| {
        m.request_line(rng.pick(&[
            &b"GET  / HTTP/1.1"[..],
            b"GET /  HTTP/1.1",
            b"GET\t/ HTTP/1.1",
            b" GET / HTTP/1.1",
            b"GET / HTTP/1.1 ",
            b"GET / \rHTTP/1.1",
        ]));
    }),
    ("a space in the target", |_, m| {
        m.request_line(b"GET /a b HTTP/1.1");
    }),
    ("a target that is no URI", |rng, m| {
        m.request_line(rng.pick(&[
            &b"GET /a\"b HTTP/1.1"[..],
            b"GET /<a> HTTP/1.1",
            b"GET /a\\b HTTP/1.1",
            b"GET /\xc3\xa9 HTTP/1.1",
            b"GET /a^b HTTP/1.1",
            b"GET /a{b} HTTP/1.1",
            b"GET /a?b|c HTTP/1.1",
            b"GET a HTTP/1.1",
            b"GET ?a HTTP/1.1",
        ]));
    }),
    ("a control character in the target", |rng, m| {
        m.request_line(rng.pick(&[
            &b"GET /a\0b HTTP/1.1"[..],
            b"GET /a\x01 HTTP/1.1",
            b"GET /\x7f HTTP/1.1",
        ]));
    }),
    ("a wrong percent escape", |rng, m| {
        m.request_line(rng.pick(&[
            &b"GET /%zz HTTP/1.1"[..],
            b"GET /% HTTP/1.1",
            b"GET /?a%2 HTTP/1.1",
        ]));
    }),
    ("a fragment in the target", |_, m| {
        m.request_line(b"GET /a#b HTTP/1.1");
    }),
    ("*", |_, m| m.request_line(b"OPTIONS * HTTP/1.1")),
    ("* without OPTIONS", |_, m| {
        m.request_line(b"GET * HTTP/1.1");
    }),
    ("no version", |_, m| m.request_line(b"GET /")),
    ("a version that is none", |rng, m| {
        m.request_line(rng.pick(&[
            &b"GET / http/1.1"[..],
            b"GET / HTTP/1",
            b"GET / HTTP/1.1x",
            b"GET / HTTP/1.10",
            b"GET / HTTP/11.1",
            b"GET / HTTP/1,1",
            b"GET / HTTPS/1.1",
        ]));
    }),
    ("another major version", |rng, m| {
        m.request_line(rng.pick(&[&b"GET / HTTP/2.0"[..], b"GET / HTTP/3.1", b"GET / HTTP/0.9"]));
    }),
    ("a later minor version", |rng, m| {
        m.request_line(rng.pick(&[&b"GET / HTTP/1.2"[..], b"GET / HTTP/1.9"]));
    }),
    ("a method that is no token", |rng, m| {
        m.request_line(rng.pick(&[
            &b"G(T / HTTP/1.1"[..],
            b"G\x80T / HTTP/1.1",
            b"G/T / HTTP/1.1",
        ]));
    }),
    ("an unknown method", |rng, m| {
        m.request_line(rng.pick(&[
            &b"FROB / HTTP/1.1"[..],
            b"get / HTTP/1.1",
            b"M-X!1 / HTTP/1.1",
        ]));
    }),
    ("a target without a host", |rng, m| {
        m.request_line(rng.pick(&[&b"GET http:///a HTTP/1.1"[..], b"GET http://:80/a HTTP/1.1"]));
    }),
    ("a user in the target", |_, m| {
        m.request_line(b"GET http://user@example.test/a HTTP/1.1");
    }),
    ("a wrong Host beside an absolute target", |rng, m| {
        m.request_line(b"GET http://other.test/a HTTP/1.1");
        m.remove("host");
        m.field(rng.pick(&[&b"Host: a b"[..], b"Host:", b"Host: a/b"]));
    }),
    ("a length that is no number", |rng, m| {
        m.unframe();
        let value = rng.pick(&["+5", "-1", "0x5", "5x", "5 5", "", "5;5", "5.0"]);
        m.field(format!("Content-Length: {value}").as_bytes());
        m.body.push(b"hello".to_vec());
    }),
    ("two lengths", |rng, m| {
        lengths(
            rng,
            m,
            &["5\r\nContent-Length: 6", "5, 6", "5\r\nContent-Length: x"],
        );
    }),
    ("the same length twice", |rng, m| {
        lengths(rng, m, &["5\r\nContent-Length: 5", "5, 5", "5,", "5,5,5"]);
    }),
    ("a length past every integer", |rng, m| {
        lengths(
            rng,
            m,
            &["18446744073709551621", "99999999999999999999999999999"],
        );
    }),
    ("length and coding", |rng, m| {
        m.request_line(b"POST /chunks HTTP/1.1");
        m.unframe();
        chunked(rng, m);
        m.field(rng.pick(&[
            &b"Content-Length: 5"[..],
            b"Content-Length: 0",
            b"Content-Length: x",
        ]));
    }),
    ("a coding in HTTP/1.0", |rng, m| {
        m.request_line(b"POST / HTTP/1.0");
        m.unframe();
        chunked(rng, m);
    }),
    ("chunked is not the last coding", |rng, m| {
        coded(
            rng,
            m,
            &[
                "gzip",
                "chunked, gzip",
                "identity",
                "xchunked",
                "\x0bchunked",
                "chunked x",
                "",
            ],
        );
    }),
    ("empty members in a list", |rng, m| {
        if rng.chance(50) {
            m.field(rng.pick(&[&b"Connection: ,close"[..], b"Connection: , keep-alive ,"]));
        } else {
            coded(rng, m, &[", chunked,", "chunked,", ",,chunked"]);
        }
    }),
    ("an unknown coding", |rng, m| {
        coded(
            rng,
            m,
            &[
                "gzip, chunked",
                "gzip\r\nTransfer-Encoding: chunked",
                "identity, chunked",
            ],
        );
    }),
    ("chunked twice", |rng, m| {
        coded(rng, m, &["chunked, chunked"]);
    }),
    ("a parameter of chunked", |rng, m| {
        coded(rng, m, &["chunked;q=1", "chunked;a=b"]);
    }),
    ("a chunk size that is no number", |rng, m| {
        let line = rng.pick(&["", "g", "0x5", "+5", "-5", "5 ", " 5", "5\t", "5,", "5\r"]);
        chunk(rng, m, format!("{line}\r\n").as_bytes(), b"hello", b"\r\n");
    }),
    ("a chunk size past every integer", |rng, m| {
        let line = rng.pick(&["10000000000000005", "fffffffffffffffff", "100000005"]);
        chunk(rng, m, format!("{line}\r\n").as_bytes(), b"hello", b"\r\n");
    }),
    ("LF alone ends a chunk line", |rng, m| {
        let end = rng.pick(&[&b"\r\n"[..], b"\n"]);
        chunk(rng, m, b"5\n", b"hello", end);
    }),
    ("a chunk of another size", |rng, m| {
        let end = rng.pick(&[&b""[..], b"\n", b"x\r\n", b"\r", b"xx"]);
        chunk(rng, m, b"5\r\n", b"hello", end);
    }),
    ("space around a chunk extension", |rng, m| {
        let line = rng.pick(&[" ;a", "; a", ";a =b", ";a= b", "\t;\ta"]);
        chunk(rng, m, format!("5{line}\r\n").as_bytes(), b"hello", b"\r\n");
    }),
    ("a wrong chunk extension", |rng, m| {
        let line = rng.pick(&[
            ";", ";=a", ";a=", ";a=\"b", " a", ";a b", ";a\r;b", ";a=\x01",
        ]);
        chunk(rng, m, format!("5{line}\r\n").as_bytes(), b"hello", b"\r\n");
    }),
    ("a wrong trailer line", |rng, m| {
        m.request_line(b"POST /chunks HTTP/1.1");
        m.unframe();
        chunked(rng, m);
        let line = rng.pick(&[
            &b"T-A : b\r\n"[..],
            b"T-A\r\n",
            b" T-A: b\r\n",
            b"T-A: b\n",
            b"T-A: a\r\n b\r\n",
            b": b\r\n",
            b"T-A: \0\r\n",
        ]);
        let end = m.body.len() - 1;
        m.body.insert(end, line.to_vec());
    }),
];

/// One of the lines of the head that ends as it should.
fn any_line<'m>(rng: &mut Rng, message: &'m mut Message) -> &'m mut Vec<u8> {
    let index = rng.range(0, message.head.len() as u64 - 1) as usize;
    &mut message.head[index]
}

/// Five octets of content after one of `values` as the length.
fn lengths(rng: &mut Rng, message: &mut Message, values: &[&str]) {
    message.unframe();
    message.field(format!("Content-Length: {}", rng.pick(values)).as_bytes());
    message.body.push(b"hello".to_vec());
}

/// Content in chunks under one of `codings`.
fn coded(rng: &mut Rng, message: &mut Message, codings: &[&str]) {
    message.request_line(b"POST /coded HTTP/1.1");
    message.unframe();
    chunked(rng, message);
    message.remove("transfer-encoding");
    message.field(format!("Transfer-Encoding: {}", rng.pick(codings)).as_bytes());
}

/// Puts a chunk before the others.
fn chunk(rng: &mut Rng, message: &mut Message, line: &[u8], data: &[u8], end: &[u8]) {
    message.request_line(b"POST /chunks HTTP/1.1");
    message.unframe();
    chunked(rng, message);
    let parts = [line, data, end].map(<[u8]>::to_vec);
    message.body.splice(0..0, parts);
}

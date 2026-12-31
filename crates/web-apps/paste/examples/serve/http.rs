//! A local HTTP connection for browsers and curl.

use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};

use fictionet_web_app_common::{Reply, Request};
use fictionet_web_app_paste::{HOST, Pastes};

/// Answer a single HTTP request and close the connection.
pub fn serve(site: &Mutex<Pastes>, mut stream: TcpStream) -> io::Result<()> {
    let mut reader = BufReader::new(&stream);
    let mut first = String::new();
    reader.read_line(&mut first)?;
    let mut words = first.split_whitespace();
    let Some((method, path)) = words.next().zip(words.next()) else {
        return Ok(());
    };
    let mut fields = String::new();
    loop {
        let begin = fields.len();
        if reader.read_line(&mut fields)? == 0 || fields[begin..].trim().is_empty() {
            break;
        }
    }
    let header = |name: &str| {
        fields
            .lines()
            .filter_map(|s| s.split_once(':'))
            .find(|(key, _)| key.eq_ignore_ascii_case(name))
            .map_or("", |(_, value)| value.trim())
    };
    if header("Expect").eq_ignore_ascii_case("100-continue") {
        (&stream).write_all(b"HTTP/1.1 100 Continue\r\n\r\n")?;
    }
    let mut body = Vec::new();
    if header("Transfer-Encoding").eq_ignore_ascii_case("chunked") {
        chunks(&mut reader, &mut body)?;
    } else {
        let length = header("Content-Length").parse().unwrap_or(0);
        reader.take(length).read_to_end(&mut body)?;
        if body.len() as u64 != length {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
    }
    let host = match header("Host").split(':').next() {
        Some("127.0.0.1" | "localhost") => HOST,
        _ => header("Host"),
    };
    let mut random = [0; 32];
    File::open("/dev/urandom")?.read_exact(&mut random)?;
    let time = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(io::Error::other)?;
    let request = Request {
        time: time.as_secs().cast_signed(),
        method,
        path,
        host,
        random,
        body: &body,
        cookie: header("Cookie"),
        authorization: header("Authorization"),
        user: None,
    };
    let reply = site
        .lock()
        .map_err(|_| io::Error::other("site unavailable"))?
        .answer(&request);
    respond(&mut stream, reply)
}

fn respond(stream: &mut TcpStream, reply: Reply) -> io::Result<()> {
    write!(stream, "HTTP/1.1 {} {}\r\n", reply.status, reply.reason)?;
    for (name, mut value) in reply.headers {
        if name == "Set-Cookie" {
            value = value.replace("; Secure", "");
        }
        write!(stream, "{name}: {value}\r\n")?;
    }
    write!(
        stream,
        "Connection: close\r\nContent-Length: {}\r\n\r\n",
        reply.body.len()
    )?;
    stream.write_all(&reply.body)
}

fn chunks(reader: &mut impl BufRead, body: &mut Vec<u8>) -> io::Result<()> {
    let mut line = String::new();
    loop {
        line.clear();
        reader.read_line(&mut line)?;
        let size = u64::from_str_radix(line.trim(), 16)
            .map_err(|_| io::Error::from(io::ErrorKind::InvalidData))?;
        if size == 0 {
            return Ok(());
        }
        reader.take(size).read_to_end(body)?;
        let mut end = [0; 2];
        reader.read_exact(&mut end)?;
        if end != *b"\r\n" {
            return Err(io::ErrorKind::InvalidData.into());
        }
    }
}

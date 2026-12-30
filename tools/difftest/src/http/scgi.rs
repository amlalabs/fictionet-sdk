//! The common application behind nginx, which hands requests to it over SCGI:
//! a netstring of names and values, and then the content.

use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;

use super::reply::{Framing, Reply};
use super::seen::{FIELD, Seen, add};

/// Answers on the socket `path` for as long as the process lives.
///
/// # Panics
///
/// When there can be no such socket.
pub fn serve(path: &Path) {
    let listener = UnixListener::bind(path).expect("a socket for the application");
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            // The server answers a request that fails here with an error.
            std::thread::spawn(move || answer(&stream));
        }
    });
}

/// Reads a request. nginx has put the names of the fields in upper case, with
/// `_` for `-`.
fn read(stream: &UnixStream) -> Option<Seen> {
    let mut input = BufReader::new(stream);
    let mut length = Vec::new();
    input.read_until(b':', &mut length).ok()?;
    length.pop();
    let length: usize = std::str::from_utf8(&length).ok()?.parse().ok()?;
    let mut parameters = vec![0; length + 1];
    input.read_exact(&mut parameters).ok()?;
    let words: Vec<&[u8]> = parameters.split(|b| *b == 0).collect();
    let mut seen = Seen::default();
    let mut content = 0;
    for [name, value] in words.as_chunks().0 {
        match *name {
            b"REQUEST" => {
                let words = value.split(|b| *b == b' ').filter(|word| !word.is_empty());
                let [method, target, version] = words.collect::<Vec<_>>()[..] else {
                    return None;
                };
                seen.method = method.to_vec();
                seen.target = target.to_vec();
                seen.version = version.strip_prefix(b"HTTP/")?.to_vec();
            }
            b"AUTHORITY" => seen.authority = value.to_vec(),
            b"CONTENT_LENGTH" => content = std::str::from_utf8(value).ok()?.parse().ok()?,
            b"HTTP_HOST" => {}
            name => {
                if let Some(name) = name.strip_prefix(b"HTTP_") {
                    let dash = |b: &u8| if *b == b'_' { b'-' } else { *b };
                    let name: Vec<u8> = name.iter().map(dash).collect();
                    add(&mut seen.fields, &name, value);
                }
            }
        }
    }
    seen.content.resize(content, 0);
    input.read_exact(&mut seen.content).ok()?;
    Some(seen)
}

fn answer(mut stream: &UnixStream) {
    let Some(seen) = read(stream) else {
        return;
    };
    let reply = Reply::to(&seen.target);
    let mut head = format!("Status: {}\r\n{FIELD}: {}\r\n", reply.status, seen.write());
    if reply.framing == Framing::Length && !reply.empty() {
        let _ = write!(head, "Content-Length: {}\r\n", reply.length);
    }
    head.push_str("\r\n");
    let content = reply.content(seen.method == b"HEAD");
    let _ = stream.write_all(&[head.into_bytes(), content].concat());
}

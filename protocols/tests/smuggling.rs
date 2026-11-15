//! Request smuggling: two HTTP/1 readers fed the same bytes always agree
//! on where each message ends.
//!
//! A smuggled request is one that two readers of the same connection frame
//! differently, so the second reads as a request what the first read as a
//! body. The reader in `http1` must leave no room for that. Three things
//! are checked here:
//!
//! - Streams of requests built from the grammar of RFC 9112 end where
//!   they were built to end, whether the reader is fed them whole or cut
//!   at every position.
//! - Two readers of this crate, one fed whole and one fed in two pieces,
//!   agree on every stream, bent ones included: the same ends and the same
//!   refusal.
//! - Bent streams, each with one ambiguity of the kind smuggling uses, are
//!   read by four other readers, each as lenient as some real server in a
//!   different way. Wherever this crate's reader and another reader both
//!   find the end of a message, they find it at the same byte.

#[path = "../../codec/tests/drive/mod.rs"]
mod drive;

use drive::Varied;
use fictionet_codec::{Fed, Parse};
use fictionet_protocols::http1::{Error, Message};

/// Where each message of a stream ends, as this crate's reader finds
/// them, and the error it stopped at, if it did.
type Read = (Vec<usize>, Option<Error>);

/// Feeds the reader each chunk in turn and says where each message ended,
/// counted from the first byte of the stream.
fn ends(chunks: &[&[u8]]) -> Read {
    let mut reader = Message::<256>::request();
    let mut ends = Vec::new();
    let mut offset = 0;
    for chunk in chunks {
        let mut rest: &[u8] = chunk;
        loop {
            let (used, fed) = match reader.feed(rest) {
                Ok(fed) => fed,
                Err(error) => return (ends, Some(error)),
            };
            offset += used;
            rest = &rest[used..];
            if fed.is_last() {
                ends.push(offset);
                reader.reset();
            } else if used == 0 && fed == Fed::Nothing {
                break;
            }
        }
    }
    match reader.end() {
        Ok(Some(_)) => ends.push(offset),
        Ok(None) => {}
        Err(error) => return (ends, Some(error)),
    }
    (ends, None)
}

/// The same reading, checked to be the same however the stream is cut in
/// two.
fn ends_however_cut(stream: &[u8]) -> Read {
    let whole = ends(&[stream]);
    for cut in 0..=stream.len() {
        let (before, after) = stream.split_at(cut);
        assert_eq!(
            ends(&[before, after]),
            whole,
            "cut at {cut} of {:?}",
            String::from_utf8_lossy(stream)
        );
    }
    whole
}

/// A request before it is written: its head as lines, and its body as it
/// goes on the wire.
#[derive(Clone)]
struct Built {
    lines: Vec<String>,
    body: Vec<u8>,
    chunked: bool,
    length: Option<usize>,
}

impl Built {
    fn wire(&self) -> Vec<u8> {
        let mut wire = self.lines.join("\r\n").into_bytes();
        wire.extend(b"\r\n\r\n");
        wire.extend(&self.body);
        wire
    }
}

fn pick<'a>(varied: &mut Varied, among: &[&'a str]) -> &'a str {
    among[varied.next() as usize % among.len()]
}

/// Bytes for a body. Some are what a smuggler would put there: the end of
/// a chunked body and a whole request.
fn payload(varied: &mut Varied, length: usize) -> Vec<u8> {
    let bait = b"0\r\n\r\nGET /admin HTTP/1.1\r\nHost: evil.test\r\nContent-Length: 5\r\n\r\n";
    let mut bytes = varied.bytes(length);
    if varied.next().is_multiple_of(2) {
        for (to, from) in bytes.iter_mut().zip(bait.iter().cycle()) {
            *to = *from;
        }
    }
    bytes
}

/// A request built from the grammar of RFC 9112: a request line (section
/// 3), field lines with optional whitespace around their values (section
/// 5), and a body framed by Content-Length or by chunks (sections 6 and
/// 7), each spelled one of the ways the grammar allows.
fn build(varied: &mut Varied) -> Built {
    let method = pick(
        varied,
        &[
            "GET",
            "POST",
            "PUT",
            "DELETE",
            "M-SEARCH",
            "a!#$%&'*+-.^_`|~9",
        ],
    );
    let target = pick(
        varied,
        &[
            "/",
            "/a/b",
            "/~u/%7E?x=1&y=:@",
            "/;p=1,2?",
            "http://plc.test/x",
            "/a?b",
        ],
    );
    let mut lines = vec![format!("{method} {target} HTTP/1.1")];
    let host = pick(varied, &["plc.test", "a.test:8080", "[::1]:80", ""]);
    let mut fields = vec![format!(
        "{}:{host}",
        pick(varied, &["Host", "host", "HOST"])
    )];
    for _ in 0..varied.next() % 4 {
        let name = pick(varied, &["Accept", "x-b3", "Cookie", "If-Match", "X_y.z"]);
        let value = pick(varied, &["*/*", "a=b; c=\"d\"", "\"e\tf\"", "", "x, y"]);
        let space = pick(varied, &["", " ", "\t", " \t "]);
        fields.push(format!("{name}:{space}{value}{space}"));
    }
    let mut body = Vec::new();
    let mut chunked = false;
    let mut length = None;
    match varied.next() % 3 {
        0 => {}
        1 => {
            let count = (varied.next() % 70) as usize;
            body = payload(varied, count);
            length = Some(count);
            let name = pick(
                varied,
                &["Content-Length", "content-length", "CONTENT-LENGTH"],
            );
            match varied.next() % 4 {
                0 => fields.push(format!("{name}: {count}")),
                1 => fields.push(format!("{name}:\t00{count} ")),
                2 => fields.push(format!("{name}: {count} , {count}")),
                _ => {
                    fields.push(format!("{name}:{count}"));
                    fields.push(format!("Content-Length: {count}"));
                }
            }
        }
        _ => {
            chunked = true;
            fields.push(
                pick(
                    varied,
                    &[
                        "Transfer-Encoding: chunked",
                        "transfer-encoding:CHUNKED",
                        "Transfer-Encoding: , chunked ,",
                        "TRANSFER-ENCODING:\tChunked\t",
                    ],
                )
                .to_owned(),
            );
            for _ in 0..varied.next() % 4 {
                let count = 1 + (varied.next() % 40) as usize;
                let size = match varied.next() % 3 {
                    0 => format!("{count:x}"),
                    1 => format!("{count:X}"),
                    _ => format!("00{count:x}"),
                };
                let extension = pick(varied, &["", ";a", ";a=b", " ; a=\"b c\"", ";a;b=c"]);
                body.extend(format!("{size}{extension}\r\n").as_bytes());
                body.extend(payload(varied, count));
                body.extend(b"\r\n");
            }
            body.extend(pick(varied, &["0", "000", "0;last"]).as_bytes());
            body.extend(b"\r\n");
            for _ in 0..varied.next() % 3 {
                body.extend(pick(varied, &["Digest: abc\r\n", "X-T:\t1 \r\n"]).as_bytes());
            }
            body.extend(b"\r\n");
        }
    }
    // Fields may come in any order.
    let turn = varied.next() as usize % fields.len();
    fields.rotate_left(turn);
    lines.extend(fields);
    Built {
        lines,
        body,
        chunked,
        length,
    }
}

/// A stream of built requests, with the empty lines a client may send
/// before a request line, and where each request ends.
fn stream(varied: &mut Varied, first: &[u8]) -> (Vec<u8>, Vec<usize>) {
    let mut bytes = first.to_vec();
    let mut ends = vec![bytes.len()];
    for _ in 0..varied.next() % 3 {
        bytes.extend(pick(varied, &["", "", "\r\n", "\r\n\r\n"]).as_bytes());
        bytes.extend(build(varied).wire());
        ends.push(bytes.len());
    }
    (bytes, ends)
}

#[test]
fn built_streams_end_where_they_were_built_to_whole_and_cut() {
    let mut varied = Varied(61);
    for _ in 0..300 {
        let first = build(&mut varied).wire();
        let (bytes, built) = stream(&mut varied, &first);
        assert_eq!(
            ends_however_cut(&bytes),
            (built.clone(), None),
            "{:?}",
            String::from_utf8_lossy(&bytes)
        );
        // The other readers are right about streams with one reading.
        for temper in TEMPERS {
            assert_eq!(reference(&bytes, temper), built, "{temper:?}");
        }
    }
}

/// How another reader decides what frames a body. Each way is one that
/// servers have shipped.
#[derive(Clone, Copy, Debug)]
struct Temper {
    /// Content-Length is looked at before Transfer-Encoding.
    length_first: bool,
    /// Any Transfer-Encoding that mentions chunked counts as chunked.
    /// Otherwise its last coding must be chunked.
    any_chunked: bool,
    /// The last Content-Length field is used. Otherwise the first.
    last_length: bool,
    /// A Content-Length is read as far as its digits go, after an optional
    /// sign. Otherwise it must be digits alone.
    loose_number: bool,
    /// Both framing fields together, or lengths that differ, are refused.
    refuses_conflict: bool,
    /// A chunk may end in a bare LF.
    bare_lf: bool,
}

const TEMPERS: [Temper; 4] = [
    Temper {
        length_first: false,
        any_chunked: false,
        last_length: true,
        loose_number: false,
        refuses_conflict: false,
        bare_lf: false,
    },
    Temper {
        length_first: true,
        any_chunked: true,
        last_length: false,
        loose_number: true,
        refuses_conflict: false,
        bare_lf: true,
    },
    Temper {
        length_first: false,
        any_chunked: true,
        last_length: false,
        loose_number: true,
        refuses_conflict: false,
        bare_lf: true,
    },
    Temper {
        length_first: false,
        any_chunked: false,
        last_length: false,
        loose_number: false,
        refuses_conflict: true,
        bare_lf: false,
    },
];

/// A Content-Length value as a temper reads it.
fn number(value: &[u8], temper: Temper) -> Option<usize> {
    let text = std::str::from_utf8(value).ok()?;
    if temper.loose_number {
        let text = text.trim().trim_start_matches('+');
        let digits = text.bytes().take_while(u8::is_ascii_digit).count();
        return text[..digits].parse().ok();
    }
    // A list of numbers, of which one is taken.
    let members: Vec<&str> = text.split(',').map(str::trim).collect();
    let numbers: Option<Vec<usize>> = members
        .iter()
        .map(|member| {
            let digits = !member.is_empty() && member.bytes().all(|byte| byte.is_ascii_digit());
            digits.then(|| member.parse().ok()).flatten()
        })
        .collect();
    let numbers = numbers?;
    if temper.refuses_conflict && numbers.iter().any(|number| Some(number) != numbers.first()) {
        return None;
    }
    if temper.last_length {
        numbers.last().copied()
    } else {
        numbers.first().copied()
    }
}

/// Where each request of `stream` ends, as another reader finds them: the
/// head by `httparse`, and the body by the framing fields as `temper`
/// takes them. It stops at the first request it cannot read.
fn reference(stream: &[u8], temper: Temper) -> Vec<usize> {
    let mut ends = Vec::new();
    let mut at = 0;
    while at < stream.len() {
        let mut fields = [httparse::EMPTY_HEADER; 32];
        let mut head = httparse::Request::new(&mut fields);
        let Ok(httparse::Status::Complete(head_len)) = head.parse(&stream[at..]) else {
            return ends;
        };
        let named = |name: &str| {
            head.headers
                .iter()
                .filter(|field| field.name.eq_ignore_ascii_case(name))
                .map(|field| field.value)
                .collect::<Vec<&[u8]>>()
        };
        let codings = named("transfer-encoding");
        let lengths = named("content-length");
        let chunked = if temper.any_chunked {
            codings.iter().any(|value| {
                value
                    .to_ascii_lowercase()
                    .windows(7)
                    .any(|w| w == b"chunked")
            })
        } else {
            codings.last().is_some_and(|value| {
                value
                    .rsplit(|&byte| byte == b',')
                    .map(<[u8]>::trim_ascii)
                    .find(|member| !member.is_empty())
                    .is_some_and(|last| last.eq_ignore_ascii_case(b"chunked"))
            })
        };
        let length = match (lengths.first(), lengths.last()) {
            (Some(first), Some(last)) => {
                let value = if temper.last_length { last } else { first };
                match number(value, temper) {
                    Some(length) => Some(length),
                    None => return ends,
                }
            }
            _ => None,
        };
        if temper.refuses_conflict {
            let differ = lengths.iter().any(|value| number(value, temper) != length);
            if differ || (!codings.is_empty() && (!lengths.is_empty() || !chunked)) {
                return ends;
            }
        }
        at += head_len;
        let by_length = length.filter(|_| temper.length_first || !chunked);
        if let Some(length) = by_length {
            if length > stream.len() - at {
                return ends;
            }
            at += length;
        } else if chunked {
            let Some(end) = chunks(stream, at, temper.bare_lf) else {
                return ends;
            };
            at = end;
        }
        ends.push(at);
    }
    ends
}

/// Where a chunked body that starts at `at` ends, as another reader finds
/// it: chunk sizes by `httparse`, then lines to an empty one.
fn chunks(stream: &[u8], mut at: usize, bare_lf: bool) -> Option<usize> {
    let line_end = |at: usize| {
        if stream[at..].starts_with(b"\r\n") {
            Some(at + 2)
        } else if bare_lf && stream[at..].starts_with(b"\n") {
            Some(at + 1)
        } else {
            None
        }
    };
    loop {
        let httparse::Status::Complete((used, size)) =
            httparse::parse_chunk_size(&stream[at..]).ok()?
        else {
            return None;
        };
        at += used;
        if size == 0 {
            break;
        }
        let size = usize::try_from(size).ok()?;
        if size > stream.len() - at {
            return None;
        }
        at = line_end(at + size)?;
    }
    // The trailer section: lines up to an empty one.
    loop {
        if let Some(end) = line_end(at) {
            return Some(end);
        }
        let line = stream[at..].iter().position(|&byte| byte == b'\n')?;
        at += line + 1;
    }
}

/// One way to bend a built request so that readers may frame it
/// differently. It changes the lines of the head or the bytes of the body,
/// and says whether it applies to the request.
type Bend = fn(&mut Built) -> bool;

fn add_field(built: &mut Built, field: &str, first: bool) {
    if first {
        built.lines.insert(1, field.to_owned());
    } else {
        built.lines.push(field.to_owned());
    }
}

/// Replaces the first line that names `name` with what `with` makes of its
/// value.
fn respell(built: &mut Built, name: &str, with: impl Fn(&str) -> String) -> bool {
    for line in built.lines.iter_mut().skip(1) {
        if let Some((found, value)) = line.split_once(':')
            && found.eq_ignore_ascii_case(name)
        {
            *line = with(value);
            return true;
        }
    }
    false
}

const BENDS: &[(&str, Bend)] = &[
    ("both framing fields, length last", |built| {
        add_field(built, "Content-Length: 4", false);
        built.chunked
    }),
    ("both framing fields, length first", |built| {
        add_field(built, "Content-Length: 4", true);
        built.chunked
    }),
    ("both framing fields, coding last", |built| {
        add_field(built, "Transfer-Encoding: chunked", false);
        built.length.is_some()
    }),
    ("both framing fields, coding first", |built| {
        add_field(built, "Transfer-Encoding: chunked", true);
        built.length.is_some()
    }),
    ("a second, shorter length after", |built| {
        add_field(built, "Content-Length: 0", false);
        built.length.is_some_and(|length| length > 0)
    }),
    ("a second, shorter length before", |built| {
        add_field(built, "Content-Length: 0", true);
        built.length.is_some_and(|length| length > 0)
    }),
    ("a length list that disagrees", |built| {
        respell(built, "content-length", |_| "Content-Length: 0, 7".into())
    }),
    ("a signed length", |built| {
        respell(built, "content-length", |value| {
            format!(
                "Content-Length: +{}",
                value.trim().split(',').next().unwrap_or("0").trim()
            )
        })
    }),
    ("a length with a tail", |built| {
        respell(built, "content-length", |_| "Content-Length: 3 4".into())
    }),
    ("a hex length", |built| {
        respell(built, "content-length", |_| "Content-Length: 0x10".into())
    }),
    ("a length with a control byte", |built| {
        respell(built, "content-length", |_| "Content-Length: 3\x0b".into())
    }),
    ("an empty length", |built| {
        respell(built, "content-length", |_| "Content-Length:".into())
    }),
    ("a space before the colon of the length", |built| {
        respell(built, "content-length", |value| {
            format!("Content-Length :{value}")
        })
    }),
    ("a space before the colon of the coding", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding : chunked".into()
        })
    }),
    ("a coding that is almost chunked", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding: xchunked".into()
        })
    }),
    ("chunked, then another coding", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding: chunked, identity".into()
        })
    }),
    ("chunked with a parameter", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding: chunked;q=1".into()
        })
    }),
    ("chunked in quotes", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding: \"chunked\"".into()
        })
    }),
    ("chunked without its comma", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding: gzip chunked".into()
        })
    }),
    ("chunked twice", |built| {
        add_field(built, "Transfer-Encoding: chunked", false);
        built.chunked
    }),
    ("chunked, then identity in another field", |built| {
        add_field(built, "Transfer-encoding: identity", false);
        built.chunked
    }),
    ("a folded coding", |built| {
        respell(built, "transfer-encoding", |_| {
            "Transfer-Encoding:\r\n chunked".into()
        })
    }),
    ("a coding hidden behind a bare CR", |built| {
        add_field(built, "X: y\rTransfer-Encoding: chunked", false);
        built.length.is_some()
    }),
    ("a coding hidden behind a bare LF", |built| {
        add_field(built, "X: y\nTransfer-Encoding: chunked", false);
        built.length.is_some()
    }),
    ("a NUL in a field", |built| {
        add_field(built, "X: a\0b", true);
        true
    }),
    ("a coding in HTTP/1.0", |built| {
        built.lines[0] = built.lines[0].replace("HTTP/1.1", "HTTP/1.0");
        built.chunked
    }),
    ("a tab in the request line", |built| {
        built.lines[0] = built.lines[0].replacen(' ', "\t", 1);
        true
    }),
    ("two spaces in the request line", |built| {
        built.lines[0] = built.lines[0].replacen(' ', "  ", 1);
        true
    }),
    ("a first field that starts with a space", |built| {
        built.lines[1].insert(0, ' ');
        true
    }),
    ("a second host", |built| {
        add_field(built, "Host: evil.test", false);
        true
    }),
    ("bare LF line endings in the head", |built| {
        let joined = built.lines.join("\n");
        built.lines = vec![joined];
        true
    }),
    ("a chunk size with a hex prefix", |built| {
        bend_first_size(built, |size| format!("0x{size}"))
    }),
    ("a chunk size after a space", |built| {
        bend_first_size(built, |size| format!(" {size}"))
    }),
    ("a chunk size before a space", |built| {
        bend_first_size(built, |size| format!("{size} "))
    }),
    ("a signed chunk size", |built| {
        bend_first_size(built, |size| format!("+{size}"))
    }),
    ("a chunk size too large to count", |built| {
        bend_first_size(built, |size| format!("10000000000000000{size}"))
    }),
    ("a chunk size line that ends in a bare LF", |built| {
        if !built.chunked {
            return false;
        }
        let Some(at) = built.body.iter().position(|&byte| byte == b'\r') else {
            return false;
        };
        built.body.remove(at);
        true
    }),
    ("chunk bytes that end in a bare LF", |built| {
        // The CR after the bytes of the first chunk: past its size line
        // and as many bytes as the size says.
        let Some(line) = built.body.iter().position(|&byte| byte == b'\r') else {
            return false;
        };
        let digits: String = built.body[..line]
            .iter()
            .map(|&byte| char::from(byte))
            .take_while(char::is_ascii_hexdigit)
            .collect();
        let Ok(size @ 1..) = usize::from_str_radix(&digits, 16) else {
            return false;
        };
        if !built.chunked {
            return false;
        }
        built.body.remove(line + 2 + size);
        true
    }),
    ("a chunk extension with a line feed in it", |built| {
        bend_first_size(built, |size| format!("{size};a=\"b\nc\""))
    }),
];

/// Respells the first chunk size line of a chunked body.
fn bend_first_size(built: &mut Built, with: impl Fn(&str) -> String) -> bool {
    if !built.chunked {
        return false;
    }
    let Some(end) = built.body.iter().position(|&byte| byte == b'\r') else {
        return false;
    };
    let line = String::from_utf8_lossy(&built.body[..end]).into_owned();
    let size = line.split(';').next().unwrap_or(&line).trim();
    built.body.splice(..end, with(size).into_bytes());
    true
}

#[test]
fn bent_streams_are_refused_or_end_where_every_other_reader_ends_them() {
    let mut varied = Varied(62);
    let mut split = vec![0usize; BENDS.len()];
    for _ in 0..120 {
        let plain = build(&mut varied);
        for (place, (name, bend)) in BENDS.iter().enumerate() {
            let mut bent = plain.clone();
            if !bend(&mut bent) {
                continue;
            }
            let (bytes, _) = stream(&mut varied, &bent.wire());
            let shown = String::from_utf8_lossy(&bytes).into_owned();
            // Two readers of this crate, one fed whole and one cut: the
            // same ends and the same refusal.
            let (ours, _) = ends_however_cut(&bytes);
            let others = TEMPERS.map(|temper| reference(&bytes, temper));
            for (theirs, temper) in others.iter().zip(TEMPERS) {
                for (message, (our_end, their_end)) in ours.iter().zip(theirs).enumerate() {
                    assert_eq!(
                        our_end, their_end,
                        "{name}: message {message} of {shown:?}, against {temper:?}"
                    );
                }
            }
            // A bend that the other readers frame differently among
            // themselves is one this crate's reader must not read at all.
            let disagree = others.iter().any(|one| {
                others
                    .iter()
                    .any(|other| one.first().zip(other.first()).is_some_and(|(a, b)| a != b))
            });
            if disagree {
                split[place] += 1;
                assert!(ours.is_empty(), "{name}: {shown:?}");
            }
        }
    }
    // The bends are real: many of them make the other readers frame the
    // same bytes differently among themselves.
    let splitting = split.iter().filter(|&&count| count > 0).count();
    assert!(
        splitting >= 8,
        "only {splitting} bends split the readers: {split:?}"
    );
}

#[test]
fn every_bend_of_a_framing_field_is_refused() {
    // Each bend, on a request it applies to, with what the reader says.
    let mut varied = Varied(63);
    let mut refused = vec![None; BENDS.len()];
    for _ in 0..200 {
        let plain = build(&mut varied);
        for (place, (_, bend)) in BENDS.iter().enumerate() {
            let mut bent = plain.clone();
            if bend(&mut bent) {
                let (found, error) = ends(&[&bent.wire()]);
                assert!(found.is_empty() && error.is_some(), "{:?}", BENDS[place].0);
                refused[place] = error;
            }
        }
    }
    for ((name, _), error) in BENDS.iter().zip(&refused) {
        assert!(error.is_some(), "{name} was never tried");
    }
    // The refusals name the rule that was broken.
    let said = |name: &str| {
        let place = BENDS.iter().position(|(bend, _)| *bend == name);
        place.and_then(|place| refused[place])
    };
    assert_eq!(
        said("both framing fields, length last"),
        Some(Error::TransferEncodingAndContentLength)
    );
    assert_eq!(
        said("a length list that disagrees"),
        Some(Error::ConflictingContentLength)
    );
    assert_eq!(said("a signed length"), Some(Error::ContentLength));
    assert_eq!(
        said("chunked, then another coding"),
        Some(Error::ChunkedNotLast)
    );
    assert_eq!(
        said("a coding in HTTP/1.0"),
        Some(Error::Http10TransferEncoding)
    );
    assert_eq!(
        said("a chunk size with a hex prefix"),
        Some(Error::ChunkSize)
    );
    assert_eq!(
        said("bare LF line endings in the head"),
        Some(Error::LineEnding)
    );
}

//! httparse's own test inputs (httparse 1.10.1, src/lib.rs and
//! tests/uri.rs), read by httparse and by our decoder, side by side.
//! httparse runs here, in its default configuration, so what it decides is
//! what this version of it does, not a copy of its expectations.
//!
//! Where the two decide the same, nothing more is asked. Where they part
//! ways, the case is listed with the RFC text that settles it and what the
//! decoder must do: (c) the RFC lets the two differ; (d) httparse takes
//! what the grammar rules out.

#[path = "difftest/run.rs"]
#[allow(dead_code)]
mod run;

#[path = "difftest/heads.rs"]
mod heads;

#[path = "difftest/httparse_cases.rs"]
mod httparse_cases;

use fictionet_codec::parse::Fed;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_http1::http1::{Asked, ChunkLine, ChunkLineError, ChunkSize};
pub use heads::Side;
use heads::{Fields, Head, head_at_every_cut, with_host};

#[derive(Clone, Copy)]
pub struct Input {
    pub file: &'static str,
    pub test: &'static str,
    pub side: Side,
    pub wire: &'static [u8],
}

/// What httparse decided, in the decoder's terms.
fn httparse_head(side: Side, wire: &[u8]) -> Head {
    let mut headers = [httparse::EMPTY_HEADER; 64];
    let fields = |headers: &[httparse::Header<'_>]| -> Fields {
        headers
            .iter()
            .map(|h| (h.name.as_bytes().to_vec(), h.value.to_vec()))
            .collect()
    };
    match side {
        Side::Request => {
            let mut request = httparse::Request::new(&mut headers);
            match request.parse(wire) {
                Ok(httparse::Status::Complete(_)) => Head::Request {
                    method: request.method.expect("a method").as_bytes().to_vec(),
                    target: request.path.expect("a path").as_bytes().to_vec(),
                    version: (1, request.version.expect("a version")),
                    fields: fields(request.headers),
                },
                Ok(httparse::Status::Partial) => Head::Waiting,
                Err(e) => Head::Refused(format!("httparse {e:?}")),
            }
        }
        Side::Response => {
            let mut response = httparse::Response::new(&mut headers);
            match response.parse(wire) {
                Ok(httparse::Status::Complete(_)) => Head::Response {
                    version: (1, response.version.expect("a version")),
                    status: response.code.expect("a code"),
                    reason: response.reason.expect("a reason").as_bytes().to_vec(),
                    fields: fields(response.headers),
                },
                Ok(httparse::Status::Partial) => Head::Waiting,
                Err(e) => Head::Refused(format!("httparse {e:?}")),
            }
        }
    }
}

/// What the decoder decided. A request gets a Host field when it has
/// none (see `with_host`), and the field is taken out of what it reports.
fn our_head(input: &Input) -> Head {
    let (wire, added) = match input.side {
        Side::Request => with_host(input.wire),
        Side::Response => (input.wire.to_vec(), false),
    };
    let mut head = head_at_every_cut(&wire, input.side, Asked::Other);
    if let (true, Head::Request { fields, .. }) = (added, &mut head) {
        assert_eq!(
            fields.pop(),
            Some((b"Host".to_vec(), b"h".to_vec())),
            "the Host field added last"
        );
    }
    head
}

fn same(ours: &Head, theirs: &Head) -> bool {
    match (ours, theirs) {
        (Head::Refused(_), Head::Refused(_)) => true,
        _ => ours == theirs,
    }
}

/// What the decoder does where it parts ways with httparse.
#[derive(Clone, Copy, Debug)]
enum Ours {
    /// It refuses the head, for this reason.
    Refuses(&'static str),
    /// It has not decided when the octets run out, and refuses the head
    /// once it ends (the input with CRLF CRLF after it).
    Waits,
    /// It takes the head, with these field lines, which httparse refuses.
    TakesFields(&'static [(&'static [u8], &'static [u8])]),
    /// It takes the head with this reason-phrase, where httparse reports
    /// another.
    Reason(&'static [u8]),
    /// A difftest finding: what the decoder does is not what the RFC
    /// requires. The case is left to the finding's own test, which is
    /// ignored until the engine is fixed.
    Finding(u32),
}

use Ours::*;

const LF_ALONE: &str = "(c) RFC 9112 2.2: a recipient MAY take a bare LF as a line end; the decoder takes CRLF only, and refuses the head.";
const NOT_A_TARGET: &str = "(d) RFC 9112 3.2: a request-target is origin-form (absolute-path [ \"?\" query ]), absolute-form, authority-form (CONNECT) or \"*\" (OPTIONS); this is none of them, and a server SHOULD answer 400. httparse takes any run of visible octets.";
const BAD_PCHAR: &str = "(d) RFC 9112 3.2.1, RFC 3986 3.3, 3.4: the path and query hold pchar, \"/\" and \"?\" only, so not this octet. httparse takes any visible octet.";
const BAD_PERCENT: &str = "(d) RFC 3986 2.1: pct-encoded = \"%\" HEXDIG HEXDIG; a % with fewer than two hex digits after it is no pct-encoded and no pchar.";
const FOLD_REPLACED: &str = "(d) RFC 9112 5.2: a user agent that receives an obs-fold in a response MUST replace it with one or more SP before interpreting the field value; the client does. httparse refuses it unless allow_obsolete_multiline_headers_in_responses is set.";

/// Every input on which the decoder and httparse decide differently, with
/// the class of the difference and the RFC text that settles it.
const APART: &[(&str, Ours, &str)] = &[
    (
        "test_request_simple_with_whatwg_query_params",
        Refuses("BadRequestLine"),
        BAD_PCHAR,
    ),
    ("test_request_newlines", Refuses("Malformed"), LF_ALONE),
    (
        "test_request_empty_lines_prefix",
        Refuses("BadRequestLine"),
        "(c) RFC 9112 2.2: a server SHOULD ignore at least one empty line before the request-line; the decoder ignores one, and the second is no request-line. httparse ignores any number.",
    ),
    (
        "test_request_empty_lines_prefix_lf_only",
        Refuses("Malformed"),
        LF_ALONE,
    ),
    (
        "test_request_path_backslash",
        Refuses("Malformed"),
        LF_ALONE,
    ),
    (
        "test_request_with_invalid_but_short_version",
        Waits,
        "(c) RFC 9112 3: the decoder decides on a request-line when the line ends, httparse at the octet that rules it out; the RFC fixes no point, and the decoder's limits bound what it holds. It refuses the line once it ends.",
    ),
    ("test_response_newlines", Refuses("response None"), LF_ALONE),
    (
        "test_response_reason_missing_no_space",
        Refuses("response None"),
        "(d) RFC 9112 4: status-line = HTTP-version SP status-code SP [ reason-phrase ]; the SP after the status code is required even with no reason. httparse takes the line without it.",
    ),
    (
        "test_response_reason_missing_no_space_with_headers",
        Refuses("response None"),
        "(d) RFC 9112 4, as above.",
    ),
    (
        "RESPONSE_REASON_WITH_OBS_TEXT_BYTE",
        Reason(b"X\xffZ"),
        "(c) RFC 9112 4: reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ), so the line is valid and the decoder reports the phrase as sent; httparse reports an empty reason for one that is not UTF-8. A client SHOULD ignore the reason-phrase, so either serves.",
    ),
    ("test_response_no_cr", Refuses("response None"), LF_ALONE),
    (
        "RESPONSE_WITH_OBSOLETE_LINE_FOLDING_AT_START",
        TakesFields(&[(b"Line-Folded-Header", b"hello there")]),
        FOLD_REPLACED,
    ),
    (
        "RESPONSE_WITH_OBSOLETE_LINE_FOLDING_AT_END",
        TakesFields(&[(b"Line-Folded-Header", b"hello there")]),
        FOLD_REPLACED,
    ),
    (
        "RESPONSE_WITH_OBSOLETE_LINE_FOLDING_IN_MIDDLE",
        Finding(1),
        FOLD_REPLACED,
    ),
    (
        "RESPONSE_WITH_OBSOLETE_LINE_FOLDING_IN_EMPTY_HEADER",
        TakesFields(&[(b"Line-Folded-Header", b"")]),
        FOLD_REPLACED,
    ),
    (
        "urltest_046",
        Refuses("BadRequestLine"),
        "(d) RFC 3986 3.2.2, 3.3: \"[\" and \"]\" are gen-delims, allowed only around an IP-literal host, not in a path.",
    ),
    (
        "urltest_047",
        Refuses("BadRequestLine"),
        "(d) RFC 3986 3.3, as above.",
    ),
    ("urltest_056", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_066", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_067", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_093", Refuses("BadRequestLine"), BAD_PERCENT),
    ("urltest_100", Refuses("BadRequestLine"), BAD_PERCENT),
    ("urltest_101", Refuses("BadRequestLine"), BAD_PERCENT),
    ("urltest_102", Refuses("BadRequestLine"), BAD_PERCENT),
    ("urltest_103", Refuses("BadRequestLine"), BAD_PERCENT),
    ("urltest_119", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_146", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_147", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_148", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_149", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_150", Refuses("BadRequestLine"), BAD_PCHAR),
    ("urltest_168", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_169", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_174", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_175", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_176", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_177", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_220", Refuses("BadRequestLine"), BAD_PCHAR),
    ("urltest_231", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_245", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_248", Refuses("BadRequestLine"), NOT_A_TARGET),
    ("urltest_255", Refuses("BadRequestLine"), BAD_PERCENT),
    ("urltest_nvidia", Refuses("BadRequestLine"), BAD_PCHAR),
];

fn apart(test: &str) -> Option<(Ours, &'static str)> {
    APART
        .iter()
        .find(|(name, _, _)| *name == test)
        .map(|(_, ours, why)| (*ours, *why))
}

fn as_listed(input: &Input, ours: &Head, expected: Ours) -> bool {
    match (expected, ours) {
        (Refuses(why), Head::Refused(got)) => got == why,
        (Waits, Head::Waiting) => {
            let mut ended = input.wire.to_vec();
            ended.extend_from_slice(b"\r\n\r\n");
            let ended = Input {
                wire: ended.leak(),
                ..*input
            };
            matches!(our_head(&ended), Head::Refused(_))
        }
        (TakesFields(want), Head::Request { fields, .. } | Head::Response { fields, .. }) => {
            fields.len() == want.len()
                && fields
                    .iter()
                    .zip(want.iter())
                    .all(|((n, v), (wn, wv))| n == wn && v == wv)
        }
        (Reason(want), Head::Response { reason, .. }) => reason == want,
        _ => false,
    }
}

#[test]
fn httparse_inputs_decide_as_httparse_or_as_listed() {
    let mut failures = Vec::new();
    let mut findings = Vec::new();
    for input in httparse_cases::MESSAGES {
        let theirs = httparse_head(input.side, input.wire);
        let listed = apart(input.test);
        if let Some((Finding(n), _)) = listed {
            findings.push(n);
            continue;
        }
        let ours = our_head(input);
        let ok = match listed {
            None => same(&ours, &theirs),
            Some((expected, _)) => !same(&ours, &theirs) && as_listed(input, &ours, expected),
        };
        if !ok {
            failures.push(format!(
                "{} :: {}\n  listed   {:?}\n  input    {:?}\n  httparse {:?}\n  ours     {:?}",
                input.file,
                input.test,
                apart(input.test).map(|a| a.0),
                String::from_utf8_lossy(input.wire),
                theirs,
                ours
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    // The inputs left to their findings' own (ignored) tests.
    assert_eq!(findings, [1]);
}

/// A head both take is undecided at every octet before its end: no prefix
/// of it is refused, and none is taken.
#[test]
fn every_prefix_of_a_head_both_take_is_undecided() {
    for input in httparse_cases::MESSAGES {
        let theirs = httparse_head(input.side, input.wire);
        if !matches!(theirs, Head::Request { .. } | Head::Response { .. }) {
            continue;
        }
        let (wire, _) = match input.side {
            Side::Request => with_host(input.wire),
            Side::Response => (input.wire.to_vec(), false),
        };
        if !matches!(
            head_at_every_cut(&wire, input.side, Asked::Other),
            Head::Request { .. } | Head::Response { .. }
        ) {
            continue;
        }
        for end in 0..wire.len() {
            let ours = heads::head_at_every_cut(&wire[..end], input.side, Asked::Other);
            assert_eq!(
                ours,
                Head::Waiting,
                "{} :: {} cut to {end} octets",
                input.file,
                input.test
            );
        }
    }
}

/// Finding 1. RESPONSE_WITH_OBSOLETE_LINE_FOLDING_IN_MIDDLE:
/// `hello  CRLF SP CRLF SP there` holds two obs-folds (OWS CRLF RWS, RFC
/// 9112 5.2): `SP SP CRLF SP`, then `CRLF SP`. A user agent MUST replace
/// each with one or more SP, so the value has at least two SP between
/// `hello` and `there`. The client joins them into one: the second fold's
/// join trims the SP the first one put in (`joinFold`).
#[test]
#[ignore = "difftest finding 1, see board"]
fn each_obs_fold_in_a_response_becomes_at_least_one_space() {
    let input = httparse_cases::MESSAGES
        .iter()
        .find(|i| i.test == "RESPONSE_WITH_OBSOLETE_LINE_FOLDING_IN_MIDDLE")
        .expect("the input");
    let Head::Response { fields, .. } = our_head(input) else {
        panic!("the head is taken");
    };
    let [(name, value)] = fields.as_slice() else {
        panic!("one field: {fields:?}");
    };
    assert_eq!(name, b"Line-Folded-Header");
    let spaces = value
        .strip_prefix(b"hello")
        .and_then(|rest| rest.strip_suffix(b"there"))
        .expect("hello, spaces, there");
    assert!(
        spaces.len() >= 2 && spaces.iter().all(|b| *b == b' '),
        "{:?}",
        String::from_utf8_lossy(value)
    );
}

#[test]
fn every_listed_input_is_an_httparse_input() {
    for (test, _, _) in APART {
        assert!(
            httparse_cases::MESSAGES.iter().any(|i| i.test == *test),
            "{test}"
        );
    }
}

/// httparse's test_all_utf8_char_in_paths, with every two-octet sequence
/// of octets above 0x7F and the three-octet ones from a sample of leads:
/// httparse takes a path that is valid UTF-8. A request-target is ASCII
/// (RFC 9112 3.2, RFC 3986 2: pchar and query are ASCII characters, other
/// octets are percent-encoded), so the decoder refuses each one. (d):
/// httparse takes what the grammar rules out, by default.
#[test]
fn a_target_with_octets_above_ascii_is_refused() {
    let mut sequences: Vec<Vec<u8>> = Vec::new();
    for i in 0x80u8..=0xff {
        for j in 0x80u8..=0xff {
            sequences.push(vec![i, j]);
        }
    }
    for i in [0xe0u8, 0xe2, 0xed, 0xef, 0xf0, 0xf4, 0xff] {
        for j in 0x80u8..=0xff {
            for k in 0x80u8..=0xff {
                sequences.push(vec![i, j, k]);
            }
        }
    }
    let mut httparse_took = 0usize;
    for bytes in &sequences {
        let mut wire = b"GET /".to_vec();
        wire.extend_from_slice(bytes);
        wire.extend_from_slice(b" HTTP/1.1\r\nHost: h\r\n\r\n");
        if matches!(httparse_head(Side::Request, &wire), Head::Request { .. }) {
            httparse_took += 1;
        }
        // The whole wire only: the cuts are checked on the listed inputs,
        // and a hundred thousand targets at every cut would take minutes.
        let ours = heads::first_head(&[&wire], Side::Request, Asked::Other);
        assert_eq!(
            ours,
            Head::Refused("BadRequestLine".into()),
            "target octets {bytes:02x?}"
        );
    }
    // The sample holds valid UTF-8, which httparse takes: the case is a
    // difference, not two parsers agreeing.
    assert!(httparse_took > 0);
}

/// What httparse's parse_chunk_size decides for `line`: the octets of the
/// line and the size, no decision yet, or a refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Chunk {
    Line { length: usize, size: u64 },
    TooLarge,
    Waiting,
    Refused,
}

fn httparse_chunk(line: &[u8]) -> Chunk {
    match httparse::parse_chunk_size(line) {
        Ok(httparse::Status::Complete((length, size))) => Chunk::Line { length, size },
        Ok(httparse::Status::Partial) => Chunk::Waiting,
        Err(_) => Chunk::Refused,
    }
}

fn our_chunk(line: &[u8]) -> Chunk {
    let mut reader = ChunkLine::new(u64::MAX, false);
    let mut input = Piece::new(line);
    reader.step(Time(0), &mut input);
    match reader.next() {
        Some(Ok(Fed::Last(ChunkSize::Exact(size)))) => Chunk::Line {
            length: input.start(),
            size,
        },
        Some(Ok(Fed::Last(ChunkSize::TooLarge))) => Chunk::TooLarge,
        Some(Ok(Fed::More(_))) => panic!("a chunk line in parts"),
        Some(Err(ChunkLineError::Malformed)) => Chunk::Refused,
        Some(Err(ChunkLineError::Cut)) => panic!("cut before the end"),
        None => Chunk::Waiting,
    }
}

/// Where the chunk-line reader parts ways with httparse's.
const CHUNK_APART: &[(&[u8], Chunk, &str)] = &[
    (
        b"3735AB1;foo bar*\r\n",
        Chunk::Refused,
        "(d) RFC 9112 7.1.1: after chunk-ext-name comes BWS \"=\", the next \";\" or the CRLF; \"bar*\" is none. httparse skips extensions without reading them.",
    ),
    (
        b"3735ab1 ; baz \r\n",
        Chunk::Refused,
        "(d) RFC 9112 7.1.1: BWS after a chunk-ext-name is allowed only before \"=\"; here it runs to the CRLF.",
    ),
];

/// The same decision: a size too large to hold is refused either way
/// (httparse at u64 overflow; the reader reports it above its limit and
/// the decoder refuses the body, RFC 9112 7.1).
fn same_chunk(ours: &Chunk, theirs: &Chunk) -> bool {
    matches!((ours, theirs), (Chunk::TooLarge, Chunk::Refused)) || ours == theirs
}

#[test]
fn httparse_chunk_lines_decide_as_httparse_or_as_listed() {
    let mut failures = Vec::new();
    for line in httparse_cases::CHUNK_LINES {
        let theirs = httparse_chunk(line);
        let ours = our_chunk(line);
        let listed = CHUNK_APART.iter().find(|(l, _, _)| l == line);
        let ok = match listed {
            None => same_chunk(&ours, &theirs),
            Some((_, expected, _)) => ours != theirs && ours == *expected,
        };
        if !ok {
            failures.push(format!(
                "{:?}\n  httparse {theirs:?}\n  ours     {ours:?}",
                String::from_utf8_lossy(line)
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

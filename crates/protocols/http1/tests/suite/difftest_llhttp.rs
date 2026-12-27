//! llhttp's request and response cases (test/request/*.md,
//! test/response/*.md of llhttp v9.3.0), read by our decoder and compared
//! with what llhttp reported.

use crate::run;

#[path = "../difftest/llhttp_cases.rs"]
mod llhttp_cases;

use fictionet_proto_http1::http1::Asked;
use run::{End, Msg, Outcome, Side, outcome_at_every_cut};

pub struct Message {
    pub begin: usize,
    pub head: bool,
    pub body: &'static [u8],
    pub complete: bool,
}

pub struct Case {
    pub file: &'static str,
    pub title: &'static str,
    pub mode: &'static str,
    pub skip_body: bool,
    pub paused: bool,
    pub input: &'static [u8],
    pub messages: &'static [Message],
    pub error: Option<&'static str>,
}

/// What llhttp reported, in the decoder's terms.
fn reference(case: &Case) -> Outcome {
    let messages = case
        .messages
        .iter()
        .map(|m| Msg {
            head: m.head,
            body: m.body.to_vec(),
            complete: m.complete,
        })
        .collect();
    let end = match case.error {
        None => End::Clean,
        // llhttp stops at a CONNECT or an upgrade and lets the caller take
        // the stream.
        Some(reason) if reason.starts_with("Pause on") => End::Handed,
        // llhttp reads nothing after a message that closes the connection.
        Some("Data after `Connection: close`") => End::Clean,
        Some(_) => End::Error,
    };
    Outcome {
        messages,
        end,
        why: case.error.map(str::to_owned),
    }
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// The case's input with a Host field added to each request head that has
/// none. llhttp is a parser and does not check for Host; RFC 9112 3.2 has a
/// server refuse an HTTP/1.1 request without one, which would hide every
/// other difference. The field goes last in the head, so no line of the
/// case changes what it is next to.
fn with_host(case: &Case) -> Vec<u8> {
    let mut wire = case.input.to_vec();
    if !case.mode.starts_with("request") {
        return wire;
    }
    for message in case.messages.iter().rev() {
        let rest = &wire[message.begin..];
        let crlf = find(rest, b"\r\n\r\n").map(|at| (at + 2, &b"Host: h\r\n"[..]));
        let lf = find(rest, b"\n\n").map(|at| (at + 1, &b"Host: h\n"[..]));
        let end = match (crlf, lf) {
            (Some(a), Some(b)) => Some(if a.0 <= b.0 { a } else { b }),
            (a, b) => a.or(b),
        };
        let Some((at, field)) = end else { continue };
        let head = &rest[..at];
        let has_host = head
            .split(|b| *b == b'\n')
            .skip(1)
            .any(|line| line.len() >= 5 && line[..5].eq_ignore_ascii_case(b"host:"));
        if !has_host {
            let at = message.begin + at;
            wire.splice(at..at, field.iter().copied());
        }
    }
    wire
}

fn ours(case: &Case) -> Outcome {
    let wire = with_host(case);
    let eof = case.mode.ends_with("finish");
    let asked = [if case.skip_body {
        Asked::Head
    } else {
        Asked::Other
    }];
    let side = if case.mode.starts_with("request") {
        Side::Server
    } else {
        Side::Client(&asked)
    };
    let read = outcome_at_every_cut(&wire, side, eof);
    // llhttp refuses a head at the octet that rules it out; the decoder
    // reads a head to its end first, and when the stream ends inside it,
    // reports the error the lines read so far settle. A case that stops
    // inside a refused head is compared with what the decoder says when
    // the stream ends there.
    if !eof && read.end == End::Clean && case.error.is_some() {
        let ended = outcome_at_every_cut(&wire, side, true);
        if ended.end == End::Error {
            return ended;
        }
    }
    read
}

/// Whether a head ends anywhere in `wire` after `from`.
fn head_ends(wire: &[u8], from: usize) -> bool {
    let rest = &wire[from.min(wire.len())..];
    find(rest, b"\r\n\r\n").is_some() || find(rest, b"\n\n").is_some()
}

/// Whether the decoder and llhttp decided the same. llhttp reports a
/// message from its first octet, the decoder from its head: a message
/// llhttp began but did not take a head of, at the end of the input, is
/// left out, when the input holds no end of a head after it for the
/// decoder to have decided on. A message both refuse is compared by that
/// alone (llhttp can pass on some of a body before the octet that breaks
/// it). Where llhttp hands the stream on, messages are compared up to
/// there.
fn agree(case: &Case, ours: &Outcome, theirs: &Outcome) -> bool {
    let mut theirs = theirs.clone();
    if let (Some(last), Some(begun)) = (theirs.messages.last(), case.messages.last()) {
        let undecided = !last.head && ours.messages.len() < theirs.messages.len();
        if undecided && (theirs.end == End::Clean || !head_ends(case.input, begun.begin)) {
            theirs.messages.pop();
            theirs.end = End::Clean;
        }
    }
    match (theirs.end, ours.end) {
        (End::Handed, End::Error) => false,
        (End::Handed, _) => {
            let n = theirs.messages.len();
            ours.messages.len() >= n && ours.messages[..n] == theirs.messages[..]
        }
        (End::Error, End::Error) => {
            let n = theirs.messages.len();
            n == ours.messages.len()
                && ours.messages[..n.saturating_sub(1)] == theirs.messages[..n.saturating_sub(1)]
        }
        _ => ours.messages == theirs.messages && ours.end == theirs.end,
    }
}

/// What the decoder does where it parts ways with llhttp.
#[derive(Clone, Copy, Debug)]
enum Ours {
    /// It refuses the message, for this reason.
    Refuses(&'static str),
    /// It takes every message llhttp took, with no error.
    Takes,
    /// It frames the first message's body by its Content-Length: this many
    /// content octets, and not ended.
    Frames(usize),
}

use Ours::*;

/// Every case where the decoder and llhttp decide differently, with the
/// class of the difference and the RFC text that settles it:
/// (c) the RFC lets the two differ, or requires what the decoder does and
/// llhttp's case runs in one of its opt-in lenient modes; (d) llhttp, in its
/// default mode, takes what the grammar rules out.
const APART: &[(&str, &str, Ours, &str)] = &[
    (
        "request/connection.md",
        "`keep-alive` / Resetting flags when keep-alive is off (1.0, lenient)",
        Takes,
        "(c) RFC 9112 9.3, 9.6: an HTTP/1.0 request without keep-alive closes the connection, and the server processes no request after it; llhttp's lenient keep-alive mode reads on.",
    ),
    (
        "request/connection.md",
        "Parsing multiple tokens / Multiple tokens with folding",
        Refuses("ObsFold"),
        "(c) RFC 9112 5.2: a server MUST reject an obs-fold in a request with 400, or replace it with SP; the decoder rejects. llhttp keeps it in its lenient-headers mode.",
    ),
    (
        "request/connection.md",
        "Parsing multiple tokens / Multiple tokens with folding, LWS, and CRLF",
        Refuses("ObsFold"),
        "(c) RFC 9112 5.2, as above.",
    ),
    (
        "request/connection.md",
        "Parsing multiple tokens / Invalid whitespace token with `Connection` header field (lenient)",
        Refuses("WsBeforeColon"),
        "(c) RFC 9112 5.1: a server MUST reject a request with whitespace between a field name and the colon (400). llhttp's lenient-headers mode takes it.",
    ),
    (
        "request/content-length.md",
        "Invalid whitespace token with `Content-Length` header field (lenient)",
        Refuses("WsBeforeColon"),
        "(c) RFC 9112 5.1, as above.",
    ),
    (
        "request/content-length.md",
        "No error on simultaneous `Content-Length` and `Transfer-Encoding: identity` (lenient)",
        Refuses("Framing(BothClTe)"),
        "(c) RFC 9112 6.1: a server MAY reject a request with both Content-Length and Transfer-Encoding; identity is no transfer coding (RFC 9112 7). llhttp's lenient chunked-length mode takes it.",
    ),
    (
        "request/content-length.md",
        "Content-Length reset when no body is received",
        Frames(52),
        "(c) llhttp's case has its caller tell the parser, through its API, that the request has no body. A server frames a request by its Content-Length (RFC 9112 6.3 item 6): the next request is 52 octets of the first one's 123.",
    ),
    (
        "request/content-length.md",
        "Missing CRLF-CRLF before body (lenient)",
        Takes,
        "(c) RFC 9112 2.2: a bare CR is invalid or replaced by SP, never a line end; the decoder takes no head from the octets given (the head has not ended). llhttp's lenient optional-LF mode ends the head at the CR.",
    ),
    (
        "request/invalid.md",
        "ICE protocol and GET method / HTTP protocol and ANNOUNCE method",
        Takes,
        "(c) RFC 9110 9.1: a method is any token; one the server does not implement is answered 501 by the server, not refused by the message syntax. llhttp ties methods to protocols.",
    ),
    (
        "request/invalid.md",
        "ICE protocol and GET method / Headers separated by dummy characters (lenient)",
        Takes,
        "(c) RFC 9112 2.2: a bare CR is never a line end; the head given has not ended, so the decoder takes nothing, and the request hidden after the CR is not read. llhttp's lenient optional-LF mode ends the head at the CR.",
    ),
    (
        "request/invalid.md",
        "ICE protocol and GET method / Invalid method",
        Takes,
        "(c) RFC 9110 9.1: MKCOLA is a token, so a method; llhttp knows a fixed list.",
    ),
    (
        "request/invalid.md",
        "Invalid space after start line / Only LFs present (lenient)",
        Refuses("Malformed"),
        "(c) RFC 9112 2.2: a recipient MAY take a bare LF as a line end; the decoder takes CRLF only. llhttp's lenient-all mode takes LF.",
    ),
    (
        "request/invalid.md",
        "Invalid space after start line / Spaces before headers (lenient)",
        Refuses("ObsFold"),
        "(c) RFC 9112 5.2: a field line that starts with SP is an obs-fold, which a server rejects or replaces. llhttp's lenient-headers mode takes it.",
    ),
    (
        "request/lenient-headers.md",
        "Header value (lenient)",
        Refuses("Malformed"),
        "(c) RFC 9110 5.5: field-value has no control characters but HTAB; a form feed makes it invalid. llhttp's lenient-headers mode takes it.",
    ),
    (
        "request/lenient-headers.md",
        "Second request header value (lenient)",
        Refuses("Malformed"),
        "(c) RFC 9110 5.5, as above, in the second request.",
    ),
    (
        "request/lenient-headers.md",
        "Header value / Empty headers separated by CR (lenient)",
        Refuses("Malformed"),
        "(c) RFC 9112 2.2, RFC 9110 5.5: a bare CR in a field value is rejected or replaced by SP, never a line end; ended there it would make Transfer-Encoding a field. llhttp's lenient-headers mode does that.",
    ),
    (
        "request/lenient-version.md",
        "Invalid HTTP version (lenient)",
        Refuses("VersionNotSupported"),
        "(c) RFC 9110 6.2, 15.6.6: a server MAY refuse a major version it does not implement with 505. llhttp's lenient-version mode takes HTTP/5.6.",
    ),
    (
        "request/method.md",
        "REPORT request / CONNECT with body",
        Takes,
        "(c) RFC 9110 9.3.6 says a CONNECT request has no content but gives the recipient no rule for one that frames some; the decoder frames by Content-Length (RFC 9112 6.3 item 6), llhttp hands the stream on at the head.",
    ),
    (
        "request/method.md",
        "REPORT request / M-SEARCH request",
        Refuses("BadRequestLine"),
        "(c) RFC 9112 3.2.4: the asterisk-form is only for a server-wide OPTIONS request. llhttp takes it for any method.",
    ),
    (
        "request/method.md",
        "REPORT request / SOURCE request with ICE",
        Refuses("BadRequestLine"),
        "(c) RFC 9112 2.3: HTTP-version is \"HTTP/\" DIGIT \".\" DIGIT; ICE is another protocol, which llhttp also reads.",
    ),
    (
        "request/method.md",
        "REPORT request / OPTIONS request with RTSP",
        Refuses("BadRequestLine"),
        "(c) RFC 9112 2.3: RTSP is another protocol.",
    ),
    (
        "request/method.md",
        "REPORT request / ANNOUNCE request with RTSP",
        Refuses("BadRequestLine"),
        "(c) RFC 9112 2.3: RTSP is another protocol.",
    ),
    (
        "request/method.md",
        "REPORT request / PRI request HTTP2",
        Refuses("BadRequestLine"),
        "(c) RFC 9113 3.4: the HTTP/2 preface is made to be refused by an HTTP/1.1 server; PRI * is no OPTIONS (RFC 9112 3.2.4). llhttp hands the stream on.",
    ),
    (
        "request/sample.md",
        "No HTTP version",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3: request-line = method SP request-target SP HTTP-version; HTTP/0.9 requests are not HTTP/1.1. llhttp takes them by default.",
    ),
    (
        "request/sample.md",
        "Line folding in header value with CRLF",
        Refuses("ObsFold"),
        "(c) RFC 9112 5.2: obs-fold in a request; llhttp lenient-headers.",
    ),
    (
        "request/sample.md",
        "No LF after CR (lenient)",
        Refuses("BadRequestLine"),
        "(c) RFC 9112 2.2: a bare CR is never a line end; llhttp's lenient optional-LF mode ends the request-line there.",
    ),
    (
        "request/sample.md",
        "X-SSL-Nonsense",
        Refuses("ObsFold"),
        "(c) RFC 9112 5.2: obs-fold in a request; llhttp lenient-headers.",
    ),
    (
        "request/transfer-encoding.md",
        "POST with `Transfer-Encoding` and `Content-Length` (lenient)",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2.1: origin-form is absolute-path [ \"?\" query ], with no fragment; the target ends in #hey. llhttp takes fragments by default.",
    ),
    (
        "request/transfer-encoding.md",
        "POST with `chunked` before other transfer-coding (lenient)",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2.1: the target has a fragment, as above.",
    ),
    (
        "request/transfer-encoding.md",
        "POST with `chunked` and duplicate transfer-encoding (lenient)",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2.1: the target has a fragment, as above.",
    ),
    (
        "request/transfer-encoding.md",
        "POST with `chunked` as last transfer-encoding",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2.1: the target has a fragment, as above.",
    ),
    (
        "request/transfer-encoding.md",
        "POST with `chunked` as last transfer-encoding (multiple headers)",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2.1: the target has a fragment, as above.",
    ),
    (
        "request/transfer-encoding.md",
        "Invalid OBS fold after chunked value / Chunk header not terminated by CRLF (lenient)",
        Refuses("body BadChunked"),
        "(c) RFC 9112 7.1: chunk = chunk-size [ chunk-ext ] CRLF; the CR after 6 has no LF. llhttp's lenient optional-LF mode takes it, and then reads the request after it as content.",
    ),
    (
        "request/transfer-encoding.md",
        "Invalid OBS fold after chunked value / Chunk data not terminated by CRLF (lenient)",
        Refuses("body BadChunked"),
        "(c) RFC 9112 7.1: chunk-data is followed by CRLF; llhttp's lenient optional-CRLF mode takes 0 as the next chunk-size.",
    ),
    (
        "request/transfer-encoding.md",
        "Space after chunk header (lenient)",
        Refuses("body BadChunked"),
        "(c) RFC 9112 7.1: chunk-ext starts with BWS \";\"; whitespace after a chunk-size with no extension is outside the grammar. llhttp's lenient spaces mode takes it.",
    ),
    (
        "request/uri.md",
        "Quotes in URI",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2, RFC 3986 3.3: DQUOTE and backslash are not pchar. llhttp takes them by default.",
    ),
    (
        "request/uri.md",
        "Query URL with vertical bar character",
        Refuses("BadRequestLine"),
        "(d) RFC 3986 3.4: | is not a query character.",
    ),
    (
        "request/uri.md",
        "Fragment in URI",
        Refuses("BadRequestLine"),
        "(d) RFC 9112 3.2.1: origin-form has no fragment.",
    ),
    (
        "request/uri.md",
        "`host:port` and basic auth",
        Refuses("Userinfo"),
        "(c) RFC 9110 4.2.4: a recipient SHOULD treat userinfo in an http URI as an error. llhttp takes it.",
    ),
    (
        "response/connection.md",
        "HTTP 304 with Content-Length",
        Refuses("response None"),
        "(d) RFC 9112 2.2: an empty line may be ignored only before a request-line; a status-line is expected after the 304, and an empty line is none. llhttp skips it.",
    ),
    (
        "response/connection.md",
        "HTTP 100 first, then 400",
        Refuses("response None"),
        "(d) RFC 9112 2.2: an empty line after the 100 response is no status-line, as above.",
    ),
    (
        "response/finish.md",
        "It should be safe to finish with cb after empty response",
        Takes,
        "(c) RFC 9112 8: a response framed by the close, with its header section intact, is complete when the connection closes. llhttp's case checks the return of llhttp_finish() and logs no completion.",
    ),
    (
        "response/invalid.md",
        "Incomplete HTTP protocol / Invalid HTTP version",
        Takes,
        "(c) RFC 9112 2.3: HTTP/5.6 is a valid HTTP-version, and RFC 9110 2.5 and 6.2 set no rule for a client that receives a response of a major version it does not implement (only for a higher minor version, and the server's 505 for requests). The client takes the response; llhttp refuses it.",
    ),
    (
        "response/invalid.md",
        "Invalid space after start line / Only LFs present and no body (lenient)",
        Refuses("response None"),
        "(c) RFC 9112 2.2: a recipient MAY take a bare LF as a line end; the decoder takes CRLF only.",
    ),
    (
        "response/invalid.md",
        "Invalid space after start line / Only LFs present (lenient)",
        Refuses("response None"),
        "(c) RFC 9112 2.2, as above.",
    ),
    (
        "response/pipelining.md",
        "Should parse multiple events",
        Refuses("response None"),
        "(d) RFC 9112 2.2, 6.3 item 6: after a body of Content-Length 3 the next octets are the next status-line; CRLF is none. llhttp skips it.",
    ),
    (
        "response/sample.md",
        "RTSP response",
        Refuses("response None"),
        "(c) RFC 9112 2.3: RTSP is another protocol.",
    ),
    (
        "response/sample.md",
        "ICE response",
        Refuses("response None"),
        "(c) RFC 9112 2.3: ICE is another protocol.",
    ),
    (
        "response/sample.md",
        "No reason phrase",
        Refuses("response None"),
        "(d) RFC 9112 4: status-line = HTTP-version SP status-code SP [ reason-phrase ]; the second SP is not optional. llhttp, httparse and hyper take it.",
    ),
    (
        "response/sample.md",
        "No carriage ret (lenient)",
        Refuses("response None"),
        "(c) RFC 9112 2.2: bare LF line ends MAY be taken; the decoder takes CRLF only.",
    ),
    (
        "response/sample.md",
        "Response starting with CRLF",
        Refuses("response None"),
        "(d) RFC 9112 2.2: only a server ignores an empty line before the start-line it expects.",
    ),
    (
        "response/transfer-encoding.md",
        "Invalid OBS fold after chunked value",
        Refuses("response Some(InvalidTransferEncoding)"),
        "(c) RFC 9112 5.2: a client replaces the obs-fold with SP, which leaves `chunked   abc`, no list of transfer codings (RFC 9112 6.1); a response with an invalid framing field is not one the client can read (RFC 9112 6.3). llhttp's lenient-headers mode reads to the close.",
    ),
];

fn apart(case: &Case) -> Option<(Ours, &'static str)> {
    APART
        .iter()
        .find(|(file, title, _, _)| *file == case.file && *title == case.title)
        .map(|(_, _, ours, why)| (*ours, *why))
}

/// Every llhttp case: where the decoder and llhttp agree, nothing more is
/// asked; where they part ways, the difference is listed with the RFC text
/// that settles it, and the decoder does what the list says.
#[test]
fn llhttp_cases_decide_as_llhttp_or_as_listed() {
    let mut failures = Vec::new();
    for case in llhttp_cases::CASES {
        let theirs = reference(case);
        let listed = apart(case);
        let ours = ours(case);
        let same = agree(case, &ours, &theirs);
        let ok = match listed {
            None => same,
            Some((expected, _)) => {
                !same
                    && match expected {
                        Refuses(why) => ours.end == End::Error && ours.why.as_deref() == Some(why),
                        Takes => ours.end != End::Error && ours.messages.iter().all(|m| m.head),
                        Frames(content) => {
                            ours.end == End::Clean
                                && ours.messages.len() == 1
                                && ours.messages[0].body.len() == content
                                && !ours.messages[0].complete
                        }
                    }
            }
        };
        if !ok {
            failures.push(format!(
                "{} :: {}\n  llhttp paused {}\n  listed {:?}\n  input  {:?}\n  llhttp {:?}\n  ours   {:?}",
                case.file,
                case.title,
                case.paused,
                listed,
                String::from_utf8_lossy(&with_host(case)),
                theirs,
                ours
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Every listed case is one of llhttp's.
#[test]
fn every_listed_case_is_an_llhttp_case() {
    for (file, title, _, _) in APART {
        assert!(
            llhttp_cases::CASES
                .iter()
                .any(|c| c.file == *file && c.title == *title),
            "{file} :: {title}"
        );
    }
}

//! HTTP/1 request framing (RFC 9112): where each request's head ends,
//! which method it names, what its body is, where the message ends, and
//! which requests a server must refuse.
//!
//! The specification is `rfc`, below: RFC 9112's framing written from the
//! RFC text as a recipient reads it, the same definitions as
//! `verification/http/lean/Http/Rfc9112.lean`, nothing taken from the code
//! under test. The RFC lets recipients differ in a few places (a bare LF,
//! a bare CR, obs-fold, whitespace lines, words split on any whitespace,
//! Transfer-Encoding over Content-Length, a repeated Content-Length, and
//! how many empty lines come before a request). `rfc::Choices` names each
//! one, and the checks run every combination of them.
//!
//! The property is the Lean theorem `request_agrees`
//! (`verification/http/lean/Http/Body.lean`), with `head_agrees` and
//! `request_accepted`: for every request the decoder accepts, every
//! recipient that follows RFC 9112 and accepts the same bytes finds the
//! same end of the head, the same method, the same body and the same end of
//! the message, so no request can be smuggled past a front end that
//! follows the RFC. The recipients that skip as many empty lines as the
//! server and take a repeated Content-Length must accept it: that is where
//! the refusals come from (both Content-Length and Transfer-Encoding,
//! differing lengths, a final coding that is not chunked, Transfer-Encoding
//! in HTTP/1.0). Each message of a pipeline is checked from where the one
//! before it ended. The decoder must also give the same messages however
//! its input is split, within its stated memory.

use fictionet::stdlib::codec::{Decode, Fail, Stream};
use fictionet::stdlib::protocols::http1::{
    Event, Limits, MAX_EMPTY_LINES, RequestError, RequestEvents, Requests,
};
use fictionet::stdlib::test_support::{chunks, decode_all, decode_chunks};

use crate::input::Input;
use crate::spec::{self, Spec, Why};

/// RFC 9112 message framing, as a recipient reads it. Each definition
/// cites the text it follows, as `Rfc9112.lean` does.
pub mod rfc {
    const SP: u8 = 0x20;
    const HTAB: u8 = 0x09;
    const CR: u8 = 0x0d;
    const LF: u8 = 0x0a;

    /// RFC 5234 appendix B.1: `DIGIT = %x30-39`.
    fn digit(b: u8) -> bool {
        (0x30..=0x39).contains(&b)
    }

    /// `ALPHA = %x41-5A / %x61-7A`.
    fn alpha(b: u8) -> bool {
        (0x41..=0x5a).contains(&b) || (0x61..=0x7a).contains(&b)
    }

    /// `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`, case-insensitive.
    fn hexdig(b: u8) -> bool {
        digit(b) || (0x41..=0x46).contains(&b) || (0x61..=0x66).contains(&b)
    }

    /// RFC 9110 section 5.6.2: `tchar = "!" / "#" / "$" / "%" / "&" / "'" /
    /// "*" / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA`.
    fn tchar(b: u8) -> bool {
        [
            0x21, 0x23, 0x24, 0x25, 0x26, 0x27, 0x2a, 0x2b, 0x2d, 0x2e, 0x5e, 0x5f, 0x60, 0x7c,
            0x7e,
        ]
        .contains(&b)
            || digit(b)
            || alpha(b)
    }

    /// `token = 1*tchar`.
    fn token(bs: &[u8]) -> bool {
        !bs.is_empty() && bs.iter().all(|&b| tchar(b))
    }

    /// RFC 9110 section 5.6.3: `OWS = *( SP / HTAB )`.
    fn ows(b: u8) -> bool {
        b == SP || b == HTAB
    }

    /// RFC 9112 section 3: SP, HTAB, VT, FF and bare CR may all separate
    /// the parts of a request line for a recipient that parses on
    /// whitespace.
    fn ws(b: u8) -> bool {
        b == SP || b == HTAB || b == 0x0b || b == 0x0c || b == CR
    }

    /// RFC 9110 section 5.5: a field value does not include leading or
    /// trailing whitespace.
    fn strip_ows(mut bs: &[u8]) -> &[u8] {
        while let [b, rest @ ..] = bs
            && ows(*b)
        {
            bs = rest;
        }
        while let [rest @ .., b] = bs
            && ows(*b)
        {
            bs = rest;
        }
        bs
    }

    /// Field names (RFC 9110 section 5.1) and transfer coding names (RFC
    /// 9112 section 7) are case-insensitive.
    fn ci(a: &[u8], b: &[u8]) -> bool {
        let lower = |b: u8| {
            if (0x41..=0x5a).contains(&b) {
                b + 0x20
            } else {
                b
            }
        };
        a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| lower(x) == lower(y))
    }

    /// RFC 9110 section 5.6.1: the elements of a comma-separated list, each
    /// without its optional whitespace. Empty elements stay, so that each
    /// rule says what it does with them.
    fn elements(bs: &[u8]) -> Vec<&[u8]> {
        bs.split(|&b| b == 0x2c).map(strip_ows).collect()
    }

    /// Digits without their leading zeros: two decimal or hexadecimal
    /// numbers of any length are equal when these are.
    fn significant(bs: &[u8]) -> &[u8] {
        let zeros = bs.iter().take_while(|&&b| b == 0x30).count();
        &bs[zeros..]
    }

    /// The value of digits in `radix`, or `u64::MAX` for one at least that
    /// large: a length no input here can hold.
    fn value(bs: &[u8], radix: u64) -> u64 {
        bs.iter().fold(0u64, |n, &b| {
            let d = match b {
                0x30..=0x39 => b - 0x30,
                0x41..=0x46 => b - 0x37,
                _ => b - 0x57,
            };
            n.saturating_mul(radix).saturating_add(u64::from(d))
        })
    }

    /// Each place where RFC 9112 or RFC 9110 lets a recipient choose
    /// (`Rfc9112.lean`, `Choices`).
    #[derive(Clone, Copy, Debug)]
    pub struct Choices {
        /// Section 2.2: "a recipient MAY recognize a single LF as a line
        /// terminator and ignore any preceding CR".
        pub lf_alone: bool,
        /// Section 2.2: a recipient of a bare CR "MUST consider that element
        /// to be invalid or replace each bare CR with SP". `true` replaces.
        pub bare_cr_as_sp: bool,
        /// Section 2.2: whitespace between the start line and the first
        /// field line: "MUST either reject the message as invalid or
        /// consume each whitespace-preceded line". `true` consumes.
        pub consume_ws_lines: bool,
        /// Section 5.2: an obs-fold is rejected or replaced with SP. `true`
        /// replaces.
        pub unfold: bool,
        /// Section 2.2: "SHOULD ignore at least one empty line (CRLF)
        /// received prior to the request-line". The number ignored.
        pub empty_lines: usize,
        /// Section 3: "recipients MAY instead parse on whitespace-delimited
        /// word boundaries".
        pub words_any_ws: bool,
        /// Sections 6.1 and 6.3 item 3: with both Transfer-Encoding and
        /// Content-Length, a server "MAY reject" the request, or "the
        /// Transfer-Encoding overrides the Content-Length". `true`
        /// overrides.
        pub te_overrides_cl: bool,
        /// RFC 9110 section 8.6: a Content-Length list of one value repeated
        /// is rejected or replaced with the one value. `true` replaces.
        pub cl_list: bool,
    }

    impl Choices {
        /// Every combination: each tolerance on and off, and from zero to
        /// one more empty line than `most_empty`. A recipient that skips
        /// more reads any request the server accepts as one that skips
        /// `most_empty + 1`, since the server skips at most `most_empty`.
        pub fn all(most_empty: usize) -> impl Iterator<Item = Choices> {
            (0..128u32).flat_map(move |bits| {
                (0..=most_empty + 1).map(move |empty_lines| Choices {
                    lf_alone: bits & 1 != 0,
                    bare_cr_as_sp: bits & 2 != 0,
                    consume_ws_lines: bits & 4 != 0,
                    unfold: bits & 8 != 0,
                    words_any_ws: bits & 16 != 0,
                    te_overrides_cl: bits & 32 != 0,
                    cl_list: bits & 64 != 0,
                    empty_lines,
                })
            })
        }
    }

    /// Section 2.2: the next line, its content and what follows its LF, or
    /// `None` if there is no LF yet or the line is invalid under `c`. A
    /// line ends at LF with CR before it, or at a bare LF when
    /// `c.lf_alone`. A CR left in the content is a bare CR.
    fn line(c: Choices, bs: &[u8]) -> Option<(Vec<u8>, &[u8])> {
        let i = bs.iter().position(|&b| b == LF)?;
        let (raw, rest) = (&bs[..i], &bs[i + 1..]);
        let content = match raw.split_last() {
            Some((&CR, before)) => before,
            _ if c.lf_alone => raw,
            _ => return None,
        };
        if content.contains(&CR) {
            if !c.bare_cr_as_sp {
                return None;
            }
            let replaced = content.iter().map(|&b| if b == CR { SP } else { b });
            return Some((replaced.collect(), rest));
        }
        Some((content.to_vec(), rest))
    }

    /// Section 2.1, `*( field-line CRLF ) CRLF`: the field lines of a head
    /// after its start line, and the bytes after the empty line that ends
    /// it. A line that starts with whitespace right after the start line is
    /// consumed or refused (section 2.2); one after a field line is an
    /// obs-fold, unfolded into the line before it or refused (section 5.2).
    fn field_lines(c: Choices, mut bs: &[u8]) -> Option<(Vec<Vec<u8>>, &[u8])> {
        let mut lines: Vec<Vec<u8>> = Vec::new();
        loop {
            let (l, rest) = line(c, bs)?;
            bs = rest;
            if l.is_empty() {
                return Some((lines, rest));
            }
            if !ows(l[0]) {
                lines.push(l);
                continue;
            }
            match lines.last_mut() {
                None if c.consume_ws_lines => {}
                Some(prev) if c.unfold => {
                    prev.push(SP);
                    prev.extend(l.iter().copied().skip_while(|&b| ows(b)));
                }
                _ => return None,
            }
        }
    }

    /// Section 5.1: `field-line = field-name ":" OWS field-value OWS`, the
    /// name a token with no whitespace before the colon.
    fn field(l: &[u8]) -> Option<(&[u8], &[u8])> {
        let i = l.iter().position(|&b| b == 0x3a)?;
        let name = &l[..i];
        token(name).then(|| (name, strip_ows(&l[i + 1..])))
    }

    /// Section 2.3: `HTTP-version = HTTP-name "/" DIGIT "." DIGIT`, with
    /// `HTTP-name = %s"HTTP"`. The minor version of an HTTP/1.x request.
    fn version(bs: &[u8]) -> Option<u8> {
        match bs {
            [b'H', b'T', b'T', b'P', b'/', b'1', b'.', d] if digit(*d) => Some(d - 0x30),
            _ => None,
        }
    }

    /// Section 3: `request-line = method SP request-target SP
    /// HTTP-version`, `method = token`, a target with no whitespace in it.
    /// The parts are split at single spaces, or at runs of whitespace for
    /// `c.words_any_ws`.
    fn request_line(c: Choices, l: &[u8]) -> Option<(Vec<u8>, u8)> {
        let parts: Vec<&[u8]> = if c.words_any_ws {
            l.split(|&b| ws(b)).filter(|p| !p.is_empty()).collect()
        } else {
            l.split(|&b| b == SP).collect()
        };
        let [m, t, v] = parts[..] else {
            return None;
        };
        if !token(m) || t.is_empty() || t.iter().any(|&b| ws(b)) {
            return None;
        }
        version(v).map(|minor| (m.to_vec(), minor))
    }

    type Fields<'a> = [(&'a [u8], &'a [u8])];

    /// The values of the fields named `name`, in order (RFC 9110 section
    /// 5.3 combines them into one list in this order).
    fn values<'a>(fs: &Fields<'a>, name: &[u8]) -> Vec<&'a [u8]> {
        fs.iter()
            .filter(|(n, _)| ci(n, name))
            .map(|(_, v)| *v)
            .collect()
    }

    /// Section 6.1: `Transfer-Encoding = #transfer-coding`, with
    /// `transfer-coding = token *( OWS ";" OWS transfer-parameter )`. The
    /// coding names in order, empty list elements ignored (RFC 9110 section
    /// 5.6.1), each name without its parameters.
    fn codings<'a>(fs: &Fields<'a>) -> Vec<&'a [u8]> {
        values(fs, b"transfer-encoding")
            .into_iter()
            .flat_map(elements)
            .filter(|e| !e.is_empty())
            .map(|e| {
                let name = e.split(|&b| b == 0x3b).next().unwrap_or_default();
                strip_ows(name)
            })
            .collect()
    }

    /// RFC 9110 section 8.6: `Content-Length = 1*DIGIT`. The length, or
    /// `None` for an invalid value: an element that is not `1*DIGIT`,
    /// elements that differ, or a list at all when `c.cl_list` is off.
    fn content_length(c: Choices, fs: &Fields<'_>) -> Option<u64> {
        let es: Vec<&[u8]> = values(fs, b"content-length")
            .into_iter()
            .flat_map(elements)
            .collect();
        let first = *es.first()?;
        if !es
            .iter()
            .all(|e| !e.is_empty() && e.iter().all(|&b| digit(b)))
        {
            return None;
        }
        if es.len() > 1 && !c.cl_list {
            return None;
        }
        es.iter()
            .all(|e| significant(e) == significant(first))
            .then(|| value(first, 10))
    }

    /// How a request's body is framed (section 6.3).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Framing {
        Empty,
        Length(u64),
        Chunked,
    }

    /// Section 6.3 for a request of minor version `minor`; `None` where the
    /// RFC has the server refuse it.
    ///
    /// * Item 3: both fields: refuse, or Transfer-Encoding overrides.
    /// * Section 6.1: Transfer-Encoding in HTTP/1.0: "MUST treat the
    ///   message as if the framing is faulty".
    /// * Item 4: a request whose final coding is not chunked: "the server
    ///   MUST respond with the 400 (Bad Request) status code".
    /// * Item 5: an invalid Content-Length: "MUST respond with a 400".
    /// * Item 6: a valid Content-Length is the body's length.
    /// * Item 7: otherwise the body length is zero.
    fn request_framing(c: Choices, minor: u8, fs: &Fields<'_>) -> Option<Framing> {
        let te = !values(fs, b"transfer-encoding").is_empty();
        let cl = !values(fs, b"content-length").is_empty();
        if te {
            if (cl && !c.te_overrides_cl) || minor == 0 {
                return None;
            }
            let last = *codings(fs).last()?;
            ci(last, b"chunked").then_some(Framing::Chunked)
        } else if cl {
            content_length(c, fs).map(Framing::Length)
        } else {
            Some(Framing::Empty)
        }
    }

    /// Section 7.1.1: `chunk-size [ chunk-ext ]`, the extension ignored
    /// ("MUST ignore unrecognized chunk extensions"), and nothing else.
    fn chunk_size(l: &[u8]) -> Option<u64> {
        let digits = l.iter().take_while(|&&b| hexdig(b)).count();
        let ext = &l[digits..];
        let ext = &ext[ext.iter().take_while(|&&b| ows(b)).count()..];
        if digits == 0 || !(ext.is_empty() || ext[0] == 0x3b) {
            return None;
        }
        Some(if significant(&l[..digits]).len() > 16 {
            u64::MAX
        } else {
            value(&l[..digits], 16)
        })
    }

    /// Section 7.1.2, `trailer-section = *( field-line CRLF )`, then the
    /// CRLF that ends the body: the bytes after it. Each trailer must be a
    /// field line; its content is discarded.
    fn trailers(c: Choices, mut bs: &[u8]) -> Option<&[u8]> {
        loop {
            let (l, rest) = line(c, bs)?;
            if l.is_empty() {
                return Some(rest);
            }
            field(&l)?;
            bs = rest;
        }
    }

    /// Section 7.1: `chunked-body = *chunk last-chunk trailer-section
    /// CRLF`, `chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF`. The
    /// data in order, and the bytes after the body.
    fn chunked(c: Choices, mut bs: &[u8]) -> Option<(Vec<u8>, &[u8])> {
        let mut data = Vec::new();
        loop {
            let (l, rest) = line(c, bs)?;
            let size = chunk_size(&l)?;
            if size == 0 {
                return trailers(c, rest).map(|after| (data, after));
            }
            let n = usize::try_from(size).ok().filter(|&n| n <= rest.len())?;
            let (end, after) = line(c, &rest[n..])?;
            if !end.is_empty() {
                return None;
            }
            data.extend_from_slice(&rest[..n]);
            bs = after;
        }
    }

    /// The body of a request framed by `f`, and the bytes after it.
    fn body(c: Choices, f: Framing, bs: &[u8]) -> Option<(Vec<u8>, &[u8])> {
        match f {
            Framing::Empty => Some((Vec::new(), bs)),
            Framing::Length(n) => {
                let n = usize::try_from(n).ok().filter(|&n| n <= bs.len())?;
                Some((bs[..n].to_vec(), &bs[n..]))
            }
            Framing::Chunked => chunked(c, bs),
        }
    }

    /// A request head as a recipient finds it.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Head {
        /// Where the head ends, empty lines before it included.
        pub end: usize,
        pub method: Vec<u8>,
        pub framing: Framing,
    }

    /// The request head at the start of `bs`, read as `c` reads it, or
    /// `None` if `c` refuses it or it is not all there.
    pub fn request_head(c: Choices, bs: &[u8]) -> Option<Head> {
        let mut start = bs;
        for _ in 0..c.empty_lines {
            match line(c, start) {
                Some((l, rest)) if l.is_empty() => start = rest,
                _ => break,
            }
        }
        let (first, after_first) = line(c, start)?;
        let (method, minor) = request_line(c, &first)?;
        let (lines, after_head) = field_lines(c, after_first)?;
        let fields: Vec<(&[u8], &[u8])> = lines.iter().map(|l| field(l)).collect::<Option<_>>()?;
        let framing = request_framing(c, minor, &fields)?;
        Some(Head {
            end: bs.len() - after_head.len(),
            method,
            framing,
        })
    }

    /// A whole request as a recipient finds it.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Request {
        pub head: Head,
        pub body: Vec<u8>,
        /// Where the message ends.
        pub end: usize,
    }

    /// The request at the start of `bs`, read as `c` reads it.
    pub fn request(c: Choices, bs: &[u8]) -> Option<Request> {
        let head = request_head(c, bs)?;
        let (body, rest) = body(c, head.framing, &bs[head.end..])?;
        Some(Request {
            head,
            body,
            end: bs.len() - rest.len(),
        })
    }
}

/// The limits of the existing fuzz targets (`fuzz/src/http1.rs`): small
/// enough that random input reaches every one.
fn limits() -> Limits {
    Limits {
        start_line: 256,
        header_line: 256,
        headers: 16,
        head: 2048,
        body_chunk: 31,
        body: 1024,
        message: 4096,
    }
}

/// What the decoder made of one request: where it started (the end of the
/// one before), where its head ended, its method, its body, and where it
/// ended, if it did.
struct Seen {
    start: usize,
    head_start: usize,
    head_end: usize,
    method: Vec<u8>,
    body: Vec<u8>,
    end: Option<usize>,
}

/// The requests `RequestEvents` reads from `input`, given all of it and
/// then its end, with the offsets of their events.
fn events(input: &[u8]) -> Result<Vec<Seen>, Why> {
    let mut stream = Stream::new(RequestEvents::with_limits(limits()));
    let mut seen: Vec<Seen> = Vec::new();
    let mut start = 0;
    let mut rest = input;
    // A head and a body event each take at least a byte, and a done
    // follows a head: at most three events for each byte.
    let mut most = 3 * input.len();
    // Each round takes at least one byte, or ends the input.
    for _ in 0..=input.len() {
        let n = stream.push(rest);
        rest = &rest[n..];
        if rest.is_empty() {
            stream.end();
        }
        while let Some(next) = stream.next_span() {
            let Some(left) = most.checked_sub(1) else {
                fail!("at most three events a byte");
            };
            most = left;
            let Ok((event, span)) = next else {
                return Ok(seen);
            };
            let at = usize::try_from(span.end).map_err(|_| why!("an offset within the input"))?;
            match event {
                Event::Head(head) => seen.push(Seen {
                    start,
                    head_start: usize::try_from(span.start)
                        .map_err(|_| why!("an offset within the input"))?,
                    head_end: at,
                    method: head.method().as_bytes().to_vec(),
                    body: Vec::new(),
                    end: None,
                }),
                Event::Body(bytes) => {
                    let Some(current) = seen.last_mut() else {
                        fail!("a body after a head");
                    };
                    current.body.extend_from_slice(&bytes);
                }
                Event::Done => {
                    let Some(current) = seen.last_mut() else {
                        fail!("a done after a head");
                    };
                    current.end = Some(at);
                    start = at;
                }
            }
        }
        if rest.is_empty() || stream.is_done() || n == 0 {
            break;
        }
    }
    Ok(seen)
}

/// The whole requests `Requests` reads from `input`: where each started,
/// its method, its body, and where it ended.
fn whole(input: &[u8]) -> Result<Vec<Seen>, Why> {
    let mut stream = Stream::new(Requests::with_limits(limits()));
    let mut seen: Vec<Seen> = Vec::new();
    let mut start = 0;
    let mut rest = input;
    // Each request takes at least a byte.
    let mut most = input.len();
    for _ in 0..=input.len() {
        let n = stream.push(rest);
        rest = &rest[n..];
        if rest.is_empty() {
            stream.end();
        }
        while let Some(next) = stream.next_span() {
            let Some(left) = most.checked_sub(1) else {
                fail!("at most one request a byte");
            };
            most = left;
            let Ok((request, span)) = next else {
                return Ok(seen);
            };
            let at = usize::try_from(span.end).map_err(|_| why!("an offset within the input"))?;
            seen.push(Seen {
                start,
                head_start: usize::try_from(span.start)
                    .map_err(|_| why!("an offset within the input"))?,
                head_end: 0,
                method: request.head.method().as_bytes().to_vec(),
                body: request.body,
                end: Some(at),
            });
            start = at;
        }
        if rest.is_empty() || stream.is_done() || n == 0 {
            break;
        }
    }
    Ok(seen)
}

/// Whether a recipient may refuse a request the server accepts
/// (`request_agrees`): only one that skips fewer empty lines than the
/// server may, or one that refuses a repeated Content-Length.
fn may_refuse(c: rfc::Choices) -> bool {
    c.empty_lines < MAX_EMPTY_LINES || !c.cl_list
}

/// `head_agrees`: the head the decoder read, as every recipient reads it.
fn check_head(input: &[u8], seen: &Seen) -> Result<(), Why> {
    let bytes = &input[seen.start..];
    for c in rfc::Choices::all(MAX_EMPTY_LINES) {
        let Some(head) = rfc::request_head(c, bytes) else {
            // mutant: src/stdlib/protocols/http1.rs:check_framing_fields `if transfer && length {` -> `if false {`
            // input: seed-13
            ensure!(
                may_refuse(c),
                "a recipient refuses a request head the decoder accepted: {c:?}"
            );
            continue;
        };
        // mutant: src/stdlib/protocols/http1.rs:head `return Ok(Some(self.scanned));` -> `return Ok(Some(self.scanned - 1));`
        // input: seed-14
        ensure_eq!(
            seen.start + head.end,
            seen.head_end,
            "where the head ends, for {c:?}"
        );
        // mutant: src/stdlib/protocols/http1.rs:request_line `Span::at(0, method.len()),` -> `Span::at(0, method.len() - 1),`
        // input: seed-14
        ensure_eq!(head.method, seen.method, "the method, for {c:?}");
    }
    Ok(())
}

/// `request_agrees` and `request_accepted`: the request the decoder read,
/// as every recipient reads it.
fn check_request(input: &[u8], seen: &Seen, end: usize) -> Result<(), Why> {
    let bytes = &input[seen.start..];
    for c in rfc::Choices::all(MAX_EMPTY_LINES) {
        let Some(request) = rfc::request(c, bytes) else {
            // mutant: src/stdlib/protocols/http1.rs:chunk_size `number(b, 16, Error::ChunkSize)` -> `number(trim(b), 16, Error::ChunkSize)`
            // input: seed-15
            ensure!(
                may_refuse(c),
                "a recipient refuses a request the decoder accepted: {c:?}"
            );
            continue;
        };
        // mutant: src/stdlib/protocols/http1.rs:begin `Framing::Length(n) => State::Length(n),` -> `Framing::Length(n) => State::Length(n + 1),`
        // input: seed-14
        ensure_eq!(request.body, seen.body, "the body, for {c:?}");
        // mutant: src/stdlib/protocols/http1.rs:body `self.state = State::Boundary;` -> `self.state = State::Boundary; return Ok(Some(Step::Item(BorrowedEvent::Done, 1)));`
        // input: seed-14
        ensure_eq!(
            seen.start + request.end,
            end,
            "where the message ends, for {c:?}"
        );
    }
    Ok(())
}

/// The same for a whole request from `Requests`: `request_agrees` and
/// `request_accepted` for its body and its end.
fn check_whole(input: &[u8], seen: &Seen, end: usize) -> Result<(), Why> {
    let bytes = &input[seen.start..];
    for c in rfc::Choices::all(MAX_EMPTY_LINES) {
        let Some(request) = rfc::request(c, bytes) else {
            // mutant: src/stdlib/protocols/http1.rs:check_framing_fields `if transfer && length {` -> `if false {`
            // input: seed-4
            // mutant: src/stdlib/protocols/http1.rs:content_length `if length.is_some_and(|old| old != n) {` -> `if false {`
            // input: seed-5
            // mutant: src/stdlib/protocols/http1.rs:transfer_encoding `result.chunked = value.eq_ignore_ascii_case(b"chunked");` -> `result.chunked = true;`
            // input: seed-6
            // mutant: src/stdlib/protocols/http1.rs:transfer_encoding `if version == Version::Http10 {` -> `if false {`
            // input: seed-7
            // mutant: src/stdlib/protocols/http1.rs:scan_request `if self.empty_lines >= MAX_EMPTY_LINES {` -> `if self.empty_lines > MAX_EMPTY_LINES {`
            // input: seed-8
            // mutant: src/stdlib/protocols/http1.rs:chunk_size `number(b, 16, Error::ChunkSize)` -> `number(trim(b), 16, Error::ChunkSize)`
            // input: seed-9
            ensure!(
                may_refuse(c),
                "a recipient refuses a whole request the decoder accepted: {c:?}"
            );
            continue;
        };
        // mutant: src/stdlib/protocols/http1.rs:begin `Framing::Length(n) => State::Length(n),` -> `Framing::Length(n) => State::Length(n + 1),`
        // input: seed-2
        ensure_eq!(request.body, seen.body, "the whole body, for {c:?}");
        // mutant: src/stdlib/protocols/http1.rs:Message::decode `return Ok(Step::Item((head, body), used));` -> `return Ok(Step::Item((head, body), used + 1));`
        // input: seed-1
        ensure_eq!(
            seen.start + request.end,
            end,
            "where the whole message ends, for {c:?}"
        );
    }
    Ok(())
}

/// Inputs that reach every check, in the raw form (a first byte with its
/// low bit clear, three split sizes, then the bytes themselves), and two
/// in the generated form.
pub fn seeds() -> Vec<Vec<u8>> {
    let raw = |text: &[u8]| {
        let mut s = vec![0, 0, 6, 63];
        s.extend_from_slice(text);
        s
    };
    let body = |n: usize| -> Vec<u8> { (0..n).map(|i| b'a' + (i % 26) as u8).collect() };
    vec![
        // 0: nothing.
        Vec::new(),
        // 1: a pipeline of bodiless requests, two empty lines before the second.
        raw(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n\r\n\r\nGET /b HTTP/1.1\r\nHost: a\r\nX: y\r\n\r\n"),
        // 2: a Content-Length body longer than a body event, then a request.
        raw(b"POST /p HTTP/1.1\r\nHost: a\r\nContent-Length: 40\r\n\r\n0123456789abcdefghijklmnopqrstuvwxyzABCDGET / HTTP/1.1\r\nHost: a\r\n\r\n"),
        // 3: a chunked body, then a request.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\nA\r\n0123456789\r\n0\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n"),
        // 4: both Content-Length and Transfer-Encoding: refused.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
        // 5: two different lengths: refused.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3, 4\r\n\r\nabcd"),
        // 6: a final coding that is not chunked: refused.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip\r\n\r\n0\r\n\r\n"),
        // 7: Transfer-Encoding in HTTP/1.0: refused.
        raw(b"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
        // 8: nine empty lines before a request: more than the server skips.
        raw(b"\r\n\r\n\r\n\r\n\r\n\r\n\r\n\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n"),
        // 9: a chunk size with a space before it, which no recipient reads.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n 5\r\nhello\r\n0\r\n\r\n"),
        // 10: a repeated equal Content-Length, an obs-fold, a bare LF.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\nhiGET / HTTP/1.1\r\nHost: a\r\nX: y\r\n z\r\n\r\nGET / HTTP/1.1\nHost: a\n\n"),
        // 11 and 12: generated pipelines.
        vec![1, 0, 1, 2, 3, 0, 0, 1, 4, 5, 0, 7, 9, 0, 1, 2, 3, 4, 5, 6, 7],
        (0..200u8).map(|i| i.wrapping_mul(37) ^ 1).collect(),
        // 13: both Content-Length and Transfer-Encoding, the body not sent.
        raw(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n"),
        // 14: a body longer than `Requests` takes, then a request.
        raw(&[
            &b"PUT /big HTTP/1.1\r\nHost: a\r\nContent-Length: 1100\r\n\r\n"[..],
            &body(1100),
            b"GET / HTTP/1.1\r\nHost: a\r\n\r\n",
        ]
        .concat()),
        // 15: the same in one chunk, with a space before its size.
        raw(&[
            &b"PUT / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n 44c\r\n"[..],
            &body(1100),
            b"\r\n0\r\n\r\n",
        ]
        .concat()),
    ]
}

/// Every check, on the stream so far: each request either decoder reads,
/// as every recipient reads it, and the same requests however the stream
/// is split.
fn check_stream(bytes: &[u8], sizes: &[usize]) -> Result<(), Why> {
    // Every request either decoder reads, as every recipient reads it.
    let whole = whole(bytes)?;
    for seen in &whole {
        let Some(end) = seen.end else {
            fail!("a whole request ends");
        };
        check_whole(bytes, seen, end)?;
    }
    let events = events(bytes)?;
    for seen in &events {
        check_head(bytes, seen)?;
        if let Some(end) = seen.end {
            check_request(bytes, seen, end)?;
        }
    }
    check_complete(&events, &whole)?;

    // The same requests however the input is split, within the stated
    // memory. `RequestEvents`: "Capacity is the larger of the head limit,
    // body block size, and 130 bytes"; `Requests` keeps the whole message,
    // and one byte past it, in the buffer. A refused head's
    // `received_body_bytes` is the one part that may differ: "This
    // snapshot can differ with input chunking."
    let l = limits();
    let snapshot = |(events, failure): Outcome<RequestEvents>| {
        let failure = failure.map(|f| match f {
            Fail::Protocol(RequestError::Rejected(mut r)) => {
                r.received_body_bytes = 0;
                Fail::Protocol(RequestError::Rejected(r))
            }
            other => other,
        });
        (events, failure)
    };
    same_split(
        || RequestEvents::with_limits(l),
        bytes,
        sizes,
        l.head.max(l.body_chunk).max(130),
        snapshot,
    )?;
    same_split(
        || Requests::with_limits(l),
        bytes,
        sizes,
        l.message + 1,
        |outcome| outcome,
    )
}

/// What a decoder gives for a whole input: its items, and how it stopped.
type Outcome<D> = (Vec<<D as Decode>::Item>, Option<Fail<<D as Decode>::Error>>);

/// A decoder gives the same items, `normal` aside, however its input is
/// split, holds nothing outside its input buffer (`RequestEvents`: "No
/// input bytes are held outside the driver's buffer"; `Requests`: "The
/// decoder holds only scan positions"), and its buffer stays within twice
/// its limit (`Buffer::most_allocated`), the limit being `capacity`.
fn same_split<D: Decode>(
    make: impl Fn() -> D,
    bytes: &[u8],
    sizes: &[usize],
    capacity: usize,
    normal: impl Fn(Outcome<D>) -> Outcome<D>,
) -> Result<(), Why>
where
    D::Item: PartialEq + std::fmt::Debug,
    D::Error: Clone + PartialEq + std::fmt::Debug,
{
    let mut broke = None;
    let split = decode_chunks(&mut Stream::new(make()), chunks(bytes, sizes), |s| {
        if broke.is_none() {
            broke = held(s.held(), s.allocated(), capacity).err();
        }
    });
    if let Some(why) = broke {
        return Err(why);
    }
    // mutant: src/stdlib/protocols/http1.rs:chunk_framing `let Some(second) = input.get(1) else {` -> `let Some(second) = input.get(1) else { return Err(error);`
    // input: seed-3
    ensure_eq!(
        normal(split),
        normal(decode_all(make, bytes)),
        "the same items however the input is split"
    );
    Ok(())
}

/// What a decoder holds between pushes: nothing outside its buffer, and a
/// buffer within twice its limit.
fn held(held: usize, allocated: usize, capacity: usize) -> Result<(), Why> {
    // mutant: src/stdlib/codec/mod.rs:held `0` -> `1`
    // input: seed-1
    ensure_eq!(held, 0, "nothing held outside the buffer");
    // mutant: src/stdlib/codec/buffer.rs:size `.min(self.limit.saturating_mul(2))` -> `.min(self.limit.saturating_mul(2)).max(self.limit * 3)`
    // input: seed-1
    ensure!(
        allocated <= 2 * capacity,
        "the buffer within twice its limit"
    );
    Ok(())
}

/// `Requests` gives each message `RequestEvents` completes, with the same
/// body and end, until one passes its documented limits: `Limits::body`
/// body bytes, or `Limits::message` bytes on the wire.
fn check_complete(events: &[Seen], whole: &[Seen]) -> Result<(), Why> {
    let l = limits();
    let mut whole = whole.iter();
    for seen in events {
        let Some(end) = seen.end else {
            break;
        };
        if whole.next().is_none() {
            // mutant: src/stdlib/protocols/http1.rs:Message::decode `self.head_bytes = Some(n);` -> `self.head_bytes = Some(n.saturating_sub(2));`
            // input: seed-1
            // mutant: src/stdlib/protocols/http1.rs:collect_body `body.extend_from_slice(data);` -> `body.extend_from_slice(&data[1..]);`
            // input: seed-2
            // mutant: src/stdlib/protocols/http1.rs:Message::decode `let window = &input[..input.len().min(self.wire_limit)];` -> `let window = &input[..input.len().min(64)];`
            // input: seed-2
            ensure!(
                seen.body.len() > l.body || end - seen.head_start > l.message,
                "a whole request for each message within the limits"
            );
            break;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// The specification as a transition system

/// What the environment does next: how the stream is split, then the
/// stream's bytes, a request or a run of any bytes at a time.
#[derive(Clone, Debug)]
pub enum Choice {
    /// The sizes the stream is pushed in, for the split checks, and how
    /// many requests the generated form builds before its trailing bytes;
    /// `None` for the raw form, whose bytes come in one run.
    Sizes {
        sizes: [usize; 3],
        requests: Option<usize>,
    },
    /// Bytes added to the stream.
    Bytes(Vec<u8>),
}

/// The stream so far, and how it is split.
pub struct State {
    sizes: Option<[usize; 3]>,
    /// The generated form's requests still to come, then up to 64 bytes
    /// of anything after them; `None` for the raw form, which is one run.
    /// Each request is most likely well formed, with a chance of each of
    /// the faults the RFC's framing rules are about.
    left: Option<usize>,
    bytes: Vec<u8>,
    done: bool,
    steps: usize,
    verdict: Result<(), Why>,
}

/// The longest stream the checks read.
const MOST: usize = 8192;

/// HTTP/1.1 request framing (RFC 9112).
pub struct Framing;

impl Spec for Framing {
    type State = State;
    type Choice = Choice;
    /// The decoders start afresh on the stream in every check, so the
    /// stream and its split are the whole state.
    type Key = (Option<[usize; 3]>, Vec<u8>, Result<(), Why>);

    fn start(&self) -> State {
        State {
            sizes: None,
            left: None,
            bytes: Vec::new(),
            done: false,
            steps: 0,
            verdict: Ok(()),
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.sizes.is_none() {
            for sizes in [[1, 6, 64], [64, 64, 64]] {
                out.push(Choice::Sizes {
                    sizes,
                    requests: Some(3),
                });
            }
            return;
        }
        // The stream is the key, so its length bounds what the explorer
        // tries: every piece is at least 16 bytes, so at most four go in.
        if state.bytes.len() >= 64 {
            return;
        }
        for bytes in [
            &b"GET / HTTP/1.1\r\nHost: a\r\n\r\n"[..],
            b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabc",
            b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n",
            b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n",
            b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 2, 3\r\n\r\n",
            b"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n",
            b"\r\n\r\nGET / HTTP/1.1\nHost: a\n\n",
            b"5\r\nhello\r\n0\r\n\r\n",
        ] {
            out.push(Choice::Bytes(bytes.to_vec()));
        }
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if state.done {
            return None;
        }
        if state.sizes.is_none() {
            // The form and the sizes read zeros from an input that has
            // ended.
            let generated = input.bool();
            let sizes = [
                1 + usize::from(input.u8() % 64),
                1 + usize::from(input.u8() % 64),
                1 + usize::from(input.u8() % 64),
            ];
            let requests = generated.then(|| 1 + input.below(4));
            return Some(Choice::Sizes { sizes, requests });
        }
        Some(Choice::Bytes(match state.left {
            None => input.rest().to_vec(),
            Some(0) => input.bytes(64).to_vec(),
            Some(_) => {
                let mut out = Vec::new();
                request(input, &mut out);
                out
            }
        }))
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.steps += 1;
        match choice {
            Choice::Sizes { sizes, requests } => {
                state.sizes = Some(sizes);
                state.left = requests;
                state.verdict = Ok(());
                return;
            }
            Choice::Bytes(bytes) => {
                state.bytes.extend_from_slice(&bytes);
                state.bytes.truncate(MOST);
                state.left = match state.left {
                    None | Some(0) => {
                        state.done = true;
                        state.left
                    }
                    Some(n) => Some(n - 1),
                };
            }
        }
        let sizes = state.sizes.unwrap_or([1, 1, 1]);
        state.verdict = check_stream(&state.bytes, &sizes);
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        state.verdict.clone()
    }

    fn key(&self, state: &State) -> Self::Key {
        (state.sizes, state.bytes.clone(), state.verdict.clone())
    }

    /// Every choice is the environment acting, so each moves the
    /// explorer's clock: a cycle of choices is the environment repeating
    /// itself, not the code spinning. The count is not in the key.
    fn clock(&self, state: &State) -> u64 {
        state.steps as u64
    }
}

pub fn run(data: &[u8]) {
    spec::run(&Framing, data);
}

/// `n` in decimal, with no formatting machinery.
fn decimal(n: usize) -> Vec<u8> {
    in_base(n, 10, b"0123456789")
}

/// `n` in hexadecimal, in the digits given.
fn hex(n: usize, digits: &[u8; 16]) -> Vec<u8> {
    in_base(n, 16, digits)
}

fn in_base(mut n: usize, base: usize, digits: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        out.push(digits[n % base]);
        n /= base;
        if n == 0 {
            break;
        }
    }
    out.reverse();
    out
}

/// One in sixteen: whether to put a fault here.
fn fault(input: &mut Input) -> bool {
    input.u8() < 16
}

fn pick<'a>(input: &mut Input, options: &[&'a [u8]]) -> &'a [u8] {
    if fault(input) {
        options[input.below(options.len())]
    } else {
        options[0]
    }
}

fn request(input: &mut Input, out: &mut Vec<u8>) {
    let eol = |input: &mut Input| pick(input, &[b"\r\n", b"\n", b"\r", b"\r\r\n", b" \r\n"]);
    if fault(input) {
        let n = input.below(11);
        out.extend(std::iter::repeat_n(b"\r\n".as_slice(), n).flatten());
    }
    out.extend_from_slice(pick(
        input,
        &[
            b"POST", b"GET", b"HEAD", b"OPTIONS", b"CONNECT", b"G@T", b"get", b"",
        ],
    ));
    let sep = pick(input, &[b" ", b"  ", b"\t", b"\x0b"]);
    out.extend_from_slice(sep);
    out.extend_from_slice(pick(
        input,
        &[
            b"/",
            b"/a?b=c",
            b"*",
            b"http://h/x",
            b"h:80",
            b"/a b",
            b"/\x7f",
            b"",
        ],
    ));
    out.extend_from_slice(sep);
    let version = pick(
        input,
        &[
            b"HTTP/1.1",
            b"HTTP/1.0",
            b"HTTP/1.2",
            b"HTTP/2.0",
            b"http/1.1",
        ],
    );
    out.extend_from_slice(version);
    out.extend_from_slice(eol(input));
    if !fault(input) {
        out.extend_from_slice(b"Host: h");
        out.extend_from_slice(eol(input));
    }
    let extras = input.below(3);
    for _ in 0..extras {
        out.extend_from_slice(pick(
            input,
            &[
                b"X-A: b",
                b" folded",
                b"\tfolded",
                b"Bad Name: x",
                b"NoColon",
                b"X: \x01",
                b"Connection: close",
                b"Connection: keep-alive",
                b"X :y",
                b"Host: h",
            ],
        ));
        out.extend_from_slice(eol(input));
    }
    let body = input.bytes(48).to_vec();
    let len = body.len();
    let header = |name: &str, value: Vec<u8>, out: &mut Vec<u8>, input: &mut Input| {
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(pick(input, &[b": ", b":", b" : ", b":\t"]));
        out.extend_from_slice(&value);
        out.extend_from_slice(eol(input));
    };
    let framing = if input.bool() {
        input.below(3)
    } else {
        input.below(14)
    };
    let chunked = matches!(framing, 2 | 3 | 6 | 7 | 8 | 9 | 10);
    match framing {
        1 => header("Content-Length", decimal(len), out, input),
        2 => header("Transfer-Encoding", b"chunked".to_vec(), out, input),
        3 => {
            header("Content-Length", decimal(len), out, input);
            header("Transfer-Encoding", b"chunked".to_vec(), out, input);
        }
        4 => {
            header("Content-Length", decimal(len), out, input);
            header(
                "content-length",
                [&b"0"[..], &decimal(len)].concat(),
                out,
                input,
            );
        }
        5 => header(
            "Content-Length",
            [decimal(len), b", ".to_vec(), decimal(len + 1)].concat(),
            out,
            input,
        ),
        6 => header("Transfer-Encoding", b"gzip".to_vec(), out, input),
        7 => header("Transfer-Encoding", b"gzip, chunked".to_vec(), out, input),
        8 => header("Transfer-Encoding", b"chunked, gzip".to_vec(), out, input),
        9 => {
            header("Transfer-Encoding", b"chunked".to_vec(), out, input);
            header("Transfer-Encoding", b"chunked".to_vec(), out, input);
        }
        10 => header("TRANSFER-ENCODING", b"Chunked;q=1, ".to_vec(), out, input),
        11 => header("Content-Length", b"-1".to_vec(), out, input),
        12 => header(
            "Content-Length",
            [decimal(len), b",".to_vec(), decimal(len)].concat(),
            out,
            input,
        ),
        13 => header("Content-Length", decimal(len + 3), out, input),
        _ => {}
    }
    out.extend_from_slice(eol(input));
    if !chunked {
        if framing != 0 {
            out.extend_from_slice(&body);
        }
        return;
    }
    let mut rest = &body[..];
    for _ in 0..8 {
        if rest.is_empty() {
            break;
        }
        let n = (1 + input.below(16)).min(rest.len());
        let size = pick(input, &[b"x", b"X", b"0x", b" x", b"x ;a=b", b"x;", b"+x"]);
        for &b in size {
            if b == b'x' {
                out.extend_from_slice(&hex(n, b"0123456789abcdef"));
            } else if b == b'X' {
                out.extend_from_slice(&hex(n, b"0123456789ABCDEF"));
            } else {
                out.push(b);
            }
        }
        out.extend_from_slice(eol(input));
        out.extend_from_slice(&rest[..n]);
        rest = &rest[n..];
        out.extend_from_slice(pick(input, &[b"\r\n", b"\n", b"", b"\r\n\r\n"]));
    }
    out.extend_from_slice(pick(input, &[b"0", b"000", b"0;e", b""]));
    out.extend_from_slice(eol(input));
    if fault(input) {
        out.extend_from_slice(pick(input, &[b"T: v", b"Bad Trailer", b" t"]));
        out.extend_from_slice(eol(input));
    }
    out.extend_from_slice(eol(input));
}

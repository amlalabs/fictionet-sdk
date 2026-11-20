//! Sender context and the additional sender grammars of RFC 9110.

use super::class::{at, exact, is_digit, is_ws, lower, part, same as word};
use super::field::{Member, expect, list, transfer_encoding};
use super::head::BodyKind;
use super::lines::{Row, row};
use super::start::Version;
use super::start::{Form, RequestLine};
use alloc::vec::Vec;
use fictionet_codec::ascii::{Token, leading_short};

/// `ciEq` for two arbitrary field or coding names.
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    let mut equal = true;
    while (i < a.len()) & equal {
        equal = lower(at(a, i) as u8) == lower(at(b, i) as u8);
        i += 1;
    }
    equal
}

/// Field and protocol knowledge supplied by the application. Known HTTP
/// definitions are applied in addition to these extension lookups.
pub trait Knowledge {
    fn list_based(&self, name: &[u8]) -> bool;
    fn connection_specific(&self, name: &[u8]) -> bool;
    fn end_to_end(&self, name: &[u8]) -> bool;
    fn trailer_allowed(&self, name: &[u8]) -> bool;
    fn sensitive_field(&self, name: &[u8], value: &[u8]) -> bool;
    fn other_default_port(&self, scheme: &[u8]) -> Option<&[u8]>;
    fn layer_below(&self, lower: &[u8], upper: &[u8]) -> bool;
    fn prefers(&self, preferred: &[u8], other: &[u8]) -> bool;
    /// `protocols` holds the offered stack in wire order, as comma-separated
    /// protocol tokens. The application decides whether it honors the request.
    fn honors_request(&self, protocols: &[u8]) -> bool;
}

/// Knowledge restricted to the definitions named in the HTTP specification.
pub struct Known;
impl Knowledge for Known {
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn connection_specific(&self, _: &[u8]) -> bool {
        false
    }
    fn end_to_end(&self, _: &[u8]) -> bool {
        false
    }
    fn trailer_allowed(&self, _: &[u8]) -> bool {
        false
    }
    fn sensitive_field(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn other_default_port(&self, _: &[u8]) -> Option<&[u8]> {
        None
    }
    fn layer_below(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn prefers(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn honors_request(&self, _: &[u8]) -> bool {
        false
    }
}

/// Facts of the target and connection for one request (`ClientSendCtx`).
#[derive(Clone, Copy)]
pub struct ClientSendCtx<'a> {
    /// Complete absolute URI, without a fragment.
    pub target_uri: &'a [u8],
    pub peer_is_11: bool,
    pub to_proxy: bool,
    pub server_wide: bool,
    pub persistent: bool,
    pub waits_for_100: bool,
    pub server_rejected_higher_version: bool,
}

/// Facts of the request and connection for one response (`ServerSendCtx`).
#[derive(Clone, Copy)]
pub struct ServerSendCtx<'a> {
    pub method: &'a [u8],
    pub request_version: Version,
    /// Combined field values of the request; absent and empty are distinct.
    pub request_te: Option<&'a [u8]>,
    pub request_upgrade: Option<&'a [u8]>,
    pub get_length: Option<u64>,
    /// Combined Upgrade list of protocols accepted for a 426 response.
    pub upgrade_acceptable: &'a [u8],
    pub persistent: bool,
    pub has_clock: bool,
    /// The clock reading rendered in IMF-fixdate, when supplied.
    pub clock_now: Option<&'a [u8]>,
    pub before_content_read: bool,
    pub client_needs_downgrade: bool,
    pub closes: bool,
}

/// The side generating the head and its per-message facts.
pub enum SendContext<'a> {
    Request(ClientSendCtx<'a>),
    Response(ServerSendCtx<'a>),
}

/// A parsed sender field section. Offsets refer to its retained octets.
pub(super) struct Headers {
    pub bytes: Vec<u8>,
    pub rows: Vec<Row>,
    pub count: usize,
}
impl Headers {
    pub fn new(bytes: &[u8], rows: &[Row], count: usize) -> Self {
        let mut octets = Vec::new();
        append(&mut octets, bytes);
        let mut fields = Vec::new();
        let mut i = 0;
        while i < count {
            fields.push(row(rows, i));
            i += 1;
        }
        Self {
            bytes: octets,
            rows: fields,
            count,
        }
    }
    pub fn name(&self, index: usize) -> &[u8] {
        let r = row(&self.rows, index);
        part(&self.bytes, r.start as usize, r.name_end as usize)
    }
    pub fn value(&self, index: usize) -> &[u8] {
        let r = row(&self.rows, index);
        part(&self.bytes, r.value_start as usize, r.value_end as usize)
    }
    pub fn count_of(&self, name: &[u8]) -> usize {
        let mut i = 0;
        let mut n = 0usize;
        while i < self.count {
            if same(self.name(i), name) {
                n = n.wrapping_add(1);
            }
            i += 1;
        }
        n
    }
    pub fn combined(&self, name: &[u8]) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        let mut found = false;
        let mut i = 0;
        while i < self.count {
            if same(self.name(i), name) {
                if found {
                    out.push(b',');
                }
                found = true;
                append(&mut out, self.value(i));
            }
            i += 1;
        }
        if found { Some(out) } else { None }
    }
    pub fn option(&self, name: &[u8]) -> bool {
        let v = match self.combined(b"Connection") {
            Some(v) => v,
            None => return false,
        };
        let opts = match tokens(&v, false, true) {
            Some(v) => v,
            None => return false,
        };
        let mut i = 0;
        let mut found = false;
        while i < opts.len() {
            if let Some(r) = opts.get(i) {
                found |= same(part(&v, r.start, r.end), name);
            }
            i += 1;
        }
        found
    }
}

pub(super) fn append(out: &mut Vec<u8>, bytes: &[u8]) {
    let mut i = 0;
    while i < bytes.len() {
        if let Some(b) = bytes.get(i) {
            out.push(*b);
        }
        i += 1;
    }
}

fn single_row(bytes: &[u8]) -> [Row; 1] {
    let mut r = Row::EMPTY;
    r.value_end = bytes.len() as u32;
    [r]
}

/// `knownFieldB`; field line syntax is checked by the encoder before this.
pub(super) fn known_field(name: &[u8], value: &[u8]) -> bool {
    if same(name, b"Host") {
        return super::uri::host_value(value, 0, value.len());
    }
    if same(name, b"Content-Type") {
        return media_type(value);
    }
    if same(name, b"Content-Length") {
        return !value.is_empty() & (super::uri::port(value, 0) == value.len());
    }
    if same(name, b"Transfer-Encoding") {
        return transfer_encoding(value, &single_row(value), 1, true).valid;
    }
    if same(name, b"Connection") | same(name, b"Trailer") {
        return tokens(value, false, false).is_some();
    }
    if same(name, b"TE") {
        return te(value, false, b"").0;
    }
    if same(name, b"Upgrade") {
        return tokens(value, true, false).is_some();
    }
    if same(name, b"Date") {
        return imf_fixdate(value);
    }
    if same(name, b"Expect") {
        return expect(value, &single_row(value), 1, true).valid;
    }
    !same(name, b"Close")
}

fn list_based<K: Knowledge>(k: &K, name: &[u8]) -> bool {
    if same(name, b"Host")
        | same(name, b"Content-Length")
        | same(name, b"Set-Cookie")
        | same(name, b"Date")
        | same(name, b"Content-Type")
    {
        return false;
    }
    same(name, b"Transfer-Encoding")
        | same(name, b"Connection")
        | same(name, b"TE")
        | same(name, b"Upgrade")
        | same(name, b"Expect")
        | same(name, b"Trailer")
        | k.list_based(name)
}

fn end_to_end<K: Knowledge>(k: &K, name: &[u8]) -> bool {
    same(name, b"Cache-Control")
        | same(name, b"Content-Type")
        | same(name, b"Content-Length")
        | same(name, b"Content-Encoding")
        | same(name, b"Content-Language")
        | same(name, b"Content-Location")
        | same(name, b"Date")
        | same(name, b"Trailer")
        | same(name, b"Expect")
        | same(name, b"Host")
        | k.end_to_end(name)
}

pub(super) fn trace_field<K: Knowledge>(k: &K, name: &[u8], value: &[u8]) -> bool {
    !k.sensitive_field(name, value)
        & !same(name, b"Authorization")
        & !same(name, b"Proxy-Authorization")
        & !same(name, b"Cookie")
}

/// The fields the specifications define only for the head
/// (`headerOnlyField`, RFC 9110 6.5.1): every field RFC 9110, RFC 9111 and
/// RFC 9112 register, less ETag, Accept-Ranges, Authentication-Info and
/// Proxy-Authentication-Info, whose definitions permit them in trailers.
/// Found as the reader finds a known name (`field::known_name`): by length,
/// then the few names of that length.
pub(super) fn header_only(name: &[u8]) -> bool {
    match name.len() {
        1 => word(name, b"*"),
        2 => word(name, b"te"),
        3 => word(name, b"via") | word(name, b"age"),
        4 => word(name, b"date") | word(name, b"from") | word(name, b"host") | word(name, b"vary"),
        5 => word(name, b"allow") | word(name, b"range") | word(name, b"close"),
        6 => {
            word(name, b"accept")
                | word(name, b"expect")
                | word(name, b"server")
                | word(name, b"pragma")
        }
        7 => {
            word(name, b"referer")
                | word(name, b"trailer")
                | word(name, b"upgrade")
                | word(name, b"expires")
                | word(name, b"warning")
        }
        8 => word(name, b"if-match") | word(name, b"if-range") | word(name, b"location"),
        10 => word(name, b"connection") | word(name, b"user-agent"),
        11 => word(name, b"retry-after"),
        12 => {
            word(name, b"content-type") | word(name, b"max-forwards") | word(name, b"mime-version")
        }
        13 => {
            word(name, b"authorization")
                | word(name, b"content-range")
                | word(name, b"if-none-match")
                | word(name, b"last-modified")
                | word(name, b"cache-control")
        }
        14 => word(name, b"accept-charset") | word(name, b"content-length"),
        15 => word(name, b"accept-encoding") | word(name, b"accept-language"),
        16 => {
            word(name, b"content-encoding")
                | word(name, b"content-language")
                | word(name, b"content-location")
                | word(name, b"www-authenticate")
        }
        17 => word(name, b"if-modified-since") | word(name, b"transfer-encoding"),
        18 => word(name, b"proxy-authenticate"),
        19 => word(name, b"if-unmodified-since") | word(name, b"proxy-authorization"),
        _ => false,
    }
}

pub(super) fn trailers_ok<K: Knowledge>(
    k: &K,
    head: &Headers,
    trailers: &Headers,
    request: bool,
    trace: bool,
    has_clock: bool,
) -> bool {
    if !fields_ok(k, trailers)
        | !repeats(k, head, trailers)
        | !connection_options(k, head, trailers)
    {
        return false;
    }
    let mut valid = true;
    let mut i = 0;
    while (i < trailers.count) & valid {
        let name = trailers.name(i);
        valid = !header_only(name) & k.trailer_allowed(name);
        if request & trace {
            valid &= trace_field(k, name, trailers.value(i));
        }
        if !request & !has_clock {
            valid &= !same(name, b"Date");
        }
        i += 1;
    }
    valid
}

/// `noForbiddenRepeatsB`, including names shared between headers and trailers.
pub(super) fn repeats<K: Knowledge>(k: &K, head: &Headers, trailers: &Headers) -> bool {
    repeats_for(k, head, trailers, head) & repeats_for(k, head, trailers, trailers)
}
fn repeats_for<K: Knowledge>(k: &K, head: &Headers, trailers: &Headers, fields: &Headers) -> bool {
    let mut i = 0;
    let mut valid = true;
    while (i < fields.count) & valid {
        let n = fields.name(i);
        valid = (head.count_of(n).wrapping_add(trailers.count_of(n)) < 2)
            | list_based(k, n)
            | same(n, b"Set-Cookie");
        i += 1;
    }
    valid
}

/// `connectionOptionsOkB` for one accepted head and its trailers.
pub(super) fn connection_options<K: Knowledge>(k: &K, head: &Headers, trailers: &Headers) -> bool {
    if !connection_fields(k, head, head) | !connection_fields(k, head, trailers) {
        return false;
    }
    connection_end_to_end(k, head)
}
fn connection_fields<K: Knowledge>(k: &K, head: &Headers, fields: &Headers) -> bool {
    let mut i = 0;
    let mut valid = true;
    while (i < fields.count) & valid {
        let n = fields.name(i);
        let specific = same(n, b"TE")
            | same(n, b"Upgrade")
            | same(n, b"Keep-Alive")
            | k.connection_specific(n);
        valid = !specific | same(n, b"Connection") | head.option(n);
        i += 1;
    }
    valid
}
fn connection_end_to_end<K: Knowledge>(k: &K, head: &Headers) -> bool {
    let mut valid = true;
    if let Some(v) = head.combined(b"Connection") {
        if let Some(opts) = tokens(&v, false, true) {
            let mut i = 0;
            while (i < opts.len()) & valid {
                if let Some(r) = opts.get(i) {
                    valid = !end_to_end(k, part(&v, r.start, r.end));
                }
                i += 1;
            }
        }
    }
    valid
}

pub(super) fn fields_ok<K: Knowledge>(k: &K, h: &Headers) -> bool {
    let mut i = 0;
    let mut valid = true;
    while (i < h.count) & valid {
        valid = known_field(h.name(i), h.value(i));
        i += 1;
    }
    let empty = Headers::new(&[], &[], 0);
    valid & repeats(k, h, &empty)
}

/// `requestTargetB`, using the exact parsed components of the target URI.
fn request_target<K: Knowledge>(
    k: &K,
    ctx: ClientSendCtx<'_>,
    line: &RequestLine,
    bytes: &[u8],
) -> bool {
    let uri = match super::uri::absolute_form(ctx.target_uri, 0) {
        Some(u) => u,
        None => return false,
    };
    if uri.end != ctx.target_uri.len() {
        return false;
    }
    let http = super::uri::http_scheme(ctx.target_uri, 0, uri.scheme_end);
    if http & (!uri.has_authority | (uri.authority.host_start == uri.authority.host_end)) {
        return false;
    }
    let target = part(bytes, line.target_start, line.target_end);
    let method = part(bytes, 0, line.method_end);
    if ctx.server_wide & !exact(method, b"OPTIONS") {
        return false;
    }
    let path_start = if uri.has_authority {
        uri.authority.end
    } else {
        uri.scheme_end.wrapping_add(1)
    };
    match line.target.form {
        Form::Authority => {
            if !uri.has_authority | !line.target.port_ok {
                return false;
            }
            let a = uri.authority;
            let host = part(ctx.target_uri, a.host_start, a.host_end);
            if !exact(
                part(bytes, line.target.host_start, line.target.host_end),
                host,
            ) {
                return false;
            }
            let p = part(bytes, line.target.host_end.wrapping_add(1), line.target_end);
            if a.end > a.host_end.wrapping_add(1) {
                return exact(p, part(ctx.target_uri, a.host_end.wrapping_add(1), a.end));
            }
            let scheme = part(ctx.target_uri, 0, uri.scheme_end);
            if same(scheme, b"http") {
                return exact(p, b"80");
            }
            if same(scheme, b"https") {
                return exact(p, b"443");
            }
            match k.other_default_port(scheme) {
                Some(d) => exact(p, d),
                None => false,
            }
        }
        Form::Asterisk => exact(method, b"OPTIONS") & ctx.server_wide,
        Form::Absolute => {
            if !ctx.to_proxy | !exact(target, ctx.target_uri) {
                return false;
            }
            if ctx.server_wide & (path_start != ctx.target_uri.len()) {
                return false;
            }
            !http
                | (!uri.authority.userinfo
                    & uri.has_authority
                    & (uri.authority.host_start != uri.authority.host_end))
        }
        Form::Origin => {
            if ctx.to_proxy | ctx.server_wide {
                return false;
            }
            let path_query = part(ctx.target_uri, path_start, uri.end);
            if path_query.is_empty() {
                return exact(target, b"/");
            }
            if at(path_query, 0) == b'?' as u16 {
                return (at(target, 0) == b'/' as u16)
                    & exact(part(target, 1, target.len()), path_query);
            }
            exact(target, path_query)
        }
    }
}

pub(super) fn request_head<K: Knowledge>(
    k: &K,
    ctx: ClientSendCtx<'_>,
    line: &RequestLine,
    h: &Headers,
    kind: BodyKind,
) -> bool {
    let version_ok = (line.version == Version::HTTP_11)
        | (line.version.is_10() & ctx.server_rejected_higher_version);
    if !line.valid | !version_ok {
        return false;
    }
    fields_ok(k, h)
        & request_host(ctx.target_uri, h)
        & request_target(k, ctx, line, &h.bytes)
        & request_content(k, ctx, line, h, kind)
        & request_connection(k, ctx, h)
        & request_expect(ctx, h, kind)
}

fn request_host(target_uri: &[u8], h: &Headers) -> bool {
    let u = match super::uri::absolute_form(target_uri, 0) {
        Some(u) => u,
        None => return false,
    };
    if u.end != target_uri.len() {
        return false;
    }
    if h.count_of(b"Host") != 1 {
        return false;
    }
    let host = match h.combined(b"Host") {
        Some(v) => v,
        None => return false,
    };
    let info = if u.has_authority {
        part(target_uri, u.authority.host_start, u.authority.end)
    } else {
        &[]
    };
    exact(&host, info)
}

fn request_content<K: Knowledge>(
    k: &K,
    ctx: ClientSendCtx<'_>,
    line: &RequestLine,
    h: &Headers,
    kind: BodyKind,
) -> bool {
    if matches!(kind, BodyKind::Chunked) & (!ctx.peer_is_11 | !line.version.at_least_11()) {
        return false;
    }
    let method = part(&h.bytes, 0, line.method_end);
    if exact(method, b"TRACE") {
        if !trace_fields(k, h) {
            return false;
        }
    }
    if let BodyKind::Length(n) = kind {
        if (n > 0) & !request_allows_content(method, h) {
            return false;
        }
    }
    true
}

fn request_connection<K: Knowledge>(k: &K, ctx: ClientSendCtx<'_>, h: &Headers) -> bool {
    if let Some(v) = h.combined(b"TE") {
        let (valid, _, chunked) = te(&v, true, b"");
        if valid & (chunked | !h.option(b"TE")) {
            return false;
        }
    }
    if (h.count_of(b"Upgrade") > 0) & !h.option(b"Upgrade") {
        return false;
    }
    let empty = Headers::new(&[], &[], 0);
    if !connection_options(k, h, &empty) {
        return false;
    }
    if !ctx.persistent & !h.option(b"close") {
        return false;
    }
    true
}

fn request_expect(ctx: ClientSendCtx<'_>, h: &Headers, kind: BodyKind) -> bool {
    let expect = match h.combined(b"Expect") {
        Some(v) => expect(&v, &single_row(&v), 1, false).continue_100,
        None => false,
    };
    let content = match kind {
        BodyKind::Chunked => true,
        BodyKind::Length(n) => n > 0,
        _ => false,
    };
    (!expect | content) & (!ctx.waits_for_100 | expect)
}

fn trace_fields<K: Knowledge>(k: &K, h: &Headers) -> bool {
    let mut i = 0;
    let mut safe = true;
    while i < h.count {
        safe &= trace_field(k, h.name(i), h.value(i));
        i += 1;
    }
    safe
}

pub(super) fn request_allows_content(method: &[u8], h: &Headers) -> bool {
    if exact(method, b"TRACE") {
        return false;
    }
    if exact(method, b"OPTIONS") {
        if h.count_of(b"Content-Type") != 1 {
            return false;
        }
        return match h.combined(b"Content-Type") {
            Some(v) => media_type(&v),
            None => false,
        };
    }
    true
}

fn listed_protocol(bytes: &[u8], ranges: &[Range], wanted: &[u8]) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < ranges.len() {
        if let Some(r) = ranges.get(i) {
            found |= protocol_matches(part(bytes, r.start, r.end), wanted);
        }
        i += 1;
    }
    found
}

/// The three Upgrade cases of `responseHeadB`.
fn response_upgrade<K: Knowledge>(k: &K, ctx: ServerSendCtx<'_>, h: &Headers, status: u16) -> bool {
    let v = match h.combined(b"Upgrade") {
        Some(v) => v,
        None => return (status != 101) & (status != 426),
    };
    let ps = match tokens(&v, true, true) {
        Some(ps) => ps,
        None => return (status != 101) & (status != 426),
    };
    if status == 101 {
        if !ctx.request_version.at_least_11() | ps.is_empty() {
            return false;
        }
        let stack = canonical_protocols(&v, &ps);
        if !exact(ctx.method, b"OPTIONS") & !k.honors_request(&stack) {
            return false;
        }
    }
    if status == 426 {
        if ps.is_empty() {
            return false;
        }
    }
    let other = match upgrade_other(ctx, status) {
        Some(v) => v,
        None => return false,
    };
    let qs = match tokens(other, true, true) {
        Some(qs) => qs,
        None => return false,
    };
    protocol_lists(k, &v, &ps, other, &qs, status)
}

fn protocol_lists<K: Knowledge>(
    k: &K,
    v: &[u8],
    ps: &[Range],
    other: &[u8],
    qs: &[Range],
    status: u16,
) -> bool {
    let mut i = 0;
    let mut valid = true;
    while (i < ps.len()) & valid {
        if let Some(p) = ps.get(i) {
            let protocol = part(v, p.start, p.end);
            if (status == 101) | (status == 426) {
                valid &= listed_protocol(other, qs, protocol);
            }
            valid &= ordered_after(k, v, ps, i, status);
        }
        i += 1;
    }
    if status == 426 {
        i = 0;
        while (i < qs.len()) & valid {
            if let Some(q) = qs.get(i) {
                valid &= listed_protocol(v, ps, part(other, q.start, q.end));
            }
            i += 1;
        }
    }
    valid
}

fn ordered_after<K: Knowledge>(
    k: &K,
    bytes: &[u8],
    protocols: &[Range],
    i: usize,
    status: u16,
) -> bool {
    let p = match protocols.get(i) {
        Some(p) => *p,
        None => return false,
    };
    let mut j = i.wrapping_add(1);
    let mut valid = true;
    while (j < protocols.len()) & valid {
        if let Some(q) = protocols.get(j) {
            valid = protocol_ordered(
                k,
                status,
                part(bytes, p.start, p.end),
                part(bytes, q.start, q.end),
            );
        }
        j += 1;
    }
    valid
}

fn protocol_ordered<K: Knowledge>(k: &K, status: u16, first: &[u8], later: &[u8]) -> bool {
    if status == 101 {
        return k.layer_below(first, later);
    }
    !k.prefers(later, first)
}

fn upgrade_other<'a>(ctx: ServerSendCtx<'a>, status: u16) -> Option<&'a [u8]> {
    if status == 101 {
        return ctx.request_upgrade;
    }
    if status == 426 {
        return Some(ctx.upgrade_acceptable);
    }
    Some(&[])
}

fn canonical_protocols(bytes: &[u8], ranges: &[Range]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < ranges.len() {
        if let Some(r) = ranges.get(i) {
            if i != 0 {
                out.push(b',');
            }
            append(&mut out, part(bytes, r.start, r.end));
        }
        i += 1;
    }
    out
}

/// Every response sender check not already decided by framing.
pub(super) fn response_head<K: Knowledge>(
    k: &K,
    ctx: ServerSendCtx<'_>,
    h: &Headers,
    version: Version,
    status: u16,
    kind: BodyKind,
) -> bool {
    if !((version == Version::HTTP_11)
        | (version.is_10() & (ctx.request_version.is_10() | ctx.client_needs_downgrade)))
    {
        return false;
    }
    if !fields_ok(k, h) {
        return false;
    }
    let info = status < 200;
    if info & !ctx.request_version.at_least_11() {
        return false;
    }
    response_codings(ctx, h, version, status)
        & response_length(ctx, h, status)
        & response_body(ctx, status, kind)
        & response_upgrade(k, ctx, h, status)
        & response_connection(k, ctx, h, status)
        & response_dates(ctx, h, status)
}

fn response_codings(ctx: ServerSendCtx<'_>, h: &Headers, version: Version, status: u16) -> bool {
    let info = status < 200;
    let connect = exact(ctx.method, b"CONNECT") & (status >= 200) & (status < 300);
    let has_cl = h.count_of(b"Content-Length") > 0;
    if let Some(v) = h.combined(b"Transfer-Encoding") {
        if info
            | (status == 204)
            | connect
            | !ctx.request_version.at_least_11()
            | !version.at_least_11()
            | has_cl
        {
            return false;
        }
        let names = match coding_names(&v) {
            Some(n) => n,
            None => return false,
        };
        return codings_acceptable(&v, &names, ctx.request_te);
    }
    true
}

fn codings_acceptable(v: &[u8], names: &[Range], request_te: Option<&[u8]>) -> bool {
    let mut i = 0;
    let mut chunked = 0usize;
    let mut allowed = true;
    while (i < names.len()) & allowed {
        if let Some(r) = names.get(i) {
            let name = part(v, r.start, r.end);
            if same(name, b"chunked") {
                chunked = chunked.wrapping_add(1);
            } else {
                allowed = match request_te {
                    Some(tv) => {
                        let (valid, acceptable, _) = te(tv, true, name);
                        valid & acceptable
                    }
                    None => false,
                };
            }
        }
        i += 1;
    }
    (chunked <= 1) & allowed
}

fn response_length(ctx: ServerSendCtx<'_>, h: &Headers, status: u16) -> bool {
    let info = status < 200;
    let connect = exact(ctx.method, b"CONNECT") & (status >= 200) & (status < 300);
    let has_cl = h.count_of(b"Content-Length") > 0;
    if has_cl & (info | (status == 204) | connect) {
        return false;
    }
    if exact(ctx.method, b"HEAD") | (status == 304) {
        if let Some(v) = h.combined(b"Content-Length") {
            let n = match super::field::content_length(&v, &single_row(&v), 1, u64::MAX) {
                super::field::ContentLength::Value(n) => n,
                _ => return false,
            };
            match ctx.get_length {
                Some(wanted) => {
                    if n != wanted {
                        return false;
                    }
                }
                None => return false,
            }
        }
    }
    true
}

fn response_body(ctx: ServerSendCtx<'_>, status: u16, kind: BodyKind) -> bool {
    let info = status < 200;
    let connect = exact(ctx.method, b"CONNECT") & (status >= 200) & (status < 300);
    let no_body = exact(ctx.method, b"HEAD") | info | (status == 204) | (status == 304) | connect;
    if !no_body {
        match kind {
            BodyKind::UntilClose => {
                if !ctx.closes {
                    return false;
                }
            }
            BodyKind::Length(n) => {
                if (status == 205) & (n != 0) {
                    return false;
                }
            }
            BodyKind::Chunked => (),
            _ => return false,
        }
    }
    true
}

fn response_connection<K: Knowledge>(
    k: &K,
    ctx: ServerSendCtx<'_>,
    h: &Headers,
    status: u16,
) -> bool {
    let info = status < 200;
    if (h.count_of(b"Upgrade") > 0) & !h.option(b"Upgrade") {
        return false;
    }
    let empty = Headers::new(&[], &[], 0);
    if !connection_options(k, h, &empty) {
        return false;
    }
    if !ctx.persistent & !info & !h.option(b"close") {
        return false;
    }
    if h.option(b"close") & !ctx.closes {
        return false;
    }
    !ctx.before_content_read | info | !ctx.closes | h.option(b"close")
}

fn response_dates(ctx: ServerSendCtx<'_>, h: &Headers, status: u16) -> bool {
    let dates = h.count_of(b"Date");
    if ctx.has_clock & (status >= 200) & (status <= 499) & (dates == 0) {
        return false;
    }
    if !ctx.has_clock & (dates != 0) {
        return false;
    }
    match ctx.clock_now {
        Some(now) => dates_equal(h, now),
        None => true,
    }
}

fn dates_equal(h: &Headers, now: &[u8]) -> bool {
    let mut i = 0;
    let mut correct = true;
    while i < h.count {
        correct &= !same(h.name(i), b"Date") | exact(h.value(i), now);
        i += 1;
    }
    correct
}

#[derive(Clone, Copy)]
pub(super) struct Range {
    pub start: usize,
    pub end: usize,
}

/// A forward cursor over one combined field value.
#[derive(Clone, Copy)]
struct Cursor {
    at: usize,
}
impl Cursor {
    fn token(&mut self, bytes: &[u8]) -> Range {
        let start = self.at;
        self.at = start.wrapping_add(leading_short::<Token>(part(bytes, start, bytes.len())));
        Range {
            start,
            end: self.at,
        }
    }
    fn ws(&mut self, bytes: &[u8]) {
        while self.at < bytes.len() {
            if !is_ws(at(bytes, self.at) as u8) {
                break;
            }
            self.at = self.at.wrapping_add(1);
        }
    }
    fn value(&mut self, bytes: &[u8]) -> bool {
        if at(bytes, self.at) != b'"' as u16 {
            let t = self.token(bytes);
            return t.end != t.start;
        }
        self.at = self.at.wrapping_add(1);
        let mut closed = false;
        let mut going = true;
        while (self.at < bytes.len()) & going {
            let c = at(bytes, self.at);
            self.at = self.at.wrapping_add(1);
            if c == b'"' as u16 {
                closed = true;
                going = false;
            } else if c == b'\\' as u16 {
                let p = at(bytes, self.at);
                going = (p < 256) & ((p == 9) | ((p >= 32) & (p != 127)));
                self.at = self.at.wrapping_add(1);
            } else if !((c == 9) | ((c >= 32) & (c != 127) & (c != b'\\' as u16))) {
                going = false;
            }
        }
        closed
    }
    fn semi(&mut self, bytes: &[u8]) -> bool {
        let mut ahead = *self;
        ahead.ws(bytes);
        if at(bytes, ahead.at) != b';' as u16 {
            return false;
        }
        ahead.at = ahead.at.wrapping_add(1);
        ahead.ws(bytes);
        *self = ahead;
        true
    }
    fn parameter(&mut self, bytes: &[u8], recipient: bool) -> bool {
        let n = self.token(bytes);
        if n.start == n.end {
            return false;
        }
        if recipient {
            self.ws(bytes);
        }
        if at(bytes, self.at) != b'=' as u16 {
            return false;
        }
        self.at = self.at.wrapping_add(1);
        if recipient {
            self.ws(bytes);
        }
        self.value(bytes)
    }
}

/// `mediaTypeB`, including the empty parameter alternatives in RFC 9110 5.6.6.
pub(super) fn media_type(bytes: &[u8]) -> bool {
    let mut c = Cursor { at: 0 };
    let t = c.token(bytes);
    if t.end == 0 {
        return false;
    }
    if at(bytes, c.at) != b'/' as u16 {
        return false;
    }
    c.at = c.at.wrapping_add(1);
    let s = c.token(bytes);
    if s.end == s.start {
        return false;
    }
    let mut valid = true;
    while valid & c.semi(bytes) {
        let mut next = c;
        let n = next.token(bytes);
        if n.end != n.start {
            valid = c.parameter(bytes, false);
        }
    }
    valid & (c.at == bytes.len())
}

/// QValue, scaled by one thousand; the caller checks the member's end.
fn qvalue(bytes: &[u8], c: &mut Cursor) -> Option<u16> {
    let first = at(bytes, c.at);
    if (first != b'0' as u16) & (first != b'1' as u16) {
        return None;
    }
    c.at = c.at.wrapping_add(1);
    let mut value = first.wrapping_sub(48).wrapping_mul(1000);
    if at(bytes, c.at) != b'.' as u16 {
        return Some(value);
    }
    c.at = c.at.wrapping_add(1);
    let mut scale = 100u16;
    while scale > 0 {
        let digit = at(bytes, c.at);
        if (digit > 255) | !is_digit(digit as u8) {
            break;
        }
        if (first == b'1' as u16) & (digit != b'0' as u16) {
            return None;
        }
        value = value.wrapping_add(digit.wrapping_sub(48).wrapping_mul(scale));
        scale /= 10;
        c.at = c.at.wrapping_add(1);
    }
    Some(value)
}

/// One TE member, with coding name, optional weight and trailers distinction.
struct TeMember {
    name: Range,
    weight: Option<u16>,
    trailers: bool,
}
fn te_member(bytes: &[u8], c: &mut Cursor, recipient: bool) -> Option<TeMember> {
    let name = c.token(bytes);
    if name.end == name.start {
        return None;
    }
    let mut params = false;
    let mut weight = None;
    let mut valid = true;
    let mut going = true;
    while going {
        going = c.semi(bytes);
        if going {
            let before = *c;
            let n = c.token(bytes);
            if same(part(bytes, n.start, n.end), b"q") {
                valid = at(bytes, c.at) == b'=' as u16;
                if valid {
                    c.at = c.at.wrapping_add(1);
                    weight = qvalue(bytes, c);
                    valid = weight.is_some();
                }
                going = false;
            } else {
                *c = before;
                valid = c.parameter(bytes, recipient);
                params = true;
                going = valid;
            }
        }
    }
    let trailers =
        !params & weight.is_none() & same(part(bytes, name.start, name.end), b"trailers");
    if valid {
        Some(TeMember {
            name,
            weight,
            trailers,
        })
    } else {
        None
    }
}

struct TeMembers {
    recipient: bool,
    coding: Vec<u8>,
    found: bool,
    allowed: bool,
    chunked: bool,
}
impl Member for TeMembers {
    fn member(&mut self, bytes: &[u8], _: &[Row], cursor: &mut super::field::Cursor) -> bool {
        let mut c = Cursor { at: cursor.at };
        let m = match te_member(bytes, &mut c, self.recipient) {
            Some(m) => m,
            None => return false,
        };
        cursor.at = c.at;
        if !m.trailers {
            let name = part(bytes, m.name.start, m.name.end);
            self.chunked |= same(name, b"chunked");
            if same(name, &self.coding) {
                self.found = true;
                if let Some(w) = m.weight {
                    self.allowed &= w != 0;
                }
            }
        }
        true
    }
}

/// `parseSenderTE` and `parseTE`; a coding lookup also records every matching
/// weight, because one zero weight makes that coding unacceptable.
pub(super) fn te(bytes: &[u8], recipient: bool, coding: &[u8]) -> (bool, bool, bool) {
    let mut name = Vec::new();
    append(&mut name, coding);
    let mut members = TeMembers {
        recipient,
        coding: name,
        found: false,
        allowed: true,
        chunked: false,
    };
    let valid = list(bytes, &single_row(bytes), 1, &mut members, !recipient);
    (valid, members.found & members.allowed, members.chunked)
}

struct TokenMembers {
    protocol: bool,
    ranges: Vec<Range>,
}
impl Member for TokenMembers {
    fn member(&mut self, bytes: &[u8], _: &[Row], cursor: &mut super::field::Cursor) -> bool {
        let mut c = Cursor { at: cursor.at };
        let name = c.token(bytes);
        if name.end == name.start {
            return false;
        }
        if self.protocol & (at(bytes, c.at) == b'/' as u16) {
            c.at = c.at.wrapping_add(1);
            let version = c.token(bytes);
            if version.end == version.start {
                return false;
            }
        }
        self.ranges.push(Range {
            start: name.start,
            end: c.at,
        });
        cursor.at = c.at;
        true
    }
}

/// Sender or recipient token/protocol list, recording each member's span.
pub(super) fn tokens(bytes: &[u8], protocol: bool, recipient: bool) -> Option<Vec<Range>> {
    let mut members = TokenMembers {
        protocol,
        ranges: Vec::new(),
    };
    if list(bytes, &single_row(bytes), 1, &mut members, !recipient) {
        Some(members.ranges)
    } else {
        None
    }
}

pub(super) fn protocol_matches(a: &[u8], b: &[u8]) -> bool {
    let an = leading_short::<Token>(a);
    let bn = leading_short::<Token>(b);
    same(part(a, 0, an), part(b, 0, bn)) & exact(part(a, an, a.len()), part(b, bn, b.len()))
}

/// Sender Transfer-Encoding, retaining the coding names for the response's
/// acceptability check. Parameters are parsed before advancing to a comma.
pub(super) fn coding_names(bytes: &[u8]) -> Option<Vec<Range>> {
    let mut members = CodingMembers { ranges: Vec::new() };
    if list(bytes, &single_row(bytes), 1, &mut members, true) {
        Some(members.ranges)
    } else {
        None
    }
}
struct CodingMembers {
    ranges: Vec<Range>,
}
impl Member for CodingMembers {
    fn member(&mut self, bytes: &[u8], _: &[Row], cursor: &mut super::field::Cursor) -> bool {
        let mut c = Cursor { at: cursor.at };
        let name = c.token(bytes);
        if name.start == name.end {
            return false;
        }
        let mut valid = true;
        while valid & c.semi(bytes) {
            valid = c.parameter(bytes, false);
        }
        self.ranges.push(name);
        cursor.at = c.at;
        valid
    }
}

fn digits(bytes: &[u8], start: usize, count: usize) -> Option<u32> {
    let mut i = start;
    let end = start.wrapping_add(count);
    let mut value = 0u32;
    while i < end {
        let d = at(bytes, i);
        if (d > 255) | !is_digit(d as u8) {
            return None;
        }
        value = value
            .wrapping_mul(10)
            .wrapping_add((d as u32).wrapping_sub(48));
        i = i.wrapping_add(1);
    }
    Some(value)
}

/// `parseImfFixdate` and `httpDateValidB`, including calendar and weekday checks.
pub(super) fn imf_fixdate(bytes: &[u8]) -> bool {
    if bytes.len() != 29 {
        return false;
    }
    if !exact(part(bytes, 3, 5), b", ")
        | (at(bytes, 7) != 32)
        | (at(bytes, 11) != 32)
        | (at(bytes, 16) != 32)
        | (at(bytes, 19) != 58)
        | (at(bytes, 22) != 58)
        | !exact(part(bytes, 25, 29), b" GMT")
    {
        return false;
    }
    let mut weekday = 7u32;
    let mut i = 0usize;
    while i < 7 {
        if exact(
            part(bytes, 0, 3),
            part(b"MonTueWedThuFriSatSun", i * 3, i * 3 + 3),
        ) {
            weekday = i as u32;
        }
        i += 1;
    }
    let mut month = 0u32;
    i = 0;
    while i < 12 {
        if exact(
            part(bytes, 8, 11),
            part(b"JanFebMarAprMayJunJulAugSepOctNovDec", i * 3, i * 3 + 3),
        ) {
            month = i as u32 + 1;
        }
        i += 1;
    }
    let day = match digits(bytes, 5, 2) {
        Some(n) => n,
        None => return false,
    };
    let year = match digits(bytes, 12, 4) {
        Some(n) => n,
        None => return false,
    };
    let hour = match digits(bytes, 17, 2) {
        Some(n) => n,
        None => return false,
    };
    let minute = match digits(bytes, 20, 2) {
        Some(n) => n,
        None => return false,
    };
    let second = match digits(bytes, 23, 2) {
        Some(n) => n,
        None => return false,
    };
    if (month == 0) | (year < 1900) | (day == 0) | (hour > 23) | (minute > 59) | (second > 60) {
        return false;
    }
    let leap = (year % 4 == 0) & ((year % 100 != 0) | (year % 400 == 0));
    let max_day = match month {
        2 => {
            if leap {
                29
            } else {
                28
            }
        }
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    };
    if day > max_day {
        return false;
    }
    // Count complete years and months from 1 January 1 (Monday).
    let y = year - 1;
    let mut days = 365 * y + y / 4 - y / 100 + y / 400;
    let mut m = 1;
    while m < month {
        days += match m {
            2 => {
                if leap {
                    29
                } else {
                    28
                }
            }
            4 | 6 | 9 | 11 => 30,
            _ => 31,
        };
        m += 1;
    }
    weekday == (days + day - 1) % 7
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sender_grammars_accept_the_reference_examples() {
        for v in [
            b"text/html".as_slice(),
            b"text/html; charset=\"utf-8\"",
            b"text/html; ;x=y; ",
        ] {
            assert!(media_type(v), "{v:?}");
        }
        for v in [
            b"text".as_slice(),
            b"/html",
            b"text/",
            b"text/html;x =y",
            b"text/html;x=\"unterminated",
            b"text/html ",
        ] {
            assert!(!media_type(v), "{v:?}");
        }
        for v in [
            b"".as_slice(),
            b"trailers",
            b"trailers, deflate;q=0.5",
            b"x;a=b ; Q=1",
            b"gzip;q=0.",
            b"gzip;q=1.000",
        ] {
            assert!(te(v, false, b"gzip").0, "{v:?}");
        }
        for v in [
            b"gzip;q=1.001".as_slice(),
            b"gzip;q=0.1234",
            b"gzip;q=.5",
            b"gzip;q =1",
            b"x;a = b",
            b"gzip;q=0.5;a=b",
            b",gzip",
            b"gzip,",
        ] {
            assert!(!te(v, false, b"gzip").0, "{v:?}");
        }
        assert!(te(b", gzip ; a = b, gzip;q=0.5,", true, b"GZip").1);
        assert!(!te(b"gzip;q=0.5,gzip;q=0", true, b"gzip").1);
        assert!(!te(b"trailers", true, b"trailers").1);
        assert!(te(b"trailers;q=0.5", true, b"trailers").1);
    }

    #[test]
    fn sender_dates_check_the_calendar_and_weekday() {
        for v in [
            b"Sun, 06 Nov 1994 08:49:37 GMT".as_slice(),
            b"Tue, 15 Nov 1994 08:12:31 GMT",
            b"Tue, 29 Feb 2000 23:59:60 GMT",
        ] {
            assert!(imf_fixdate(v), "{v:?}");
        }
        for v in [
            b"Mon, 06 Nov 1994 08:49:37 GMT".as_slice(),
            b"Sun, 30 Feb 1994 08:49:37 GMT",
            b"Sun, 6 Nov 1994 08:49:37 GMT",
            b"sun, 06 Nov 1994 08:49:37 GMT",
            b"Thu, 29 Feb 1900 08:49:37 GMT",
            b"Sun, 06 Nov 1994 24:00:00 GMT",
        ] {
            assert!(!imf_fixdate(v), "{v:?}");
        }
    }
}

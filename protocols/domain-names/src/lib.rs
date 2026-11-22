#![no_std]
//! DNS and URI name syntax and ASCII comparison without allocation.
//!
//! The spec is the Lean package in `rfc/domain-names`; this crate's
//! `verification` proves the code against it. DNS, the HTTP Host field, TLS
//! server names and X.509 name matching all read names through it.

#[cfg(test)]
extern crate alloc;

/// Fold ASCII uppercase letters for comparison, preserving all other octets.
#[must_use]
pub const fn fold_case(byte: u8) -> u8 {
    if byte < b'A' {
        return byte;
    }
    if byte > b'Z' {
        return byte;
    }
    byte + 32
}

/// Compare octet strings without ASCII case, without changing stored spelling.
#[must_use]
pub const fn case_equal(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut position = 0;
    while position < left.len() {
        if fold_case(left[position]) != fold_case(right[position]) {
            return false;
        }
        position += 1;
    }
    true
}

/// Check an ordinary non-root DNS label's octet length; content is unrestricted.
#[must_use]
pub const fn label_valid(label: &[u8]) -> bool {
    if label.is_empty() {
        return false;
    }
    label.len() <= 63
}

/// An ordinary DNS label borrowed from its owner's bytes, before validation.
pub struct Label<'a> {
    /// The label's octets, without its length octet.
    pub octets: &'a [u8],
}

/// Access a label without coupling traversal to its owner's storage.
pub trait LabelBytes {
    /// The complete label, including malformed or oversized labels.
    fn bytes(&self) -> &[u8];
}

impl LabelBytes for Label<'_> {
    fn bytes(&self) -> &[u8] {
        self.octets
    }
}

/// Check DNS label lengths and the expanded wire length, with an implicit root.
pub fn name_valid<L: LabelBytes>(labels: &[L]) -> bool {
    let mut position = 0;
    let mut size = 1;
    while position < labels.len() {
        let label = labels[position].bytes();
        if !label_valid(label) {
            return false;
        }
        let length = label.len();
        if length >= 255 - size {
            return false;
        }
        size += length + 1;
        position += 1;
    }
    true
}

/// Compare corresponding DNS labels without losing their boundaries.
pub fn same_name<L: LabelBytes>(left: &[L], right: &[L]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut position = 0;
    while position < left.len() {
        if !case_equal(left[position].bytes(), right[position].bytes()) {
            return false;
        }
        position += 1;
    }
    true
}

fn write_label(label: &[u8], output: &mut [u8; 255], start: usize) -> usize {
    output[start] = label.len() as u8;
    let body = start + 1;
    let end = body + label.len();
    output[body..end].copy_from_slice(label);
    end
}

/// Encode a valid DNS name without compression, returning its buffer and length.
pub fn uncompressed<L: LabelBytes>(labels: &[L]) -> Option<([u8; 255], usize)> {
    if !name_valid(labels) {
        return None;
    }
    let mut output = [0; 255];
    let mut position = 0;
    let mut used = 0;
    while position < labels.len() {
        used = write_label(labels[position].bytes(), &mut output, used);
        position += 1;
    }
    output[used] = 0;
    Some((output, used + 1))
}

const fn letter(byte: u8) -> bool {
    if byte < b'A' {
        return false;
    }
    if byte <= b'Z' {
        return true;
    }
    if byte < b'a' {
        return false;
    }
    byte <= b'z'
}

const fn digit(byte: u8) -> bool {
    if byte < b'0' {
        return false;
    }
    byte <= b'9'
}

const fn alnum(byte: u8) -> bool {
    letter(byte) | digit(byte)
}

const fn label_characters(bytes: &[u8]) -> bool {
    let mut position = 0;
    while position < bytes.len() {
        let byte = bytes[position];
        if !(alnum(byte) | (byte == b'-')) {
            return false;
        }
        position += 1;
    }
    true
}

/// Check an ASCII host label, allowing a digit first and hyphens inside.
#[must_use]
pub const fn host_label(label: &[u8]) -> bool {
    if !label_valid(label) {
        return false;
    }
    if !alnum(label[0]) {
        return false;
    }
    if !alnum(label[label.len() - 1]) {
        return false;
    }
    label_characters(label)
}

/// Check the original preferred label syntax, which requires a letter first.
#[must_use]
pub const fn preferred_label(label: &[u8]) -> bool {
    if !host_label(label) {
        return false;
    }
    letter(label[0])
}

const fn boundary(bytes: &[u8], start: usize, separator: u8) -> usize {
    let mut position = start;
    while position < bytes.len() {
        if bytes[position] == separator {
            return position;
        }
        position += 1;
    }
    position
}

fn text_label(bytes: &[u8], start: usize, end: usize, preferred: bool) -> bool {
    if preferred {
        return preferred_label(&bytes[start..end]);
    }
    host_label(&bytes[start..end])
}

fn text_name(bytes: &[u8], preferred: bool) -> bool {
    if bytes.len() > 253 {
        return false;
    }
    let mut start = 0;
    loop {
        let end = boundary(bytes, start, b'.');
        if !text_label(bytes, start, end, preferred) {
            return false;
        }
        if end == bytes.len() {
            return true;
        }
        start = end + 1;
    }
}

/// Check an ASCII dotted hostname without a final root dot.
#[must_use]
pub fn host_name(bytes: &[u8]) -> bool {
    text_name(bytes, false)
}

/// Check the original preferred name syntax, including its single space form.
#[must_use]
pub fn preferred_name(bytes: &[u8]) -> bool {
    if bytes.len() != 1 {
        return text_name(bytes, true);
    }
    if bytes[0] == b' ' {
        return true;
    }
    text_name(bytes, true)
}

/// Check a hostname with one optional final root dot.
#[must_use]
pub fn absolute_host_name(bytes: &[u8]) -> bool {
    host_name(&bytes[..root_dot_start(bytes)])
}

// Where the name before one final root dot ends: the length without that dot.
const fn root_dot_start(bytes: &[u8]) -> usize {
    if bytes.is_empty() {
        return 0;
    }
    let last = bytes.len() - 1;
    if bytes[last] == b'.' {
        return last;
    }
    bytes.len()
}

fn decimal_label(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut value = 0u16;
    let mut position = 0;
    while position < bytes.len() {
        let byte = bytes[position];
        if !digit(byte) {
            return false;
        }
        value = value * 10 + u16::from(byte - b'0');
        if value > 255 {
            return false;
        }
        position += 1;
    }
    true
}

/// How the four parts of a dotted quad are read.
#[derive(Clone, Copy)]
enum Quad {
    /// The dotted-decimal form "#.#.#.#" of RFC 1123 section 2.1: any
    /// nonempty run of digits, whatever its value.
    Form,
    /// A decimal spelling whose value is at most 255, leading zeros allowed:
    /// the address exclusion of RFC 6066 section 3.
    Address,
    /// A URI dec-octet (RFC 3986 section 3.2.2): at most three digits, no
    /// leading zero, at most 255.
    UriOctet,
}

const fn digits(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    all_in(bytes, Class::Digit)
}

fn dec_octet(bytes: &[u8]) -> bool {
    if bytes.len() > 3 {
        return false;
    }
    if bytes.len() > 1 && bytes[0] == b'0' {
        return false;
    }
    decimal_label(bytes)
}

fn quad_part(bytes: &[u8], quad: Quad) -> bool {
    match quad {
        Quad::Form => digits(bytes),
        Quad::Address => decimal_label(bytes),
        Quad::UriOctet => dec_octet(bytes),
    }
}

fn dotted_quad(bytes: &[u8], quad: Quad) -> bool {
    let mut start = 0;
    let mut groups = 0usize;
    loop {
        let end = boundary(bytes, start, b'.');
        if !quad_part(&bytes[start..end], quad) {
            return false;
        }
        if end == bytes.len() {
            return groups == 3;
        }
        if groups == 3 {
            return false;
        }
        groups += 1;
        start = end + 1;
    }
}

/// Check an SNI hostname, excluding root dots and decimal address literals.
#[must_use]
pub fn sni_host_name(bytes: &[u8]) -> bool {
    if !host_name(bytes) {
        return false;
    }
    !dotted_quad(bytes, Quad::Address)
}

/// What a host string a user entered stands for (RFC 1123 section 2.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostIdentity {
    /// An IP address in dotted-decimal form, each number at most 255.
    Address,
    /// A host domain name, to look up in the DNS.
    Name,
    /// Neither an address nor a host name.
    Neither,
}

/// Classify a host string a user entered (RFC 1123 section 2.1).
///
/// The dotted-decimal form "#.#.#.#" is checked first, so a string of that
/// form is never looked up as a name. Any other string is a name when it is
/// a host name, with or without the final dot of an absolute name.
#[must_use]
pub fn host_identity(bytes: &[u8]) -> HostIdentity {
    if dotted_quad(bytes, Quad::Form) {
        if dotted_quad(bytes, Quad::Address) {
            return HostIdentity::Address;
        }
        return HostIdentity::Neither;
    }
    let host = &bytes[..root_dot_start(bytes)];
    if !host_name(host) {
        return HostIdentity::Neither;
    }
    if dotted_quad(host, Quad::Form) {
        return HostIdentity::Neither;
    }
    HostIdentity::Name
}

/// An SNI entry borrowed before validation, including unknown name types.
pub struct ServerName<'a> {
    /// The wire name type; 0 is `host_name` (RFC 6066 section 3).
    pub name_type: u8,
    /// The entry's name, without its two-octet length.
    pub payload: &'a [u8],
}

/// Access a complete SNI entry without coupling traversal to storage.
pub trait ServerNameView {
    /// The unmodified wire name type.
    fn name_type(&self) -> u8;
    /// The complete payload, including malformed or oversized values.
    fn payload(&self) -> &[u8];
}

impl ServerNameView for ServerName<'_> {
    fn name_type(&self) -> u8 {
        self.name_type
    }

    fn payload(&self) -> &[u8] {
        self.payload
    }
}

fn sni_payload_valid(name_type: u8, payload: &[u8]) -> bool {
    if name_type != 0 {
        return true;
    }
    sni_host_name(payload)
}

/// Check the SNI list's wire size, unique name types and hostname payloads.
pub fn sni_list_valid<N: ServerNameView>(names: &[N]) -> bool {
    if names.is_empty() {
        return false;
    }
    let mut seen = [false; 256];
    let mut total = 0usize;
    let mut position = 0usize;
    while position < names.len() {
        let name_type = names[position].name_type();
        if seen[name_type as usize] {
            return false;
        }
        let payload = names[position].payload();
        if total > 65532 {
            return false;
        }
        if payload.len() > 65532 - total {
            return false;
        }
        if !sni_payload_valid(name_type, payload) {
            return false;
        }
        total += 3 + payload.len();
        seen[name_type as usize] = true;
        position += 1;
    }
    true
}

const fn hex(byte: u8) -> bool {
    if digit(byte) {
        return true;
    }
    let folded = fold_case(byte);
    if folded < b'a' {
        return false;
    }
    folded <= b'f'
}

const fn reg_name_character(byte: u8) -> bool {
    if alnum(byte) {
        return true;
    }
    matches!(
        byte,
        b'-' | b'.'
            | b'_'
            | b'~'
            | b'!'
            | b'$'
            | b'&'
            | b'\''
            | b'('
            | b')'
            | b'*'
            | b'+'
            | b','
            | b';'
            | b'='
    )
}

/// Check a URI registered name, including complete percent-encoded octets.
#[must_use]
pub const fn reg_name(bytes: &[u8]) -> bool {
    let mut position = 0;
    while position < bytes.len() {
        let byte = bytes[position];
        if byte == b'%' {
            if bytes.len() - position < 3 {
                return false;
            }
            if !hex(bytes[position + 1]) {
                return false;
            }
            if !hex(bytes[position + 2]) {
                return false;
            }
            position += 3;
        } else {
            if !reg_name_character(byte) {
                return false;
            }
            position += 1;
        }
    }
    true
}

/// Compare valid registered names without case, preserving percent escapes.
#[must_use]
pub const fn same_reg_name(left: &[u8], right: &[u8]) -> bool {
    if !reg_name(left) {
        return false;
    }
    if !reg_name(right) {
        return false;
    }
    case_equal(left, right)
}

/// RFC 3986 section 2.3: an unreserved octet.
const fn unreserved(byte: u8) -> bool {
    if alnum(byte) {
        return true;
    }
    matches!(byte, b'-' | b'.' | b'_' | b'~')
}

/// RFC 3986 section 2.1: the value of a hexadecimal digit, which `hex`
/// accepted.
const fn hex_value(byte: u8) -> u8 {
    if digit(byte) {
        return byte - b'0';
    }
    fold_case(byte) - 87
}

/// Whether a percent-encoded octet starts at `position`: `%` and two
/// hexadecimal digits.
const fn escape_at(bytes: &[u8], position: usize) -> bool {
    if bytes.len() - position < 3 {
        return false;
    }
    if bytes[position] != b'%' {
        return false;
    }
    if !hex(bytes[position + 1]) {
        return false;
    }
    hex(bytes[position + 2])
}

/// How far a reading of a kept percent escape has got.
#[derive(Clone, Copy)]
enum KeyPhase {
    /// At the next input octet.
    Next,
    /// The `%` of the escape at the position was given; its first digit is next.
    High,
    /// Its second digit is next.
    Low,
}

/// A position in the percent-normalized comparison key of a registered
/// name (RFC 3986 section 6.2.2.2).
#[derive(Clone, Copy)]
struct KeyCursor {
    position: usize,
    phase: KeyPhase,
}

/// The next octet of the comparison key from `cursor`, and the cursor after
/// it, or `None` at its end. A percent-encoded unreserved octet is decoded
/// and case-folded; any other escape keeps its `%` and gives its digits
/// case-folded; every other octet is case-folded.
const fn key_next(bytes: &[u8], cursor: KeyCursor) -> Option<(u8, KeyCursor)> {
    let position = cursor.position;
    match cursor.phase {
        KeyPhase::High => Some((
            fold_case(bytes[position + 1]),
            KeyCursor {
                position,
                phase: KeyPhase::Low,
            },
        )),
        KeyPhase::Low => Some((
            fold_case(bytes[position + 2]),
            KeyCursor {
                position: position + 3,
                phase: KeyPhase::Next,
            },
        )),
        KeyPhase::Next => key_start(bytes, position),
    }
}

/// `key_next` at an input octet.
const fn key_start(bytes: &[u8], position: usize) -> Option<(u8, KeyCursor)> {
    if position >= bytes.len() {
        return None;
    }
    if !escape_at(bytes, position) {
        return Some((
            fold_case(bytes[position]),
            KeyCursor {
                position: position + 1,
                phase: KeyPhase::Next,
            },
        ));
    }
    let decoded = 16 * hex_value(bytes[position + 1]) + hex_value(bytes[position + 2]);
    if unreserved(decoded) {
        return Some((
            fold_case(decoded),
            KeyCursor {
                position: position + 3,
                phase: KeyPhase::Next,
            },
        ));
    }
    Some((
        b'%',
        KeyCursor {
            position,
            phase: KeyPhase::High,
        },
    ))
}

/// Compare valid registered names after RFC 3986 section 6.2.2 normalization.
///
/// Case is ignored, percent-encoded unreserved octets are decoded, and other
/// escapes are kept with their digits compared without case.
#[must_use]
pub const fn same_reg_name_normalized(left: &[u8], right: &[u8]) -> bool {
    if !reg_name(left) {
        return false;
    }
    if !reg_name(right) {
        return false;
    }
    let mut on_left = KeyCursor {
        position: 0,
        phase: KeyPhase::Next,
    };
    let mut on_right = on_left;
    loop {
        let Some((octet, next_left)) = key_next(left, on_left) else {
            return key_next(right, on_right).is_none();
        };
        let Some((other, next_right)) = key_next(right, on_right) else {
            return false;
        };
        if octet != other {
            return false;
        }
        on_left = next_left;
        on_right = next_right;
    }
}

/// Octet classes of the URI address and port grammar.
#[derive(Clone, Copy)]
enum Class {
    /// HEXDIG.
    Hex,
    /// DIGIT, for the port.
    Digit,
    /// The tail of an `IPvFuture`: unreserved, sub-delims and colon.
    Future,
}

const fn member(byte: u8, class: Class) -> bool {
    match class {
        Class::Hex => hex(byte),
        Class::Digit => digit(byte),
        Class::Future => reg_name_character(byte) | (byte == b':'),
    }
}

const fn all_in(bytes: &[u8], class: Class) -> bool {
    let mut position = 0;
    while position < bytes.len() {
        if !member(bytes[position], class) {
            return false;
        }
        position += 1;
    }
    true
}

const fn h16(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    if bytes.len() > 4 {
        return false;
    }
    all_in(bytes, Class::Hex)
}

// The 16-bit pieces one group stands for: one for h16, two for a dotted quad
// where allowed, zero when malformed.
fn group_pieces(bytes: &[u8], start: usize, end: usize, allow_v4: bool) -> usize {
    let group = &bytes[start..end];
    if h16(group) {
        return 1;
    }
    if allow_v4 && dotted_quad(group, Quad::UriOctet) {
        return 2;
    }
    0
}

// The number of 16-bit pieces in colon-separated groups, only the final group
// may be a dotted quad; None when a group is malformed.
fn ipv6_pieces(bytes: &[u8], allow_v4: bool) -> Option<usize> {
    if bytes.is_empty() {
        return Some(0);
    }
    let mut start = 0;
    let mut count = 0usize;
    loop {
        let end = boundary(bytes, start, b':');
        if end == bytes.len() {
            let pieces = group_pieces(bytes, start, end, allow_v4);
            if pieces == 0 {
                return None;
            }
            return Some(count + pieces);
        }
        if group_pieces(bytes, start, end, false) == 0 {
            return None;
        }
        count += 1;
        start = end + 1;
    }
}

const fn double_colon(bytes: &[u8]) -> usize {
    let mut position = 0;
    while position + 1 < bytes.len() {
        if bytes[position] == b':' && bytes[position + 1] == b':' {
            return position;
        }
        position += 1;
    }
    bytes.len()
}

fn ipv6(bytes: &[u8]) -> bool {
    let split = double_colon(bytes);
    if split == bytes.len() {
        return match ipv6_pieces(bytes, true) {
            Some(pieces) => pieces == 8,
            None => false,
        };
    }
    let Some(left) = ipv6_pieces(&bytes[..split], false) else {
        return false;
    };
    let Some(right) = ipv6_pieces(&bytes[split + 2..], true) else {
        return false;
    };
    if left > 7 {
        return false;
    }
    right <= 7 - left
}

fn ipv_future(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    if (bytes[0] != b'v') & (bytes[0] != b'V') {
        return false;
    }
    let dot = boundary(bytes, 1, b'.');
    if dot == 1 {
        return false;
    }
    if !all_in(&bytes[1..dot], Class::Hex) {
        return false;
    }
    if bytes.len() - dot < 2 {
        return false;
    }
    all_in(&bytes[dot + 1..], Class::Future)
}

fn ip_literal(bytes: &[u8]) -> bool {
    if bytes.len() < 2 {
        return false;
    }
    let last = bytes.len() - 1;
    if bytes[0] != b'[' {
        return false;
    }
    if bytes[last] != b']' {
        return false;
    }
    let inner = &bytes[1..last];
    if ipv6(inner) {
        return true;
    }
    ipv_future(inner)
}

/// Check a URI host: a registered name or a bracketed IPv6 or `IPvFuture` literal.
#[must_use]
pub fn uri_host(bytes: &[u8]) -> bool {
    if reg_name(bytes) {
        return true;
    }
    ip_literal(bytes)
}

// Where the uri-host of a Host value ends; None for an unclosed literal.
const fn host_end(bytes: &[u8]) -> Option<usize> {
    if bytes.is_empty() {
        return Some(0);
    }
    if bytes[0] != b'[' {
        return Some(boundary(bytes, 0, b':'));
    }
    let close = boundary(bytes, 0, b']');
    if close == bytes.len() {
        return None;
    }
    Some(close + 1)
}

/// Check an HTTP Host field value, after field whitespace is removed:
/// a URI host and an optional colon with a decimal port, possibly empty.
#[must_use]
pub fn http_host(bytes: &[u8]) -> bool {
    let Some(end) = host_end(bytes) else {
        return false;
    };
    if !uri_host(&bytes[..end]) {
        return false;
    }
    if end == bytes.len() {
        return true;
    }
    if bytes[end] != b':' {
        return false;
    }
    all_in(&bytes[end + 1..], Class::Digit)
}

/// Check the host of an http or https URI, which cannot be empty.
#[must_use]
pub fn http_uri_host(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    uri_host(bytes)
}

/// The identity a certificate name stands for; its bytes cannot tell.
pub enum DnsIdentity {
    /// A DNS host.
    Host,
    /// A mailbox, which must not masquerade as a DNS identity.
    Mailbox,
}

/// The subjectAltName choice a certificate name is stored in.
pub enum SanEncoding {
    /// dNSName.
    DnsName,
    /// rfc822Name.
    Rfc822Name,
    /// Any other `GeneralName` choice.
    Other,
}

/// Check a certificate DNS identity: a host stored as dNSName in preferred
/// name syntax as updated for hosts; wildcard patterns are left undefined.
#[must_use]
pub fn certificate_dns_name(identity: &DnsIdentity, encoding: &SanEncoding, bytes: &[u8]) -> bool {
    match identity {
        DnsIdentity::Host => match encoding {
            SanEncoding::DnsName => host_name(bytes),
            SanEncoding::Rfc822Name | SanEncoding::Other => false,
        },
        DnsIdentity::Mailbox => false,
    }
}

fn certificate_label_match(
    presented: &[u8],
    reference: &[u8],
    pattern_start: usize,
    pattern_end: usize,
    reference_start: usize,
    reference_end: usize,
) -> bool {
    if pattern_end - pattern_start == 1 && presented[pattern_start] == b'*' {
        return pattern_start == 0;
    }
    case_equal(
        &presented[pattern_start..pattern_end],
        &reference[reference_start..reference_end],
    )
}

fn certificate_name_match(presented: &[u8], reference: &[u8]) -> bool {
    let mut pattern_start = 0;
    let mut reference_start = 0;
    loop {
        let pattern_end = boundary(presented, pattern_start, b'.');
        let reference_end = boundary(reference, reference_start, b'.');
        if !certificate_label_match(
            presented,
            reference,
            pattern_start,
            pattern_end,
            reference_start,
            reference_end,
        ) {
            return false;
        }
        if pattern_end == presented.len() {
            return reference_end == reference.len();
        }
        if reference_end == reference.len() {
            return false;
        }
        pattern_start = pattern_end + 1;
        reference_start = reference_end + 1;
    }
}

/// Match a certificate DNS identity; a whole first-label wildcard covers one label.
#[must_use]
pub fn dns_id_match(presented: &[u8], reference: &[u8]) -> bool {
    if !host_name(reference) {
        return false;
    }
    if presented.len() > 253 {
        return false;
    }
    certificate_name_match(presented, reference)
}

/// Whether a certificate presents an identifier of one type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Presence {
    /// The certificate presents no identifier of the type.
    Absent,
    /// The certificate presents one, regardless of client support or a
    /// successful match.
    Present,
}

/// Identifier presence controls whether Common Name fallback is permitted.
pub struct PresentedIdentifiers {
    /// Whether a DNS-ID is present.
    pub dns_id: Presence,
    /// Whether an SRV-ID is present.
    pub srv_id: Presence,
    /// Whether a URI-ID is present.
    pub uri_id: Presence,
    /// Whether an application-specific identifier of a type this client
    /// supports is present.
    pub supported_application_id: Presence,
}

/// Apply optional Common Name fallback with the same DNS matching policy.
#[must_use]
pub fn common_name_match(
    allow_fallback: bool,
    identifiers: &PresentedIdentifiers,
    common_name: &[u8],
    reference: &[u8],
) -> bool {
    if !allow_fallback {
        return false;
    }
    if matches!(identifiers.dns_id, Presence::Present)
        | matches!(identifiers.srv_id, Presence::Present)
        | matches!(identifiers.uri_id, Presence::Present)
        | matches!(identifiers.supported_application_id, Presence::Present)
    {
        return false;
    }
    dns_id_match(common_name, reference)
}

#[cfg(test)]
mod tests {
    use super::{
        DnsIdentity, HostIdentity, Label, Presence, PresentedIdentifiers, SanEncoding, ServerName,
        absolute_host_name, case_equal, certificate_dns_name, common_name_match, dns_id_match,
        fold_case, host_identity, host_label, host_name, http_host, http_uri_host, label_valid,
        name_valid, preferred_label, preferred_name, reg_name, same_name, same_reg_name,
        same_reg_name_normalized, sni_host_name, sni_list_valid, uncompressed, uri_host,
    };

    #[test]
    fn common_name_fallback_obeys_presence_and_uses_the_dns_matcher() {
        let absent = PresentedIdentifiers {
            dns_id: Presence::Absent,
            srv_id: Presence::Absent,
            uri_id: Presence::Absent,
            supported_application_id: Presence::Absent,
        };
        assert!(common_name_match(
            true,
            &absent,
            b"WWW.EXAMPLE.com",
            b"www.example.com"
        ));
        assert!(common_name_match(
            true,
            &absent,
            b"*.example.com",
            b"www.example.com"
        ));
        assert!(!common_name_match(
            false,
            &absent,
            b"www.example.com",
            b"www.example.com"
        ));
        assert!(!common_name_match(
            true,
            &absent,
            b"w*.example.com",
            b"www.example.com"
        ));
        for index in 0..4 {
            let present = PresentedIdentifiers {
                dns_id: if index == 0 {
                    Presence::Present
                } else {
                    Presence::Absent
                },
                srv_id: if index == 1 {
                    Presence::Present
                } else {
                    Presence::Absent
                },
                uri_id: if index == 2 {
                    Presence::Present
                } else {
                    Presence::Absent
                },
                supported_application_id: if index == 3 {
                    Presence::Present
                } else {
                    Presence::Absent
                },
            };
            assert!(!common_name_match(
                true,
                &present,
                b"www.example.com",
                b"www.example.com"
            ));
        }
    }

    #[test]
    fn certificate_names_are_hosts_in_dns_names() {
        assert!(certificate_dns_name(
            &DnsIdentity::Host,
            &SanEncoding::DnsName,
            b"www.Example.com"
        ));
        assert!(certificate_dns_name(
            &DnsIdentity::Host,
            &SanEncoding::DnsName,
            b"3com.example"
        ));
        for name in [
            b"".as_slice(),
            b" ",
            b"*.example.com",
            b"example.com.",
            b"a_b.example",
            b"user@example.com",
        ] {
            assert!(!certificate_dns_name(
                &DnsIdentity::Host,
                &SanEncoding::DnsName,
                name
            ));
        }
        for encoding in [SanEncoding::Rfc822Name, SanEncoding::Other] {
            assert!(!certificate_dns_name(
                &DnsIdentity::Host,
                &encoding,
                b"example.com"
            ));
        }
        assert!(!certificate_dns_name(
            &DnsIdentity::Mailbox,
            &SanEncoding::DnsName,
            b"example.com"
        ));
    }

    #[test]
    fn certificate_wildcards_cover_one_whole_leftmost_label() {
        assert!(dns_id_match(b"WWW.Example.Com", b"www.example.com"));
        assert!(dns_id_match(b"*.example.com", b"www.EXAMPLE.com"));
        assert!(dns_id_match(b"*", b"single"));
        assert!(dns_id_match(b"*.example.com", b"xn--bcher-kva.example.com"));
        for pattern in [
            b"".as_slice(),
            b"www.*.com",
            b"w*.example.com",
            b"*.",
            b"*.example.com.",
        ] {
            assert!(!dns_id_match(pattern, b"www.example.com"));
        }
        assert!(!dns_id_match(b"*.example.com", b"example.com"));
        assert!(!dns_id_match(b"*.example.com", b"a.b.example.com"));
        assert!(!dns_id_match(b"*", b"a.b"));
        for reference in [
            b"".as_slice(),
            b"example.com.",
            b"a..example.com",
            b"a_b.example.com",
            &[255],
        ] {
            assert!(!dns_id_match(b"*", reference));
        }
        assert!(!dns_id_match(&[b'*'; 4096], b"example.com"));
    }

    #[test]
    fn uri_hosts_accept_registered_names_and_bracketed_literals() {
        for host in [
            b"".as_slice(),
            b"www.example.org",
            b"a_b",
            b"192.0.2.1",
            b"[2001:db8::1]",
            b"[::]",
            b"[::1]",
            b"[1:2:3:4:5:6:7:8]",
            b"[::ffff:192.0.2.1]",
            b"[1:2:3:4:5:6:192.0.2.1]",
            b"[1::2:3:4:5:6:7]",
            b"[v1.a:b]",
            b"[VF.~!]",
        ] {
            assert!(uri_host(host), "{host:?}");
        }
        for host in [
            b"[]".as_slice(),
            b"[",
            b"]",
            b"[:::]",
            b"[1:2:3:4:5:6:7]",
            b"[1:2:3:4:5:6:7:8:9]",
            b"[1::2:3:4:5:6:7:8]",
            b"[1::2::3]",
            b"[12345::]",
            b"[192.0.2.1::]",
            b"[::01.2.3.4]",
            b"[::256.2.3.4]",
            b"[::1.2.3]",
            b"[1:2:3:4:5:6:7:1.2.3.4]",
            b"[v1.%41]",
            b"[v.a]",
            b"[v1.]",
            b"[v1]",
            b"[vg.a]",
            b"[::1]junk",
            b"a:b",
        ] {
            assert!(!uri_host(host), "{host:?}");
        }
        assert!(!uri_host(&[b':'; 4096]));
    }

    #[test]
    fn http_host_fields_take_a_uri_host_and_a_decimal_port() {
        for field in [
            b"".as_slice(),
            b"www.example.org",
            b"www.example.org:80",
            b"[2001:db8::1]:443",
            b"[2001:db8::1]",
            b"a_b:80",
            b"a%2Eb:",
            b"[::1]:",
        ] {
            assert!(http_host(field), "{field:?}");
        }
        for field in [
            b"user@example.org".as_slice(),
            b"example.org/path",
            b"[::1]junk",
            b"[:::]",
            b"[::1",
            b"example.org:8a",
            b"example.org:80:80",
            b"[::1]:80]",
            b"a%0",
        ] {
            assert!(!http_host(field), "{field:?}");
        }
        assert!(!http_uri_host(b""));
        assert!(http_uri_host(b"example.org"));
        assert!(http_uri_host(b"[::1]"));
        assert!(!http_uri_host(b"example.org:80"));
    }

    #[test]
    fn registered_names_preserve_uri_syntax_and_escape_boundaries() {
        for name in [b"".as_slice(), b"a_b", b"-.", b"!$&'()*+,;=~", b"%00%aF%FF"] {
            assert!(reg_name(name));
        }
        for name in [
            b"%".as_slice(),
            b"%0",
            b"%gg",
            b"a:b",
            b"a@b",
            b"a b",
            &[255],
        ] {
            assert!(!reg_name(name));
        }
        assert!(reg_name(&[b'a'; 4096]));
        for byte in 0..=255u8 {
            let expected = byte.is_ascii_alphanumeric() || b"-._~!$&'()*+,;=".contains(&byte);
            assert_eq!(reg_name(&[byte]), expected);
        }
        assert!(same_reg_name(b"A_B.%aF", b"a_b.%Af"));
        assert!(!same_reg_name(b"%41", b"a"));
        assert!(!same_reg_name(b"%2f", b"/"));
        assert!(!same_reg_name(b"%gg", b"%GG"));
    }

    /// RFC 3986 section 6.2.2.2's examples and the escapes it keeps.
    #[test]
    fn reg_names_compare_after_percent_normalization() {
        assert!(same_reg_name_normalized(b"%65XAMPLE.org", b"example.org"));
        assert!(same_reg_name_normalized(b"%7e%2D%5F", b"~-_"));
        assert!(same_reg_name_normalized(b"A_B.%aF", b"a_b.%Af"));
        assert!(!same_reg_name_normalized(b"a%2Fb", b"a/b"));
        assert!(same_reg_name_normalized(b"a%2Fb", b"A%2fB"));
        assert!(!same_reg_name_normalized(b"%41", b"%41a"));
        assert!(!same_reg_name_normalized(b"%41a", b"a"));
        assert!(!same_reg_name_normalized(b"%gg", b"%GG"));
        assert!(!same_reg_name_normalized(b"a%", b"a%"));
        assert!(same_reg_name_normalized(b"", b""));
        assert!(!same_reg_name_normalized(b"%2F", b"%2"));
        for byte in 0..=255u8 {
            let escape = [
                b'%',
                HEX[usize::from(byte >> 4)],
                HEX[usize::from(byte & 15)],
            ];
            let kept = !(byte.is_ascii_alphanumeric() || b"-._~".contains(&byte));
            if kept {
                assert!(!same_reg_name_normalized(&escape, &[byte]));
            } else {
                assert!(same_reg_name_normalized(&escape, &[byte]));
            }
        }
    }

    const HEX: [u8; 16] = *b"0123456789ABCDEF";

    #[test]
    fn sni_lists_validate_types_without_interpreting_unknown_payloads() {
        assert!(!sni_list_valid::<ServerName<'_>>(&[]));
        assert!(sni_list_valid(&[ServerName {
            name_type: 0,
            payload: b"WWW.example.com",
        }]));
        assert!(sni_list_valid(&[
            ServerName {
                name_type: 7,
                payload: b""
            },
            ServerName {
                name_type: 255,
                payload: &[0, 255]
            },
        ]));
        for payload in [b"".as_slice(), b"example.com.", b"127.0.0.1", b"[::1]"] {
            assert!(!sni_list_valid(&[ServerName {
                name_type: 0,
                payload
            }]));
        }
        for name_type in [0, 7, 255] {
            assert!(!sni_list_valid(&[
                ServerName {
                    name_type,
                    payload: b"a"
                },
                ServerName {
                    name_type,
                    payload: b"b"
                },
            ]));
        }
    }

    #[test]
    fn sni_lists_enforce_the_encoded_total_including_headers() {
        let payload = alloc::vec![0; 65533];
        assert!(sni_list_valid(&[ServerName {
            name_type: 1,
            payload: &payload[..65532]
        }]));
        assert!(!sni_list_valid(&[ServerName {
            name_type: 1,
            payload: &payload
        }]));
        assert!(sni_list_valid(&[
            ServerName {
                name_type: 1,
                payload: &payload[..65529]
            },
            ServerName {
                name_type: 2,
                payload: b""
            },
        ]));
        assert!(!sni_list_valid(&[
            ServerName {
                name_type: 1,
                payload: &payload[..65530]
            },
            ServerName {
                name_type: 2,
                payload: b""
            },
        ]));
        let names: [ServerName<'_>; 257] = core::array::from_fn(|index| ServerName {
            name_type: index as u8,
            payload: b"a",
        });
        assert!(sni_list_valid(&names[..256]));
        assert!(!sni_list_valid(&names));
    }

    #[test]
    fn folding_covers_every_octet() {
        for byte in 0..=255u8 {
            assert_eq!(fold_case(byte), byte.to_ascii_lowercase());
        }
    }

    #[test]
    fn comparison_preserves_nonletters_and_length() {
        assert!(case_equal(b"WWW.Example.Com", b"www.example.com"));
        assert!(case_equal(b"", b""));
        assert!(case_equal(&[0, 128, 255, b'A'], &[0, 128, 255, b'a']));
        assert!(!case_equal(&[221], &[253]));
        assert!(!case_equal(b"example", b"example."));
        assert!(!case_equal(b"a", b"b"));
    }

    #[test]
    fn dns_labels_have_no_character_restriction() {
        assert!(!label_valid(b""));
        assert!(label_valid(&[0, b'.', 255]));
        assert!(label_valid(&[255; 63]));
        assert!(!label_valid(&[b'a'; 64]));
    }

    #[test]
    fn names_keep_label_boundaries_and_wire_limits() {
        assert!(name_valid::<Label<'_>>(&[]));
        assert!(!name_valid(&[Label { octets: b"" }]));
        assert!(name_valid(&[
            Label { octets: &[0; 63] },
            Label { octets: &[255; 63] },
            Label {
                octets: &[b'.'; 63]
            },
            Label {
                octets: &[b'a'; 61]
            },
        ]));
        assert!(!name_valid(&[
            Label { octets: &[0; 63] },
            Label { octets: &[255; 63] },
            Label {
                octets: &[b'.'; 63]
            },
            Label {
                octets: &[b'a'; 62]
            },
        ]));
        assert!(same_name(
            &[Label { octets: b"WWW" }, Label { octets: b"Example" }],
            &[Label { octets: b"www" }, Label { octets: b"EXAMPLE" }],
        ));
        assert!(!same_name(
            &[Label { octets: b"a.b" }],
            &[Label { octets: b"a" }, Label { octets: b"b" }],
        ));
    }

    #[test]
    fn raw_names_retain_invalid_labels_and_stop_at_the_wire_limit() {
        let labels: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
        assert!(name_valid(&labels[..127]));
        assert!(!name_valid(&labels));
        assert!(!name_valid(&[Label { octets: &[0; 64] }]));
        assert!(!same_name::<Label<'_>>(&[], &[Label { octets: b"" }]));
        assert!(same_name(
            &[Label { octets: b"" }, Label { octets: &[0, 255] }],
            &[Label { octets: b"" }, Label { octets: &[0, 255] }],
        ));
    }

    #[test]
    fn host_labels_and_original_labels_have_distinct_first_characters() {
        assert!(preferred_label(b"SRI-NIC"));
        assert!(!preferred_label(b"3com"));
        assert!(host_label(b"3com"));
        assert!(host_label(b"a-3"));
        assert!(host_label(&[b'a'; 63]));
        assert!(!host_label(&[b'a'; 64]));
        for label in [b"".as_slice(), b"-a", b"a-", b"a_b", b"a.b", &[128]] {
            assert!(!host_label(label));
        }
    }

    #[test]
    fn text_names_enforce_label_boundaries_and_expanded_lengths() {
        for name in [b"A.ISI.EDU".as_slice(), b"XX.LCS.MIT.EDU", b"SRI-NIC.ARPA"] {
            assert!(preferred_name(name));
        }
        assert!(preferred_name(b" "));
        assert!(!host_name(b" "));
        assert!(host_name(b"3com.example"));
        assert!(!preferred_name(b"3com.example"));
        for name in [b"".as_slice(), b".", b"a..b", b".a", b"a.", b"a.-b", b"a_b"] {
            assert!(!host_name(name));
        }
        assert!(absolute_host_name(b"example.com."));
        assert!(!absolute_host_name(b"example.com.."));
        assert!(!absolute_host_name(b"."));
        let mut maximal = [b'a'; 253];
        for position in [63, 127, 191] {
            maximal[position] = b'.';
        }
        assert!(host_name(&maximal));
        let mut oversized = [b'a'; 254];
        for position in [63, 127, 191] {
            oversized[position] = b'.';
        }
        assert!(!host_name(&oversized));
        oversized[253] = b'.';
        assert!(absolute_host_name(&oversized));
    }

    #[test]
    fn sni_excludes_addresses_without_rejecting_other_numeric_hostnames() {
        for name in [
            b"example.com".as_slice(),
            b"xn--bcher-kva.example",
            b"256.0.0.1",
            b"1.2.3",
            b"1.2.3.4.5",
            b"1e3.0.0.1",
        ] {
            assert!(sni_host_name(name));
        }
        for name in [
            b"".as_slice(),
            b"example.com.",
            b"192.0.2.1",
            b"000192.00.002.1",
            b"000000000000000000000000000000000000000000000000000000000000000.0.0.1",
            b"[2001:db8::1]",
            b"::1",
        ] {
            assert!(!sni_host_name(name));
        }
    }

    #[test]
    fn host_identity_checks_the_dotted_decimal_form_before_any_lookup() {
        for address in [
            b"192.0.2.1".as_slice(),
            b"0.0.0.0",
            b"255.255.255.255",
            b"010.0.0.1",
        ] {
            assert_eq!(host_identity(address), HostIdentity::Address);
        }
        for name in [
            b"example.com".as_slice(),
            b"example.com.",
            b"3com.example",
            b"1.2.3",
            b"1.2.3.4.5",
            b"1e3.0.0.1",
        ] {
            assert_eq!(host_identity(name), HostIdentity::Name);
        }
        for neither in [
            b"".as_slice(),
            b".",
            b"256.0.0.1",
            b"1.2.3.4.",
            b"999.999.999.999.",
            b"a..b",
            b"-a.example",
            b"[2001:db8::1]",
            b"example.com..",
        ] {
            assert_eq!(host_identity(neither), HostIdentity::Neither);
        }
    }

    #[test]
    fn direct_encoding_keeps_case_and_arbitrary_label_octets() {
        let (root, length) = uncompressed::<Label<'_>>(&[]).expect("root");
        assert_eq!(&root[..length], &[0]);
        let (wire, length) = uncompressed(&[
            Label { octets: b"WWW" },
            Label {
                octets: &[0, b'.', 255],
            },
        ])
        .expect("ordinary labels");
        assert_eq!(&wire[..length], &[3, b'W', b'W', b'W', 3, 0, b'.', 255, 0]);
        let labels = [
            Label { octets: &[0; 63] },
            Label { octets: &[255; 63] },
            Label {
                octets: &[b'A'; 63],
            },
            Label {
                octets: &[b'b'; 61],
            },
        ];
        let (wire, length) = uncompressed(&labels).expect("maximal name");
        assert_eq!(length, 255);
        assert_eq!(wire[0], 63);
        assert_eq!(wire[192], 61);
        assert_eq!(wire[254], 0);
        assert!(uncompressed(&[Label { octets: b"" }]).is_none());
        assert!(
            uncompressed(&[Label {
                octets: &[b'a'; 64]
            }])
            .is_none()
        );
        let oversized: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
        assert!(uncompressed(&oversized).is_none());
    }
}

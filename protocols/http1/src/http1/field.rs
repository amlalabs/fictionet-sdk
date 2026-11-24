//! Field lines (RFC 9112 5) and the fields the framing and the connection
//! depend on.

use super::class::{at, part, same, spaces, tail, trimmed};
use super::lines::{Row, row};
use fictionet_codec::ascii::{Token, leading_short};

/// The fields this reader knows by name. The discriminants index
/// `Section::first`.
pub(super) const OTHER: u8 = 0;
pub(super) const HOST: u8 = 1;
pub(super) const CONTENT_LENGTH: u8 = 2;
pub(super) const TRANSFER_ENCODING: u8 = 3;
pub(super) const CONNECTION: u8 = 4;
pub(super) const EXPECT: u8 = 5;
pub(super) const UPGRADE: u8 = 6;
pub(super) const TE: u8 = 7;
/// How many values `Row::known` takes.
pub(super) const KNOWN: usize = 8;

/// Which known field `name` is; names compare without regard to case
/// (RFC 9110 5.1; `ciEq`).
pub(super) fn known_name(name: &[u8]) -> u8 {
    match name.len() {
        2 => {
            if same(name, b"te") {
                return TE;
            }
            OTHER
        }
        4 => {
            if same(name, b"host") {
                return HOST;
            }
            OTHER
        }
        6 => {
            if same(name, b"expect") {
                return EXPECT;
            }
            OTHER
        }
        7 => {
            if same(name, b"upgrade") {
                return UPGRADE;
            }
            OTHER
        }
        10 => {
            if same(name, b"connection") {
                return CONNECTION;
            }
            OTHER
        }
        14 => {
            if same(name, b"content-length") {
                return CONTENT_LENGTH;
            }
            OTHER
        }
        17 => {
            if same(name, b"transfer-encoding") {
                return TRANSFER_ENCODING;
            }
            OTHER
        }
        _ => OTHER,
    }
}

/// What a line of a field section is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Shape {
    /// `field-name ":" OWS field-value OWS` (`RecvFieldLine`).
    Field,
    /// `token RWS ":" ...` with no CR: whitespace between the name and the
    /// colon (RFC 9112 5.1; `hasWsBeforeColon`).
    WsBeforeColon,
    /// The line starts with SP or HTAB (`startsWs`): an obs-fold
    /// continuation, or whitespace after the start-line.
    Continuation,
    /// Anything else.
    Bad,
}

/// One line of a field section, `section[row.start..row.end]` (RFC 9112 5,
/// RFC 9110 5.5; `RecvFieldLine` with NUL, other control characters and a
/// bare CR refused). Records the name and the value in `row`.
pub(super) fn field_line(section: &[u8], row: &mut Row) -> Shape {
    let start = row.start as usize;
    let end = row.end as usize;
    let line = part(section, 0, end);
    let first = at(line, start);
    if (first == b' ' as u16) | (first == b'\t' as u16) {
        return Shape::Continuation;
    }
    let name_end = start.wrapping_add(leading_short::<Token>(tail(line, start)));
    if name_end == start {
        return Shape::Bad;
    }
    let after = at(line, name_end);
    if after != b':' as u16 {
        let colon = name_end.wrapping_add(spaces(line, name_end));
        if (colon != name_end) & (at(line, colon) == b':' as u16) & !row.bare_cr {
            return Shape::WsBeforeColon;
        }
        return Shape::Bad;
    }
    if !row.clean {
        return Shape::Bad;
    }
    let value = name_end.wrapping_add(1);
    let value_start = value.wrapping_add(spaces(line, value));
    row.name_end = name_end as u32;
    row.value_start = value_start as u32;
    row.value_end = trimmed(line, value_start, end) as u32;
    row.known = known_name(part(line, start, name_end));
    Shape::Field
}

/// A place in a combined field value (`combinedValue`): the values of the
/// lines of one name, in order, with a comma between two lines. Tokens
/// never cross a line (a comma is no tchar); quoted strings can.
#[derive(Clone, Copy, Debug)]
pub(super) struct Cursor {
    pub(super) at: usize,
    end: usize,
    /// The row of the next line, plus one; zero when this is the last.
    next: usize,
}

/// The value 256 stands for the end of the combined value.
const END: u16 = 256;

impl Cursor {
    /// The start of the combined value whose first line is row `first`
    /// plus one.
    pub(super) fn new(rows: &[Row], first: usize) -> Self {
        let mut cursor = Cursor {
            at: 0,
            end: 0,
            next: first,
        };
        cursor.line(rows);
        cursor
    }

    /// Moves to the start of the next line's value.
    fn line(&mut self, rows: &[Row]) {
        if self.next == 0 {
            return;
        }
        let line = row(rows, self.next.wrapping_sub(1));
        self.at = line.value_start as usize;
        self.end = line.value_end as usize;
        self.next = line.next as usize;
    }

    /// The octet here: a value's octet, the comma between two lines, or
    /// `END`.
    #[inline]
    pub(super) fn peek(&self, section: &[u8]) -> u16 {
        if self.at < self.end {
            return at(section, self.at);
        }
        if self.next != 0 {
            return b',' as u16;
        }
        END
    }

    /// Moves past the octet here.
    #[inline]
    pub(super) fn bump(&mut self, rows: &[Row]) {
        if self.at < self.end {
            self.at = self.at.wrapping_add(1);
            return;
        }
        if self.next != 0 {
            self.line(rows);
        }
    }

    /// Moves past `OWS = *( SP / HTAB )` (`OWS`); gives whether there was
    /// any.
    fn ows(&mut self, section: &[u8]) -> bool {
        let count = spaces(part(section, 0, self.end), self.at);
        self.at = self.at.wrapping_add(count);
        count != 0
    }

    /// Moves past the longest `token = 1*tchar` (`token`); gives where it
    /// started and ended in the section, the same place when there is no
    /// token here.
    pub(super) fn token(&mut self, section: &[u8]) -> (usize, usize) {
        let start = self.at;
        let count = leading_short::<Token>(part(section, start, self.end));
        self.at = start.wrapping_add(count);
        (start, self.at)
    }

    /// Moves past `quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE`
    /// (RFC 9110 5.6.4; `QuotedString`); gives whether one was here.
    fn quoted_string(&mut self, section: &[u8], rows: &[Row]) -> bool {
        if self.peek(section) != b'"' as u16 {
            return false;
        }
        self.bump(rows);
        let mut closed = false;
        let mut going = true;
        while going {
            let byte = self.peek(section);
            self.bump(rows);
            if byte == b'"' as u16 {
                closed = true;
                going = false;
            } else if byte == b'\\' as u16 {
                let pair = self.peek(section);
                self.bump(rows);
                going = (pair != END) & is_pair(pair as u8);
            } else {
                going = (byte != END) & is_qdtext(byte as u8);
            }
        }
        closed
    }

    /// Moves past `token / quoted-string` (`TokenOrQuoted`); gives whether
    /// one was here.
    fn token_or_quoted(&mut self, section: &[u8], rows: &[Row]) -> bool {
        if self.peek(section) == b'"' as u16 {
            return self.quoted_string(section, rows);
        }
        let (start, end) = self.token(section);
        end != start
    }

    /// Moves past `OWS ";" OWS` when it is here (the lead of a parameter);
    /// stays put otherwise. Gives whether it moved.
    fn semicolon(&mut self, section: &[u8]) -> bool {
        let mut ahead = *self;
        ahead.ows(section);
        if ahead.peek(section) != b';' as u16 {
            return false;
        }
        ahead.at = ahead.at.wrapping_add(1);
        ahead.ows(section);
        *self = ahead;
        true
    }
}

/// qdtext: HTAB, SP, %x21, %x23-5B, %x5D-7E or obs-text (`isQdtext`).
#[inline]
fn is_qdtext(byte: u8) -> bool {
    (byte == b'\t') | ((byte >= b' ') & (byte != 0x7f) & (byte != b'"') & (byte != b'\\'))
}

/// The octet of a quoted-pair: HTAB, SP, VCHAR or obs-text
/// (`isQuotedPairChar`).
#[inline]
fn is_pair(byte: u8) -> bool {
    (byte == b'\t') | ((byte >= b' ') & (byte != 0x7f))
}

/// One member of a list field: reads itself at the cursor.
pub(super) trait Member {
    /// Reads one element at the cursor, which is not at a comma, at
    /// whitespace or at the end. Gives whether an element was here.
    fn member(&mut self, section: &[u8], rows: &[Row], cursor: &mut Cursor) -> bool;
}

/// `#element` over the combined value whose first line is row `first` plus
/// one. As a recipient reads it: `[ element ] *( OWS "," OWS [ element ] )`
/// (RFC 9110 5.6.1.2; `RecipientList`). As a sender writes it (`sender`):
/// `[ element *( OWS "," OWS element ) ]`, with no empty element (RFC 9110
/// 5.6.1.1; `SenderList`). Gives whether the value is such a list.
pub(super) fn list<M: Member>(
    section: &[u8],
    rows: &[Row],
    first: usize,
    members: &mut M,
    sender: bool,
) -> bool {
    let mut cursor = Cursor::new(rows, first);
    let mut valid = true;
    // No element was read yet.
    let mut none = true;
    // An element may stand here: at the start, or after a comma.
    let mut open = true;
    // Whitespace here must lead to a comma: at the start, or after an
    // element. After a comma it may also lead to an element or the end.
    let mut bound = true;
    let mut going = true;
    while going {
        let space = cursor.ows(section);
        let byte = cursor.peek(section);
        let loose = !(space & bound);
        if byte == END {
            going = false;
            // A sender's list ends after an element, or is empty.
            valid = loose & (!sender | !open | none);
        } else if byte == b',' as u16 {
            cursor.bump(rows);
            // A sender's comma follows an element.
            valid = !(sender & open);
            going = valid;
            open = true;
            bound = false;
        } else {
            none = false;
            if open & loose {
                valid = members.member(section, rows, &mut cursor);
            } else {
                valid = false;
            }
            going = valid;
            open = false;
            bound = true;
        }
    }
    valid
}

/// `Connection = #connection-option`, `connection-option = token` (RFC 9110
/// 7.6.1; `ConnectionValue`, `hasConnectionOption`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Connection {
    /// The value is a list of tokens, or there is no Connection field.
    pub(super) valid: bool,
    pub(super) close: bool,
    pub(super) keep_alive: bool,
    pub(super) upgrade: bool,
}

struct Options {
    close: bool,
    keep_alive: bool,
    upgrade: bool,
}

impl Member for Options {
    fn member(&mut self, section: &[u8], _rows: &[Row], cursor: &mut Cursor) -> bool {
        let (start, end) = cursor.token(section);
        let option = part(section, start, end);
        if same(option, b"close") {
            self.close = true;
        }
        if same(option, b"keep-alive") {
            self.keep_alive = true;
        }
        if same(option, b"upgrade") {
            self.upgrade = true;
        }
        end != start
    }
}

/// The Connection field whose first line is row `first` plus one; zero
/// when the section has none.
pub(super) fn connection(section: &[u8], rows: &[Row], first: usize, sender: bool) -> Connection {
    let mut options = Options {
        close: false,
        keep_alive: false,
        upgrade: false,
    };
    if first == 0 {
        return Connection {
            valid: true,
            close: false,
            keep_alive: false,
            upgrade: false,
        };
    }
    let valid = list(section, rows, first, &mut options, sender);
    Connection {
        valid,
        close: valid & options.close,
        keep_alive: valid & options.keep_alive,
        upgrade: valid & options.upgrade,
    }
}

struct Protocols {
    count: usize,
}

impl Member for Protocols {
    /// `protocol = protocol-name [ "/" protocol-version ]`, both tokens
    /// (RFC 9110 7.8; `protocol`).
    fn member(&mut self, section: &[u8], rows: &[Row], cursor: &mut Cursor) -> bool {
        let (start, end) = cursor.token(section);
        if end == start {
            return false;
        }
        self.count = self.count.wrapping_add(1);
        if cursor.peek(section) != b'/' as u16 {
            return true;
        }
        cursor.bump(rows);
        let (version, version_end) = cursor.token(section);
        version_end != version
    }
}

/// Whether the Upgrade field whose first line is row `first` plus one
/// names a protocol: `Upgrade = #protocol` with a member (RFC 9110 7.8;
/// `UpgradeValue`, `upgradeList`). `first` is zero when the section has no
/// Upgrade field.
pub(super) fn upgrade(section: &[u8], rows: &[Row], first: usize) -> bool {
    if first == 0 {
        return false;
    }
    let mut protocols = Protocols { count: 0 };
    list(section, rows, first, &mut protocols, false) & (protocols.count != 0)
}

/// `Transfer-Encoding = #transfer-coding` (RFC 9112 6.1;
/// `TransferEncodingValue`).
#[derive(Clone, Copy, Debug)]
pub(super) struct TransferEncoding {
    /// The value is a list of transfer codings.
    pub(super) valid: bool,
    /// The last coding is chunked (`chunkedFinal`).
    pub(super) chunked_final: bool,
    /// Codings in the list.
    pub(super) count: usize,
    /// Codings named chunked.
    pub(super) chunked: usize,
    /// A coding named chunked has parameters (`chunkedHasParams`).
    pub(super) chunked_params: bool,
    /// A compression coding has parameters (`compressionHasParams`).
    pub(super) compression_params: bool,
}

/// Whether `name` is a compression coding: compress, x-compress, deflate,
/// gzip or x-gzip (RFC 9112 7.2; `isCompressionCoding`).
fn compression(name: &[u8]) -> bool {
    same(name, b"compress")
        | same(name, b"x-compress")
        | same(name, b"deflate")
        | same(name, b"gzip")
        | same(name, b"x-gzip")
}

struct Codings {
    /// Read as a sender writes: no BWS around the "=" of a parameter (RFC
    /// 9110 5.6.3).
    sender: bool,
    count: usize,
    chunked: usize,
    last_chunked: bool,
    chunked_params: bool,
    compression_params: bool,
}

/// `transfer-parameter = token BWS "=" BWS ( token / quoted-string )` at
/// the cursor (RFC 9110 10.1.4; `TransferParameter`). A sender writes no
/// BWS.
fn transfer_parameter(section: &[u8], rows: &[Row], cursor: &mut Cursor, sender: bool) -> bool {
    let (start, end) = cursor.token(section);
    if end == start {
        return false;
    }
    let before = cursor.ows(section);
    if cursor.peek(section) != b'=' as u16 {
        return false;
    }
    cursor.bump(rows);
    let after = cursor.ows(section);
    if sender & (before | after) {
        return false;
    }
    cursor.token_or_quoted(section, rows)
}

impl Member for Codings {
    /// `transfer-coding = token *( OWS ";" OWS transfer-parameter )` (RFC
    /// 9110 10.1.4; `TransferCodingParse`).
    fn member(&mut self, section: &[u8], rows: &[Row], cursor: &mut Cursor) -> bool {
        let (start, end) = cursor.token(section);
        if end == start {
            return false;
        }
        let name = part(section, start, end);
        let chunked = same(name, b"chunked");
        let compressed = compression(name);
        let mut params = false;
        let mut valid = true;
        let mut going = true;
        while going {
            going = cursor.semicolon(section);
            if going {
                params = true;
                valid = transfer_parameter(section, rows, cursor, self.sender);
                going = valid;
            }
        }
        self.count = self.count.wrapping_add(1);
        self.last_chunked = chunked;
        self.compression_params |= compressed & params;
        if chunked {
            self.chunked = self.chunked.wrapping_add(1);
            self.chunked_params |= params;
        }
        valid
    }
}

/// The Transfer-Encoding field whose first line is row `first` plus one.
pub(super) fn transfer_encoding(
    section: &[u8],
    rows: &[Row],
    first: usize,
    sender: bool,
) -> TransferEncoding {
    let mut codings = Codings {
        sender,
        count: 0,
        chunked: 0,
        last_chunked: false,
        chunked_params: false,
        compression_params: false,
    };
    let valid = list(section, rows, first, &mut codings, sender);
    TransferEncoding {
        valid,
        chunked_final: valid & codings.last_chunked,
        count: codings.count,
        chunked: codings.chunked,
        chunked_params: valid & codings.chunked_params,
        compression_params: valid & codings.compression_params,
    }
}

/// `Expect = #expectation` (RFC 9110 10.1.1; `hasExpect100`,
/// `hasOtherExpectation`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Expect {
    /// The value is a list of expectations, or there is no Expect field.
    pub(super) valid: bool,
    /// A member is "100-continue".
    pub(super) continue_100: bool,
    /// A member is something else.
    pub(super) other: bool,
}

struct Expectations {
    continue_100: bool,
    other: bool,
}

impl Member for Expectations {
    /// `expectation = token [ "=" ( token / quoted-string ) parameters ]`,
    /// `parameters = *( OWS ";" OWS [ parameter ] )`, `parameter = token
    /// "=" ( token / quoted-string )` (RFC 9110 10.1.1, 5.6.6;
    /// `expectation`).
    fn member(&mut self, section: &[u8], rows: &[Row], cursor: &mut Cursor) -> bool {
        let (start, end) = cursor.token(section);
        if end == start {
            return false;
        }
        if cursor.peek(section) != b'=' as u16 {
            if same(part(section, start, end), b"100-continue") {
                self.continue_100 = true;
            } else {
                self.other = true;
            }
            return true;
        }
        self.other = true;
        cursor.bump(rows);
        let mut valid = cursor.token_or_quoted(section, rows);
        let mut going = valid;
        while going {
            going = cursor.semicolon(section);
            if going {
                let (name, name_end) = cursor.token(section);
                if name_end != name {
                    if cursor.peek(section) == b'=' as u16 {
                        cursor.bump(rows);
                        valid = cursor.token_or_quoted(section, rows);
                    } else {
                        valid = false;
                    }
                    going = valid;
                }
            }
        }
        valid
    }
}

/// The Expect field whose first line is row `first` plus one; zero when
/// the section has none.
pub(super) fn expect(section: &[u8], rows: &[Row], first: usize, sender: bool) -> Expect {
    let mut members = Expectations {
        continue_100: false,
        other: false,
    };
    if first == 0 {
        return Expect {
            valid: true,
            continue_100: false,
            other: false,
        };
    }
    let valid = list(section, rows, first, &mut members, sender);
    Expect {
        valid,
        continue_100: valid & members.continue_100,
        other: valid & members.other,
    }
}

/// What the Content-Length lines of a message without Transfer-Encoding
/// come to (RFC 9112 6.3 item 5, RFC 9110 8.6; `ClResult`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ContentLength {
    /// No Content-Length line.
    Absent,
    /// One line holding `1*DIGIT`, of this value.
    Value(u64),
    /// One line holding `1*DIGIT`, of a value over the largest content the
    /// reader takes.
    Exceeds,
    /// A list of two or more members of one value, which the strict
    /// recipient refuses (`repeatedCl = reject`).
    Repeated,
    /// Anything else.
    Invalid,
}

/// The digits of a Content-Length member without their leading zeros.
#[derive(Clone, Copy)]
struct Digits {
    start: usize,
    end: usize,
}

/// `1*DIGIT` at `from` in `line`; gives its end and the digits that carry
/// its value, or nothing when no digit is here.
fn decimal(line: &[u8], from: usize) -> Option<(usize, Digits)> {
    let mut end = from;
    let mut start = from;
    let mut zeros = true;
    let mut going = true;
    while going {
        let byte = at(line, end);
        going = (byte < 256) & (byte.wrapping_sub(48) < 10);
        if going {
            end = end.wrapping_add(1);
            if zeros & (byte == b'0' as u16) {
                start = end;
            } else {
                zeros = false;
            }
        }
    }
    if end == from {
        return None;
    }
    Some((end, Digits { start, end }))
}

/// Whether two runs of digits without leading zeros have the same value.
fn same_value(section: &[u8], a: Digits, b: Digits) -> bool {
    super::class::exact(part(section, a.start, a.end), part(section, b.start, b.end))
}

/// The value of digits without leading zeros, when it is at most `most`.
fn value(section: &[u8], digits: Digits, most: u64) -> Option<u64> {
    let mut numeral = super::numeral::Numeral::new(most);
    let taken = numeral.decimal(part(section, digits.start, digits.end));
    let _ = taken;
    match numeral.amount() {
        super::numeral::Amount::Value(n) => Some(n),
        super::numeral::Amount::Empty => Some(0),
        super::numeral::Amount::Exceeds => None,
    }
}

/// The Content-Length field whose first line is row `first` plus one
/// (`ContentLength`): `Content-Length = 1*DIGIT`, or a list
/// `#( 1*DIGIT )` whose members all have one value. A member holds no
/// comma, so the list is read line by line, with the comma between two
/// lines. Values compare as numbers of any size. `most` is the largest
/// value kept.
pub(super) fn content_length(
    section: &[u8],
    rows: &[Row],
    first: usize,
    most: u64,
) -> ContentLength {
    if first == 0 {
        return ContentLength::Absent;
    }
    let mut next = first;
    let mut lines = 0usize;
    let mut members = 0usize;
    let mut valid = true;
    let mut equal = true;
    // The first member is the whole of its line.
    let mut whole = false;
    let mut kept = Digits { start: 0, end: 0 };
    // As in `list`.
    let mut open = true;
    let mut bound = true;
    while valid & (next != 0) {
        let found = row(rows, next.wrapping_sub(1));
        let start = found.value_start as usize;
        let end = found.value_end as usize;
        next = found.next as usize;
        lines = lines.wrapping_add(1);
        let line = part(section, 0, end);
        let mut here = start;
        while valid & (here < end) {
            let gap = spaces(line, here);
            let from = here.wrapping_add(gap);
            let loose = (gap == 0) | !bound;
            if at(line, from) == b',' as u16 {
                here = from.wrapping_add(1);
                open = true;
                bound = false;
            } else if open & loose {
                match decimal(line, from) {
                    Some((stop, digits)) => {
                        if members == 0 {
                            kept = digits;
                            whole = (from == start) & (stop == end);
                        } else {
                            equal &= same_value(section, kept, digits);
                        }
                        members = members.wrapping_add(1);
                        here = stop;
                        open = false;
                        bound = true;
                    }
                    None => valid = false,
                }
            } else {
                valid = false;
            }
        }
        // The comma between this line and the next.
        open = true;
        bound = false;
    }
    if !valid | (members == 0) | !equal {
        return ContentLength::Invalid;
    }
    if (lines == 1) & (members == 1) & whole {
        return match value(section, kept, most) {
            Some(n) => ContentLength::Value(n),
            None => ContentLength::Exceeds,
        };
    }
    ContentLength::Repeated
}

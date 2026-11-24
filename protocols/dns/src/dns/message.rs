//! DNS message headers, questions, records, and compression.
//!
//! Names and record data remain spans in bytes held by the caller
//! (RFC 1035 and RFC 3596).
//! Compression history contains suffix lengths at label positions, never
//! wire bytes. Only the fourteen bit pointer address space needs retained history.

use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name as ViewName, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;
use fictionet_pz::network_endian::U16;
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// DNS wire parsing or emission error.
pub enum Error {
    /// A message to write has the reserved Z bit set (RFC 1035 section
    /// 4.1.1: "Must be zero in all queries and responses").
    Flags,
    /// A name had an invalid label or exceeded the expanded length limit.
    Name,
    /// A compression pointer did not refer to a valid earlier suffix.
    Pointer,
    /// A length or count could not be represented.
    Length,
    /// Record data did not match its declared type and length.
    Rdata,
    /// A layout error in the surrounding wire fields.
    Shape(Flaw),
    /// An OPT record breaks a rule of its own (RFC 6891 section 7: a
    /// problem in the OPT record itself).
    Opt(OptFault),
    /// A message to write breaks a rule that binds senders only (the
    /// spec's `SenderRules`): a receiver reads such a message as it is.
    Sender(SenderFault),
}

/// The rules a sent message must keep that a received one need not, the
/// spec's `SenderRules` beyond Z (`Error::Flags`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SenderFault {
    /// A record's TTL has its sign bit set: "a TTL value is an unsigned
    /// number, with a minimum value of 0, and a maximum value of
    /// 2147483647" (RFC 2181 section 8).
    Ttl,
    /// A record has a TYPE only a question may carry, 251 to 255 (IXFR,
    /// AXFR, MAILB, MAILA and `*`; RFC 1035 3.2.3).
    QueryOnlyType,
    /// A record has CLASS ANY (255) and is not a TSIG or SIG(0) record in
    /// the additional section: 255 is a QCLASS (RFC 1035 3.2.5), and the
    /// meta-RRs RFC 6891 6.1.1 names are the only records sent with it.
    AnyClass,
    /// A TSIG record (TYPE 250) outside the additional section, or with a
    /// CLASS other than ANY or a TTL other than 0 (RFC 8945 4.1, 4.2).
    Tsig,
    /// A record follows a TSIG or SIG(0) record in the additional section:
    /// those "be the last in the additional section" (RFC 6891 6.1.1).
    NotLast,
    /// The OPT record's Z flags are not zero: "Set to zero by senders"
    /// (RFC 6891 6.1.4).
    OptFlags,
    /// The OPT record carries option code 65535, "Reserved for future
    /// expansion" (RFC 6891 section 9).
    OptionCode,
    /// The 12-bit RCODE is not one the sender may send: a query carries 0
    /// (RFC 1035 4.1.1: RCODE "is set as part of responses"); a response
    /// carries 0 to 6, NOTAUTH 9 (RFC 8945 5.2), or BADVERS 16 with an OPT
    /// record (RFC 6891 6.1.3, 9).
    Rcode,
    /// More than one question with OPCODE 0: "A DNS message with OPCODE
    /// = 0 MUST NOT include a QDCOUNT parameter whose value is greater
    /// than 1" (RFC 9619 section 4).
    Questions,
}

/// The ways an OPT record is malformed, the spec's `DecodeError` cases
/// that `DecodeError.isOptProblem` names (RFC 6891 sections 6.1.1, 6.1.2
/// and 7). A server answers each with FORMERR and an OPT record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptFault {
    /// OPT in the answer or authority section: it "can only be added to
    /// the additional data section" (6.1.1).
    OutsideAdditional,
    /// An owner other than the root: NAME "MUST be 0 (root domain)"
    /// (6.1.2).
    NameNotRoot,
    /// A second OPT record (6.1.1).
    Multiple,
    /// An option that runs past the OPT RDATA (6.1.2).
    OptionPastEnd,
}

impl From<Flaw> for Error {
    fn from(value: Flaw) -> Self {
        Self::Shape(value)
    }
}

/// The twelve header octets as sent (RFC 1035 section 4.1.1). The reserved
/// Z bit is read as it is: RFC 1035 section 4.1.1 and RFC 6895 section 2
/// bind senders, and `Message::emitter` keeps it zero.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Header {
    /// Transaction identifier.
    pub id: U16,
    /// Message flags and response status.
    pub flags: U16,
    /// Number of entries in the question section.
    pub questions: U16,
    /// Number of records in the answer section.
    pub answers: U16,
    /// Number of records in the authority section.
    pub authorities: U16,
    /// Number of records in the additional section.
    pub additionals: U16,
}

impl Header {
    /// The header of the six fields.
    #[inline]
    #[must_use]
    pub const fn new(
        id: u16,
        flags: u16,
        questions: u16,
        answers: u16,
        authorities: u16,
        additionals: u16,
    ) -> Self {
        Self {
            id: U16::new(id),
            flags: U16::new(flags),
            questions: U16::new(questions),
            answers: U16::new(answers),
            authorities: U16::new(authorities),
            additionals: U16::new(additionals),
        }
    }

    // Each field of the header written at `at`, as a view shows it.
    fn show<V: View>(&self, at: usize, view: &mut V) {
        view.open(
            ViewName::Is("header"),
            Span {
                start: at,
                end: at.saturating_add(12),
            },
        );
        show_u16(view, "id", at, self.id);
        show_u16(view, "flags", at.saturating_add(2), self.flags);
        show_u16(view, "questions", at.saturating_add(4), self.questions);
        show_u16(view, "answers", at.saturating_add(6), self.answers);
        show_u16(view, "authorities", at.saturating_add(8), self.authorities);
        show_u16(view, "additionals", at.saturating_add(10), self.additionals);
        view.close();
    }
}

// A two-octet field at `at`, as a view shows it.
fn show_u16<V: View>(view: &mut V, name: &'static str, at: usize, value: U16) {
    view.field(
        ViewName::Is(name),
        Span {
            start: at,
            end: at.saturating_add(2),
        },
        Value::Number(u128::from(value.get())),
    );
}

/// Internet A RDATA, in network order (RFC 1035 section 3.4.1).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct A {
    /// IPv4 address octets.
    pub address: [u8; 4],
}

/// Internet AAAA RDATA, in network order (RFC 3596 section 2.2).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Aaaa {
    /// IPv6 address octets.
    pub address: [u8; 16],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Encoded domain name in the caller's message, which can contain pointers.
pub struct Name {
    /// Span of the encoded name, including its root label or final pointer.
    pub wire: Span,
}

impl Name {
    /// Reads after a borrowed prefix, the octets of the message before the
    /// name. A pointer in the name names a suffix that starts in the prefix
    /// (RFC 1035 4.1.4), checked by `suffix_length` when the pointer is
    /// read: only that suffix is walked, never the whole prefix.
    #[must_use]
    pub const fn parser(prefix: &[u8]) -> ReadName<'_> {
        ReadName {
            prefix,
            scan: NameScan::new(prefix.len(), Compressed::Allowed),
            offset: prefix.len(),
            done: false,
            out: None,
        }
    }

    /// Writes the name with every label in line. A pointer in `bytes` means
    /// an offset in `bytes`, so copying it would name something else
    /// wherever the copy lands (RFC 1035 4.1.4).
    ///
    /// # Errors
    ///
    /// Returns an error if the span, label lengths, or compression pointers are invalid.
    pub fn emitter<'a>(
        &self,
        bytes: &'a [u8],
        scratch: &'a mut Scratch,
    ) -> Result<WriteName<'a>, Error> {
        name_field(*self, bytes)?;
        scratch.chains.build(bytes, self.wire.start);
        let scratch: &'a Scratch = scratch;
        let chains = &scratch.chains;
        let (_, end) = name_size(bytes, chains, self.wire.start, self.wire.end)?;
        if end != self.wire.end {
            return Err(Flaw::Cut.into());
        }
        Ok(WriteName {
            bytes,
            chains,
            cursor: Cursor::new(self.wire.start, self.wire.end),
            current: None,
            at: 0,
        })
    }

    /// Expands a validated name without copying labels or folding case.
    ///
    /// # Errors
    ///
    /// Returns an error if the span does not enclose one valid encoded name.
    pub fn labels<'a>(&self, bytes: &'a [u8]) -> Result<Labels<'a>, Error> {
        self.wire.of(bytes).ok_or(Flaw::Span)?;
        let (_, end) = suffix_length(bytes, self.wire.start, self.wire.end)?;
        if end != self.wire.end {
            return Err(Flaw::Cut.into());
        }
        Ok(Labels {
            bytes,
            at: self.wire.start,
            limit: self.wire.end,
            done: false,
        })
    }
}

/// Label slices borrow the owner's message, including compressed suffixes.
pub struct Labels<'a> {
    bytes: &'a [u8],
    at: usize,
    limit: usize,
    done: bool,
}

impl<'a> Iterator for Labels<'a> {
    type Item = &'a [u8];
    fn next(&mut self) -> Option<Self::Item> {
        let mut found = false;
        let mut begin = 0;
        let mut end = 0;
        while !self.done && !found {
            match (self.bytes.get(self.at), self.at.checked_add(1)) {
                (Some(&tag), Some(next)) => {
                    if tag == 0 {
                        self.done = true;
                    } else if tag & 0xc0 == 0xc0 {
                        match self.bytes.get(next) {
                            Some(&low) => {
                                let target =
                                    usize::from(u16::from(tag & 0x3f) << 8 | u16::from(low));
                                if target < 12 || target >= self.at || target >= self.limit {
                                    self.done = true;
                                } else {
                                    self.limit = self.at;
                                    self.at = target;
                                }
                            }
                            None => self.done = true,
                        }
                    } else {
                        match next.checked_add(usize::from(tag)) {
                            Some(after) if tag & 0xc0 == 0 && after <= self.limit => {
                                begin = next;
                                end = after;
                                self.at = after;
                                found = true;
                            }
                            _ => self.done = true,
                        }
                    }
                }
                _ => self.done = true,
            }
        }
        if found {
            self.bytes.get(begin..end)
        } else {
            None
        }
    }
}

// Validation for borrowed emitter fields. The returned end is the encoded
// end; the length includes the root and all expanded labels.
fn suffix_length(bytes: &[u8], mut at: usize, mut limit: usize) -> Result<(u8, usize), Error> {
    let mut start = at;
    let mut length = 0u8;
    // An encoded end is positive, even for a name with only the root label.
    let mut encoded_end = 0;
    loop {
        if at >= limit {
            return Err(Error::Pointer);
        }
        let Some(&tag) = bytes.get(at) else {
            return Err(Error::Pointer);
        };
        let next = at.checked_add(1).ok_or(Error::Length)?;
        match tag & 0xc0 {
            0 => {
                let (size, after) = suffix_label(bytes, next, limit, tag, length)?;
                if tag == 0 {
                    let end = if encoded_end == 0 { after } else { encoded_end };
                    return Ok((size, end));
                }
                length = size;
                at = after;
            }
            0xc0 => {
                let (target, end) = suffix_pointer(bytes, tag, next, limit, start, encoded_end)?;
                encoded_end = end;
                limit = start;
                start = target;
                at = target;
            }
            _ => return Err(Error::Name),
        }
    }
}

// A pointer in a suffix, its second octet at `next`: the offset it names,
// and where the field's in-line octets end (the first pointer's end).
#[cold]
#[inline(never)]
fn suffix_pointer(
    bytes: &[u8],
    tag: u8,
    next: usize,
    limit: usize,
    start: usize,
    encoded_end: usize,
) -> Result<(usize, usize), Error> {
    if next >= limit {
        return Err(Error::Pointer);
    }
    let Some(&low) = bytes.get(next) else {
        return Err(Error::Pointer);
    };
    let target = usize::from(u16::from(tag & 0x3f) << 8 | u16::from(low));
    if target < 12 || target >= start {
        return Err(Error::Pointer);
    }
    if encoded_end == 0 {
        return Ok((target, next.checked_add(1).ok_or(Error::Length)?));
    }
    Ok((target, encoded_end))
}

fn suffix_label(
    bytes: &[u8],
    next: usize,
    limit: usize,
    tag: u8,
    length: u8,
) -> Result<(u8, usize), Error> {
    let size = u16::from(length) + u16::from(tag) + 1;
    let after = next.checked_add(usize::from(tag)).ok_or(Error::Length)?;
    if size > 255 {
        return Err(Error::Name);
    }
    if after > limit || bytes.get(next..after).is_none() {
        return Err(Error::Pointer);
    }
    Ok((size as u8, after))
}

/// Endpoints of compression pointer chains in the borrowed message.
///
/// A pointer may lead to a name field that is itself only a pointer (each is a prior
/// occurrence), so such runs have no length bound. For each position in the
/// fourteen-bit pointer window that starts a run, `last` holds the run's
/// last pointer, whose target starts with a label or the root; 0 marks a
/// run that breaks a pointer rule. One forward pass builds it: every target
/// is earlier than its pointer, so its entry is already there.
///
/// A table is built once and rebuilt over each new message: a pass writes
/// only the positions before its message's end and reads nothing at or after
/// that end, so rebuilding over a short message costs its length, not the
/// table's size.
pub struct Chains {
    last: [u16; 16384],
    // The end of the positions the last pass wrote; later ones read as 0.
    stop: usize,
}

impl Chains {
    /// The entries for the positions before `end`.
    #[must_use]
    pub fn new(bytes: &[u8], end: usize) -> Self {
        let mut chains = Self::empty();
        chains.build(bytes, end);
        chains
    }

    /// A table with no entries.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            last: [0; 16384],
            stop: 0,
        }
    }

    /// Replaces the entries with those for the positions of `bytes` before
    /// `end`.
    pub fn build(&mut self, bytes: &[u8], end: usize) {
        self.stop = 0;
        self.extend(bytes, end);
    }

    /// Adds the entries for the positions of `bytes` from the last one
    /// built up to `end`, the same `bytes` the table was built over.
    fn extend(&mut self, bytes: &[u8], end: usize) {
        let mut stop = bytes.len();
        if end < stop {
            stop = end;
        }
        if 16384 < stop {
            stop = 16384;
        }
        if stop <= self.stop {
            return;
        }
        let mut at = if self.stop < 12 { 12 } else { self.stop };
        while at < stop {
            let entry = self.entry(bytes, at);
            if let Some(slot) = self.last.get_mut(at) {
                *slot = entry;
            }
            at += 1;
        }
        self.stop = stop;
    }

    // The entry for `at`, from the entries of earlier positions. The run's
    // rules are the ones `suffix_length` applies pointer by pointer: each
    // target is at or after 12 and before the pointer that leads to it, and
    // a target holding a pointer has both its octets before that pointer.
    fn entry(&self, bytes: &[u8], at: usize) -> u16 {
        let Some(target) = pointer(bytes, at) else {
            return 0;
        };
        if target < 12 {
            return 0;
        }
        if target >= at {
            return 0;
        }
        if pointer(bytes, target).is_none() {
            return at as u16;
        }
        if target + 1 >= at {
            return 0;
        }
        match self.last.get(target) {
            Some(&last) => last,
            None => 0,
        }
    }

    fn last(&self, at: usize) -> usize {
        if at >= self.stop {
            return 0;
        }
        match self.last.get(at) {
            Some(&last) => usize::from(last),
            None => 0,
        }
    }
}

/// The target of the pointer whose two octets start at `at`, if they do.
fn pointer(bytes: &[u8], at: usize) -> Option<usize> {
    let Some(&tag) = bytes.get(at) else {
        return None;
    };
    if tag & 0xc0 != 0xc0 {
        return None;
    }
    let Some(&low) = bytes.get(at + 1) else {
        return None;
    };
    Some(usize::from(tag & 0x3f) * 256 + usize::from(low))
}

/// Walks one borrowed name field, giving each label (with its length octet)
/// and then the root octet as a span of the borrowed bytes. Writing those
/// spans one after another writes the name with no pointer, so the name
/// means the same wherever it lands. The pointer rules are `suffix_length`'s:
/// a pointer's target is at or after 12 and before the start of the run of
/// labels the pointer ends, and the run it leads to ends where that one
/// began. `Chains` crosses a run of pointers in one move.
#[derive(Clone, Copy)]
struct Cursor {
    at: usize,
    start: usize,
    limit: usize,
    size: usize,
    inline: bool,
    end: usize,
    done: bool,
}

impl Cursor {
    const fn new(start: usize, limit: usize) -> Self {
        Self {
            at: start,
            start,
            limit,
            size: 0,
            inline: true,
            end: start,
            done: false,
        }
    }

    /// The next label or the root, or None after the root.
    #[inline]
    fn next(&mut self, bytes: &[u8], chains: &Chains) -> Result<Option<Span>, Error> {
        if self.done {
            return Ok(None);
        }
        if let Some(&tag) = bytes.get(self.at)
            && tag & 0xc0 == 0xc0
        {
            self.jump(bytes, chains)?;
        }
        self.literal(bytes)
    }

    // Moves past a pointer at `at` to the labels it stands for.
    #[inline(never)]
    fn jump(&mut self, bytes: &[u8], chains: &Chains) -> Result<(), Error> {
        let Some(target) = pointer(bytes, self.at) else {
            return Ok(());
        };
        if self.at >= self.limit {
            return Err(Error::Pointer);
        }
        if self.limit - self.at < 2 {
            return Err(Error::Pointer);
        }
        if target < 12 {
            return Err(Error::Pointer);
        }
        if target >= self.start {
            return Err(Error::Pointer);
        }
        if self.inline {
            self.inline = false;
            self.end = self.at + 2;
        }
        if pointer(bytes, target).is_none() {
            self.limit = self.start;
            self.start = target;
            self.at = target;
            return Ok(());
        }
        if target + 1 >= self.start {
            return Err(Error::Pointer);
        }
        let last = chains.last(target);
        if last == 0 {
            return Err(Error::Pointer);
        }
        let Some(first) = pointer(bytes, last) else {
            return Err(Error::Pointer);
        };
        if first >= last {
            return Err(Error::Pointer);
        }
        self.limit = last;
        self.start = first;
        self.at = first;
        Ok(())
    }

    // The label or root at `at`, which holds no pointer.
    fn literal(&mut self, bytes: &[u8]) -> Result<Option<Span>, Error> {
        if self.at >= self.limit {
            return Err(Flaw::Cut.into());
        }
        let Some(&tag) = bytes.get(self.at) else {
            return Err(Flaw::Cut.into());
        };
        if tag & 0xc0 != 0 {
            return Err(Error::Name);
        }
        let width = usize::from(tag) + 1;
        if self.limit - self.at < width {
            return Err(Flaw::Cut.into());
        }
        // The label lies in `bytes` as well as in its run, so the span
        // written is the label itself.
        if bytes.len() - self.at < width {
            return Err(Flaw::Cut.into());
        }
        if 255 - self.size < width {
            return Err(Error::Name);
        }
        let span = Span {
            start: self.at,
            end: self.at + width,
        };
        self.size += width;
        self.at = span.end;
        if tag == 0 {
            self.done = true;
            if self.inline {
                self.inline = false;
                self.end = span.end;
            }
        }
        Ok(Some(span))
    }
}

/// The expanded length of the name field at `start`, whose in-line octets
/// end by `limit`, and where they end.
fn name_size(
    bytes: &[u8],
    chains: &Chains,
    start: usize,
    limit: usize,
) -> Result<(usize, usize), Error> {
    let mut cursor = Cursor::new(start, limit);
    let mut failed = None;
    while failed.is_none() && !cursor.done {
        if let Err(error) = cursor.next(bytes, chains) {
            failed = Some(error);
        }
    }
    let Some(error) = failed else {
        return Ok((cursor.size, cursor.end));
    };
    Err(error)
}

/// Writes one name with every label in line, filling any amount of room.
pub struct WriteName<'a> {
    bytes: &'a [u8],
    chains: &'a Chains,
    cursor: Cursor,
    current: Option<Span>,
    at: usize,
}

impl Emit for WriteName<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        loop {
            let span = if let Some(span) = self.current.take() {
                Some(span)
            } else {
                self.at = 0;
                let Ok(span) = self.cursor.next(self.bytes, self.chains) else {
                    return (written, true);
                };
                span
            };
            let Some(span) = span else {
                return (written, true);
            };
            let (take, complete) = copy_span(self.bytes, span, self.at, out, written);
            self.at += take;
            written += take;
            if !complete {
                self.current = Some(span);
                return (written, false);
            }
        }
    }
}

// Each entry holds the wire offset and the literal width preceding that label.
type LabelPositions = [(u16, u8); 128];

/// Whether a name field may end in a pointer. The RFC 1035 well-known
/// types, and the extension types RFC 3597 section 4 says a receiver
/// decompresses (the spec's `RDataFormat.legacy`), may. In the other
/// extension formats a pointer is refused, but the field's labels are
/// prior occurrences all the same (`decodeRDataNames` reads them with an
/// empty table and keeps their entries).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Compressed {
    Allowed,
    Refused,
}

/// What one octet of a name field was.
enum Octet {
    /// An octet of a label.
    Payload,
    /// A label's length octet, or a pointer's first octet.
    Tag,
    /// The root octet, which ends the field.
    Root,
    /// A pointer's second octet, which ends the field: the suffix at this
    /// offset follows.
    Pointer(usize),
}

struct NameScan {
    result: Result<bool, Error>,
    start: usize,
    literal: u8,
    left: u8,
    pointer: Option<u8>,
    have: usize,
    compressed: Compressed,
}

impl NameScan {
    const fn new(start: usize, compressed: Compressed) -> Self {
        Self {
            result: Ok(false),
            start,
            literal: 0,
            left: 0,
            pointer: None,
            have: 0,
            compressed,
        }
    }

    /// The next octet is a length octet or a pointer's first octet.
    const fn at_tag(&self) -> bool {
        self.left == 0 && self.pointer.is_none()
    }

    /// Takes one octet of the field (RFC 1035 3.1, 4.1.4). The literal
    /// width counts every in-line octet, the root included, and stays
    /// below 256. A pointer must name an offset after the header and
    /// before this field.
    fn take(&mut self, byte: u8) -> Result<Octet, Error> {
        if self.left != 0 {
            self.left = self.left.saturating_sub(1);
            return Ok(Octet::Payload);
        }
        if let Some(high) = self.pointer.take() {
            let target = usize::from(u16::from(high & 0x3f) << 8 | u16::from(byte));
            if target < 12 || target >= self.start {
                return Err(Error::Pointer);
            }
            return Ok(Octet::Pointer(target));
        }
        match byte & 0xc0 {
            0 => {
                self.literal = self
                    .literal
                    .checked_add(byte.saturating_add(1))
                    .ok_or(Error::Name)?;
                if byte == 0 {
                    return Ok(Octet::Root);
                }
                if self.literal == 255 {
                    return Err(Error::Name);
                }
                self.left = byte;
                Ok(Octet::Tag)
            }
            0xc0 => match self.compressed {
                Compressed::Allowed => {
                    self.pointer = Some(byte);
                    Ok(Octet::Tag)
                }
                Compressed::Refused => Err(Error::Pointer),
            },
            _ => Err(Error::Name),
        }
    }
}

/// Incremental reader for a name following the supplied message prefix.
pub struct ReadName<'a> {
    prefix: &'a [u8],
    scan: NameScan,
    offset: usize,
    done: bool,
    out: Option<Result<Fed<Name>, Error>>,
}

impl ReadName<'_> {
    // Whether the field ended with this octet. A pointer's target is a
    // suffix of the prefix as `suffix_length` validates it, and the
    // expanded name stays within 255 octets.
    fn advance_byte(scan: &mut NameScan, prefix: &[u8], byte: u8) -> Result<bool, Error> {
        let suffix = match scan.take(byte)? {
            Octet::Payload | Octet::Tag => return Ok(false),
            Octet::Root => 0,
            Octet::Pointer(target) => match suffix_length(prefix, target, prefix.len()) {
                Ok((size, _)) => size,
                Err(_) => return Err(Error::Pointer),
            },
        };
        scan.literal.checked_add(suffix).ok_or(Error::Name)?;
        Ok(true)
    }

    // The name, or the failure, once the field ends or fails.
    const fn settle(&mut self, result: Result<bool, Error>) {
        match result {
            Ok(false) => {}
            Ok(true) => {
                self.out = Some(Ok(Fed::Last(Name {
                    wire: Span {
                        start: self.scan.start,
                        end: self.offset,
                    },
                })));
                self.done = true;
            }
            Err(error) => {
                self.out = Some(Err(error));
                self.done = true;
            }
        }
    }
}

impl Bytewise for ReadName<'_> {
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let count = bytes
            .len()
            .min(usize::from(self.scan.left))
            .min(usize::MAX.saturating_sub(self.offset));
        self.offset = self.offset.saturating_add(count);
        self.scan.left = self.scan.left.saturating_sub(count as u8);
        count
    }

    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        let Some(end) = self.offset.checked_add(1) else {
            self.settle(Err(Error::Length));
            return;
        };
        self.offset = end;
        let result = Self::advance_byte(&mut self.scan, self.prefix, byte);
        self.settle(result);
    }
}
impl SM<u8> for ReadName<'_> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Name>, Error>> for ReadName<'_> {
    fn next(&mut self) -> Option<Result<Fed<Name>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadName<'_> {
    type Out = Name;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.offset == self.scan.start {
            Ok(())
        } else {
            self.done = true;
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        let start = self.scan.start;
        self.scan = NameScan::new(start, Compressed::Allowed);
        self.offset = start;
        self.done = false;
        self.out = None;
    }
    fn show<V: View>(&self, _found: &Name, place: Place<'_>, view: &mut V) {
        view.field(ViewName::Is("name"), place.at, place.bytes(place.at));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// One entry in the DNS question section.
pub struct Question {
    /// Queried domain name.
    pub name: Name,
    /// Requested record type.
    pub kind: u16,
    /// Requested record class.
    pub class: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// A resource record and the span holding its encoded data.
pub struct Record {
    /// Record owner name.
    pub name: Name,
    /// Resource record type.
    pub kind: u16,
    /// Resource record class.
    pub class: u16,
    /// Time to live in seconds.
    pub ttl: u32,
    /// Span of the record data in the caller's bytes.
    pub data: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Resource record section of a DNS message.
pub enum Section {
    /// Answer records.
    Answer,
    /// Authority records.
    Authority,
    /// Additional records.
    Additional,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// A completed DNS header, question, or resource record.
pub enum Event {
    /// The message header and section counts.
    Header(Header),
    /// A question in wire order.
    Question(Question),
    /// A resource record with its section.
    Record(Section, Record),
}

/// Borrowed fields to emit. Counts and RDATA lengths come from the sections.
pub struct Message<'a> {
    /// Transaction identifier.
    pub id: u16,
    /// Wire flags. The reserved Z bit must be clear.
    pub flags: u16,
    /// Questions in emission order.
    pub questions: &'a [Question],
    /// Answer records in emission order.
    pub answers: &'a [Record],
    /// Authority records in emission order.
    pub authorities: &'a [Record],
    /// Additional records in emission order.
    pub additionals: &'a [Record],
}

impl Message<'_> {
    /// Creates an incremental parser for one DNS message.
    #[must_use]
    pub const fn parser() -> ReadMessage {
        ReadMessage {
            lengths: [0; 16384],
            offset: 0,
            stage: Stage::Header,
            counts: [0; 4],
            section: 0,
            name: Name { wire: Span::EMPTY },
            scan: NameScan::new(12, Compressed::Allowed),
            labels: [(0, 0); 128],
            fixed: [0; 12],
            have: 0,
            record: Record {
                name: Name { wire: Span::EMPTY },
                kind: 0,
                class: 0,
                ttl: 0,
                data: Span::EMPTY,
            },
            data: DataRule::Opaque,
            opt_seen: false,
            out: None,
        }
    }

    /// Validates the borrowed fields and prepares the uncompressed message for emission.
    ///
    /// Each input is checked once, by the rules the reader applies to what
    /// is written: every name field expanded, the RDATA of each record by
    /// its rule (`DataRule`), the OPT rules (RFC 6891 sections 6.1.1 and
    /// 6.1.2), Z (RFC 1035 section 4.1.1), and the counts and RDLENGTH,
    /// which count the octets written with every name in line; and by the
    /// rules that bind senders only (`SenderFault`). The chain table is
    /// built only as far as the fields' pointers reach.
    ///
    /// # Errors
    ///
    /// Returns an error if counts or lengths exceed their wire fields, a borrowed
    /// span or compression pointer is invalid, or the assembled message violates DNS wire rules.
    pub fn emitter<'a>(
        &'a self,
        bytes: &'a [u8],
        scratch: &'a mut Scratch,
    ) -> Result<WriteMessage<'a>, Error> {
        if self.flags & 0x0040 != 0 {
            return Err(Error::Flags);
        }
        let header = Header::new(
            self.id,
            self.flags,
            section_count(self.questions.len())?,
            section_count(self.answers.len())?,
            section_count(self.authorities.len())?,
            section_count(self.additionals.len())?,
        );
        check_opcode(self.flags, self.questions.len())?;
        let chains = &mut scratch.chains;
        chains.build(bytes, 0);
        let mut seen = Seen::new();
        check_questions(self.questions, bytes, chains)?;
        check_records(self.answers, Section::Answer, &mut seen, bytes, chains)?;
        check_records(
            self.authorities,
            Section::Authority,
            &mut seen,
            bytes,
            chains,
        )?;
        check_records(
            self.additionals,
            Section::Additional,
            &mut seen,
            bytes,
            chains,
        )?;
        check_rcode(self.flags, seen)?;
        let scratch: &'a Scratch = scratch;
        let chains = &scratch.chains;
        Ok(WriteMessage {
            questions: self.questions,
            answers: self.answers,
            authorities: self.authorities,
            additionals: self.additionals,
            bytes,
            chains,
            pieces: Pieces::new(header),
            current: None,
            at: 0,
        })
    }
}

// A section's entry count as the header's 16-bit field (RFC 1035 4.1.1).
const fn section_count(entries: usize) -> Result<u16, Error> {
    if entries > u16::MAX as usize {
        return Err(Error::Length);
    }
    Ok(entries as u16)
}

// Each question name expanded.
fn check_questions(questions: &[Question], bytes: &[u8], chains: &mut Chains) -> Result<(), Error> {
    let mut valid = Ok(());
    for &question in questions {
        if valid.is_ok() {
            valid = expand_field(question.name, bytes, chains).map(|_| ());
        }
    }
    valid
}

// The records of one section, with the OPT rules of RFC 6891 sections
// 6.1.1 and 6.1.2: OPT only in the additional section, at most one, owned
// by the root; and the sender rules (`sender_record`).
fn check_records(
    records: &[Record],
    section: Section,
    seen: &mut Seen,
    bytes: &[u8],
    chains: &mut Chains,
) -> Result<(), Error> {
    let mut valid = Ok(());
    for &record in records {
        if valid.is_ok() {
            valid = check_record(record, section, seen, bytes, chains);
        }
    }
    valid
}

fn check_record(
    record: Record,
    section: Section,
    seen: &mut Seen,
    bytes: &[u8],
    chains: &mut Chains,
) -> Result<(), Error> {
    let owner = expand_field(record.name, bytes, chains)?;
    if record.kind == 41 {
        if !matches!(section, Section::Additional) {
            return Err(Error::Opt(OptFault::OutsideAdditional));
        }
        if seen.opt {
            return Err(Error::Opt(OptFault::Multiple));
        }
        if owner != 1 {
            return Err(Error::Opt(OptFault::NameNotRoot));
        }
        seen.opt = true;
        seen.opt_ttl = record.ttl;
    }
    let walk = rdata_check(record, bytes, chains)?;
    if walk.size > usize::from(u16::MAX) {
        return Err(Error::Length);
    }
    sender_record(record, section, seen, bytes)
}

/// What the checks of the record sections have met so far: whether an OPT
/// record came, and its TTL, which holds the upper bits of the RCODE (RFC
/// 6891 6.1.3); and whether a TSIG or SIG(0) record came in the additional
/// section, after which nothing may (RFC 6891 6.1.1).
#[derive(Clone, Copy)]
struct Seen {
    opt: bool,
    opt_ttl: u32,
    meta: bool,
}

impl Seen {
    const fn new() -> Self {
        Self {
            opt: false,
            opt_ttl: 0,
            meta: false,
        }
    }
}

// The sender rules of one record whose RDATA its rule accepted (the spec's
// `SenderRules`): nothing after a TSIG or SIG(0) record; for OPT, Z clear
// and no option code 65535; for the others, the TTL below 2^31, no
// query-only TYPE, and CLASS ANY and TYPE TSIG only on the meta-RRs of the
// additional section.
fn sender_record(
    record: Record,
    section: Section,
    seen: &mut Seen,
    bytes: &[u8],
) -> Result<(), Error> {
    if seen.meta {
        return Err(Error::Sender(SenderFault::NotLast));
    }
    if record.kind == 41 {
        if record.ttl & 0x7fff != 0 {
            return Err(Error::Sender(SenderFault::OptFlags));
        }
        return check_options(bytes, record.data);
    }
    if record.ttl & 0x8000_0000 != 0 {
        return Err(Error::Sender(SenderFault::Ttl));
    }
    check_type(record.kind)?;
    let tsig = record.kind == 250;
    if !matches!(section, Section::Additional) {
        if tsig {
            return Err(Error::Sender(SenderFault::Tsig));
        }
        if record.class == 255 {
            return Err(Error::Sender(SenderFault::AnyClass));
        }
        return Ok(());
    }
    if tsig {
        if record.class != 255 {
            return Err(Error::Sender(SenderFault::Tsig));
        }
        if record.ttl != 0 {
            return Err(Error::Sender(SenderFault::Tsig));
        }
        seen.meta = true;
        return Ok(());
    }
    if sig0(record, bytes) {
        seen.meta = true;
        return Ok(());
    }
    if record.class == 255 {
        return Err(Error::Sender(SenderFault::AnyClass));
    }
    Ok(())
}

// A SIG(0) record: TYPE 24 (SIG) whose type covered, the first two octets
// of RDATA, is 0 (RFC 2931 3.1).
fn sig0(record: Record, bytes: &[u8]) -> bool {
    if record.kind != 24 {
        return false;
    }
    let Some(&high) = bytes.get(record.data.start) else {
        return false;
    };
    let Some(&low) = bytes.get(record.data.start.saturating_add(1)) else {
        return false;
    };
    if high != 0 {
        return false;
    }
    low == 0
}

// OPT's options, whose layout its rule accepted: none has code 65535
// (RFC 6891 section 9).
fn check_options(bytes: &[u8], data: Span) -> Result<(), Error> {
    let mut at = data.start;
    while at < data.end {
        let Some(&high) = bytes.get(at) else {
            return Err(Error::Rdata);
        };
        let Some(&low) = bytes.get(at.saturating_add(1)) else {
            return Err(Error::Rdata);
        };
        check_option_code(high, low)?;
        let Some(&length_high) = bytes.get(at.saturating_add(2)) else {
            return Err(Error::Rdata);
        };
        let Some(&length_low) = bytes.get(at.saturating_add(3)) else {
            return Err(Error::Rdata);
        };
        let length = usize::from(length_high) * 256 + usize::from(length_low);
        at = at.saturating_add(4).saturating_add(length);
    }
    Ok(())
}

// RFC 9619 section 4: OPCODE 0 allows one question at most.
const fn check_opcode(flags: u16, questions: usize) -> Result<(), Error> {
    if questions <= 1 {
        return Ok(());
    }
    if flags & 0x7800 == 0 {
        return Err(Error::Sender(SenderFault::Questions));
    }
    Ok(())
}

// RFC 1035 3.2.3: TYPEs 251 to 255 are for questions only.
const fn check_type(kind: u16) -> Result<(), Error> {
    if kind < 251 {
        return Ok(());
    }
    if kind <= 255 {
        return Err(Error::Sender(SenderFault::QueryOnlyType));
    }
    Ok(())
}

// An option code, its two octets: not 65535 (RFC 6891 section 9).
const fn check_option_code(high: u8, low: u8) -> Result<(), Error> {
    if high != 0xff {
        return Ok(());
    }
    if low == 0xff {
        return Err(Error::Sender(SenderFault::OptionCode));
    }
    Ok(())
}

// The 12-bit RCODE (RFC 6891 6.1.3: the OPT TTL's top octet above the
// header's four bits): 0 in a query (RFC 1035 4.1.1); in a response 0 to
// 6 (YXDOMAIN, RFC 6672 3.2), NOTAUTH 9 (RFC 8945 5.2), or BADVERS 16 with
// an OPT record (RFC 6891 6.1.3, 9).
const fn check_rcode(flags: u16, seen: Seen) -> Result<(), Error> {
    let mut rcode = (flags & 0xf) as u32;
    if seen.opt {
        rcode += (seen.opt_ttl >> 24) * 16;
    }
    if flags & 0x8000 == 0 {
        if rcode != 0 {
            return Err(Error::Sender(SenderFault::Rcode));
        }
        return Ok(());
    }
    if rcode <= 6 {
        return Ok(());
    }
    if rcode == 9 {
        return Ok(());
    }
    if rcode != 16 {
        return Err(Error::Sender(SenderFault::Rcode));
    }
    if seen.opt {
        return Ok(());
    }
    Err(Error::Sender(SenderFault::Rcode))
}

// A borrowed name field filling its span, expanded: its length with
// every label in line.
fn expand_field(name: Name, bytes: &[u8], chains: &mut Chains) -> Result<usize, Error> {
    let target = name_field(name, bytes)?;
    let (size, _) = sized(bytes, chains, name.wire.start, name.wire.end, target)?;
    Ok(size)
}

// The name field at `start`, its in-line octets inside `[start, limit)`,
// expanded: its length with every label in line, and where its in-line
// octets end.
fn expand(
    bytes: &[u8],
    chains: &mut Chains,
    start: usize,
    limit: usize,
) -> Result<(usize, usize), Error> {
    let (_, target) = field_end(bytes, start, limit)?;
    sized(bytes, chains, start, limit, target)
}

// `name_size` over a chain table that reaches `target`, the offset the
// field's pointer names; every pointer the field leads to after that one
// names an earlier offset. A pass reads the table only where a pointer
// leads to a pointer, and an entry the table does not reach yet reads as a
// broken run, at once. Entries are fixed once written, so a pass over the
// table as it is that ends any other way ends as it would over the longer
// table; only a pointer error before the table reaches `target` is passed
// again, over the extended table.
fn sized(
    bytes: &[u8],
    chains: &mut Chains,
    start: usize,
    limit: usize,
    target: usize,
) -> Result<(usize, usize), Error> {
    match name_size(bytes, chains, start, limit) {
        Err(Error::Pointer) if chains.stop <= target => {
            extended(bytes, chains, start, limit, target)
        }
        sized => sized,
    }
}

// The pass again once the table reaches `target`: a run of pointers met.
#[cold]
#[inline(never)]
fn extended(
    bytes: &[u8],
    chains: &mut Chains,
    start: usize,
    limit: usize,
    target: usize,
) -> Result<(usize, usize), Error> {
    chains.extend(bytes, target.saturating_add(1));
    name_size(bytes, chains, start, limit)
}

// A borrowed name field: in line inside its span, ending at its end with
// the root or a pointer. Gives the offset the pointer names, 0 for the
// root. The pointer itself is followed later, through `Chains`.
fn name_field(name: Name, bytes: &[u8]) -> Result<usize, Error> {
    name.wire.of(bytes).ok_or(Flaw::Span)?;
    let (end, target) = field_end(bytes, name.wire.start, name.wire.end)?;
    if end != name.wire.end {
        return Err(Flaw::Cut.into());
    }
    Ok(target)
}

/// Where the name field at `start` ends, its in-line octets inside
/// `[start, limit)`, and the offset its pointer names, 0 for a field that
/// ends with the root (RFC 1035 3.1, 4.1.4).
fn field_end(bytes: &[u8], start: usize, limit: usize) -> Result<(usize, usize), Error> {
    let mut at = start;
    loop {
        if at >= limit {
            return Err(Flaw::Cut.into());
        }
        let Some(&tag) = bytes.get(at) else {
            return Err(Flaw::Cut.into());
        };
        match tag & 0xc0 {
            0 => {
                let next = at.checked_add(1).ok_or(Error::Length)?;
                if tag == 0 {
                    return Ok((next, 0));
                }
                at = next.checked_add(usize::from(tag)).ok_or(Error::Length)?;
            }
            0xc0 => {
                if limit - at < 2 {
                    return Err(Flaw::Cut.into());
                }
                let Some(target) = pointer(bytes, at) else {
                    return Err(Flaw::Cut.into());
                };
                return Ok((at + 2, target));
            }
            _ => return Err(Error::Name),
        }
    }
}

enum Stage {
    Header,
    Name,
    Question,
    Record,
    Data,
    Done,
}

/// What follows the name fields of RDATA (the spec's `decodeExtension`).
#[derive(Clone, Copy)]
enum Tail {
    /// Exactly this many octets.
    Fixed(u8),
    /// Any octets: signatures, keys, digests.
    Rest,
    /// NSEC type bitmaps (RFC 4034 section 4.1.2, `typeBitmaps`).
    Bitmaps,
    /// SVCB parameters (RFC 9460 section 2.2, `svcParams`).
    SvcParams,
    /// TSIG's fields after the algorithm name (RFC 8945 section 4.2).
    Tsig,
    /// The NXT type bitmap (RFC 2535 section 5.2).
    Nxt,
    /// CAA's flags, tag and value (RFC 8659 section 4.1): no names.
    Caa,
}

/// The layout of RDATA that holds domain names, or whose fixed fields the
/// spec checks: the fixed octets before the names, how many adjacent name
/// fields, what follows them, and whether a name may end in a pointer.
#[derive(Clone, Copy)]
struct DataLayout {
    skip: u8,
    names: u8,
    tail: Tail,
    compressed: Compressed,
}

/// The layout of a TYPE in a CLASS, the spec's `rdataFormat` with
/// `extensionLayout` (RFC 1035 3.2.1: the format varies by TYPE and CLASS).
/// The RFC 1035 types with names (RFC 1035 3.3), RP 17, AFSDB 18 and RT 21
/// (RFC 1183), SIG 24 (RFC 2535 4.1), PX 26 (RFC 2163), NXT 30 (RFC 2535
/// 5.2) and SRV 33 (RFC 2782) may be compressed: RFC 3597 section 4 has a
/// receiver decompress them. KEY 25, 48 and 60 (RFC 4034 2.1, RFC 7344),
/// KX 36 in class IN (RFC 2230), DNAME 39 (RFC 6672 2.1), DS 43 and 59
/// (RFC 4034 5.1), RRSIG 46 (3.1), NSEC 47 (4.1), SVCB 64 and HTTPS 65
/// (RFC 9460 2.2), TSIG 250 (RFC 8945 4.2) and CAA 257 (RFC 8659 4.1) may
/// not. NAPTR 35 (RFC 3403 4.1) and A6 38 (RFC 2874 3.1.1) place their name
/// after fields of their own length; `DataRule` reads those. Every other
/// format is opaque.
const fn rdata_layout(kind: u16, class: u16) -> Option<DataLayout> {
    let (skip, names, tail, compressed) = match (kind, class) {
        (2 | 3 | 4 | 5 | 7 | 8 | 9 | 12, _) => (0, 1, Tail::Fixed(0), Compressed::Allowed),
        (6, _) => (0, 2, Tail::Fixed(20), Compressed::Allowed),
        (14 | 17, _) => (0, 2, Tail::Fixed(0), Compressed::Allowed),
        (15 | 18 | 21, _) => (2, 1, Tail::Fixed(0), Compressed::Allowed),
        (24, _) => (18, 1, Tail::Rest, Compressed::Allowed),
        (25 | 48 | 60 | 43 | 59, _) => (4, 0, Tail::Rest, Compressed::Refused),
        (26, 1) => (2, 2, Tail::Fixed(0), Compressed::Allowed),
        (30, _) => (0, 1, Tail::Nxt, Compressed::Allowed),
        (33, 1) => (6, 1, Tail::Fixed(0), Compressed::Allowed),
        (36, 1) => (2, 1, Tail::Fixed(0), Compressed::Refused),
        (39, _) => (0, 1, Tail::Fixed(0), Compressed::Refused),
        (46, _) => (18, 1, Tail::Rest, Compressed::Refused),
        (47, _) => (0, 1, Tail::Bitmaps, Compressed::Refused),
        (64 | 65, 1) => (2, 1, Tail::SvcParams, Compressed::Refused),
        (250, _) => (0, 1, Tail::Tsig, Compressed::Refused),
        (257, _) => (0, 0, Tail::Caa, Compressed::Refused),
        _ => return None,
    };
    Some(DataLayout {
        skip,
        names,
        tail,
        compressed,
    })
}

/// NSEC type bitmaps (RFC 4034 section 4.1.2, the spec's `typeBitmaps`):
/// the last window read, where in the next window (0 its number, 1 its
/// length, 2 its bitmap), its number, and the bitmap octets left.
#[derive(Clone, Copy)]
struct Bitmaps {
    previous: Option<u8>,
    head: u8,
    window: u8,
    left: u8,
}

impl Bitmaps {
    const fn byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.head {
            // Windows rise: each number above the one before.
            0 => {
                if let Some(before) = self.previous
                    && byte <= before
                {
                    return Err(Error::Rdata);
                }
                self.window = byte;
                self.head = 1;
            }
            // A window holds 1 to 32 octets.
            1 => {
                if byte == 0 || byte > 32 {
                    return Err(Error::Rdata);
                }
                self.left = byte;
                self.head = 2;
            }
            // Its last octet is not zero.
            _ => {
                self.left = self.left.saturating_sub(1);
                if self.left == 0 {
                    if byte == 0 {
                        return Err(Error::Rdata);
                    }
                    self.previous = Some(self.window);
                    self.head = 0;
                }
            }
        }
        Ok(())
    }

    // At least one window, the last one whole.
    const fn whole(self) -> bool {
        self.head == 0 && self.previous.is_some()
    }
}

/// SVCB parameters (RFC 9460 section 2.2, the spec's `svcParams`): the
/// last key read, where in the next parameter (0 and 1 its key, 2 and 3
/// its length, 4 its value), its key, and the value octets left.
#[derive(Clone, Copy)]
struct SvcParams {
    previous: Option<u16>,
    head: u8,
    key: u16,
    left: u16,
}

impl SvcParams {
    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.head {
            0 => {
                self.key = u16::from(byte);
                self.head = 1;
            }
            1 => {
                self.key = self.key << 8 | u16::from(byte);
                self.head = 2;
            }
            2 => {
                self.left = u16::from(byte) << 8;
                self.head = 3;
            }
            // Keys rise strictly.
            3 => {
                self.left |= u16::from(byte);
                if let Some(before) = self.previous
                    && self.key <= before
                {
                    return Err(Error::Rdata);
                }
                self.previous = Some(self.key);
                self.head = if self.left == 0 { 0 } else { 4 };
            }
            _ => {
                self.left = self.left.saturating_sub(1);
                if self.left == 0 {
                    self.head = 0;
                }
            }
        }
        Ok(())
    }
}

/// Where TSIG's tail is: the 10 octets of time, fudge and MAC size, the
/// MAC, the 6 octets of original ID, error and other length, the other
/// data.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TsigPart {
    Head,
    Mac,
    Trailer,
    Other,
    Done,
}

/// TSIG's fields after the algorithm name (RFC 8945 section 4.2): the
/// part, the octets of it read, and the length read or the octets left.
#[derive(Clone, Copy)]
struct Tsig {
    part: TsigPart,
    have: u8,
    left: u16,
}

impl Tsig {
    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.part {
            // The MAC size is the last two of the first ten octets.
            TsigPart::Head => {
                self.have += 1;
                if self.have == 9 {
                    self.left = u16::from(byte) << 8;
                } else if self.have == 10 {
                    self.left |= u16::from(byte);
                    self.have = 0;
                    self.part = if self.left == 0 {
                        TsigPart::Trailer
                    } else {
                        TsigPart::Mac
                    };
                }
            }
            // The other length is the last two of the six octets after
            // the MAC.
            TsigPart::Trailer => {
                self.have += 1;
                if self.have == 5 {
                    self.left = u16::from(byte) << 8;
                } else if self.have == 6 {
                    self.left |= u16::from(byte);
                    self.have = 0;
                    self.part = if self.left == 0 {
                        TsigPart::Done
                    } else {
                        TsigPart::Other
                    };
                }
            }
            TsigPart::Mac | TsigPart::Other => {
                self.left = self.left.saturating_sub(1);
                if self.left == 0 {
                    self.part = if matches!(self.part, TsigPart::Mac) {
                        TsigPart::Trailer
                    } else {
                        TsigPart::Done
                    };
                }
            }
            TsigPart::Done => return Err(Error::Rdata),
        }
        Ok(())
    }
}

/// The NXT type bitmap (RFC 2535 section 5.2): the octets read, the
/// first, the fourth and the last.
#[derive(Clone, Copy)]
struct Nxt {
    count: u16,
    first: u8,
    fourth: u8,
    last: u8,
}

impl Nxt {
    const fn byte(&mut self, byte: u8) {
        if self.count == 0 {
            self.first = byte;
        }
        if self.count == 3 {
            self.fourth = byte;
        }
        self.last = byte;
        self.count = self.count.saturating_add(1);
    }

    // A bitmap of 1 to 16 octets with the NXT bit set and no trailing zero
    // octet, unless its first bit marks another format.
    const fn whole(self) -> bool {
        self.count != 0
            && (self.first >= 128
                || (self.count >= 4
                    && self.count <= 16
                    && self.last != 0
                    && (self.fourth >> 1) & 1 == 1))
    }
}

/// CAA's flags, tag and value (RFC 8659 section 4.1): 0 the flags, 1 the
/// tag length, 2 the tag, 3 the value; the tag octets left.
#[derive(Clone, Copy)]
struct Caa {
    head: u8,
    left: u8,
}

impl Caa {
    const fn byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.head {
            0 => self.head = 1,
            // The tag has one or more octets, each a letter or digit.
            1 => {
                if byte == 0 {
                    return Err(Error::Rdata);
                }
                self.left = byte;
                self.head = 2;
            }
            2 => {
                if !ascii_alphanumeric(byte) {
                    return Err(Error::Rdata);
                }
                self.left = self.left.saturating_sub(1);
                if self.left == 0 {
                    self.head = 3;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

/// The check on the octets after the name fields.
#[derive(Clone, Copy)]
enum TailRule {
    Fixed(u8),
    Rest,
    Bitmaps(Bitmaps),
    SvcParams(SvcParams),
    Tsig(Tsig),
    Nxt(Nxt),
    Caa(Caa),
}

// A tail that ended where its rule allows, or else malformed RDATA.
const fn whole(whole: bool) -> Result<(), Error> {
    if whole { Ok(()) } else { Err(Error::Rdata) }
}

const fn ascii_alphanumeric(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z')
}

impl TailRule {
    const fn new(tail: Tail) -> Self {
        match tail {
            Tail::Fixed(count) => Self::Fixed(count),
            Tail::Rest => Self::Rest,
            Tail::Bitmaps => Self::Bitmaps(Bitmaps {
                previous: None,
                head: 0,
                window: 0,
                left: 0,
            }),
            Tail::SvcParams => Self::SvcParams(SvcParams {
                previous: None,
                head: 0,
                key: 0,
                left: 0,
            }),
            Tail::Tsig => Self::Tsig(Tsig {
                part: TsigPart::Head,
                have: 0,
                left: 0,
            }),
            Tail::Nxt => Self::Nxt(Nxt {
                count: 0,
                first: 0,
                fourth: 0,
                last: 0,
            }),
            Tail::Caa => Self::Caa(Caa { head: 0, left: 0 }),
        }
    }

    // How many of the next octets may be taken at once, the last of them
    // checked: at least 1.
    const fn run_length(&self) -> usize {
        match *self {
            Self::Fixed(count) if count != 0 => count as usize,
            Self::Rest | Self::Caa(Caa { head: 3, .. }) => usize::MAX,
            Self::Bitmaps(Bitmaps { head: 2, left, .. }) if left != 0 => left as usize,
            Self::SvcParams(SvcParams { head: 4, left, .. })
            | Self::Tsig(Tsig {
                part: TsigPart::Mac | TsigPart::Other,
                left,
                ..
            }) if left != 0 => left as usize,
            _ => 1,
        }
    }

    // Passes `count` octets, fewer than `run_length`, unchecked.
    const fn skip(&mut self, count: usize) {
        match self {
            Self::Fixed(left) | Self::Bitmaps(Bitmaps { left, .. }) => {
                *left = left.saturating_sub(count as u8);
            }
            Self::SvcParams(SvcParams { left, .. }) | Self::Tsig(Tsig { left, .. }) => {
                *left = left.saturating_sub(count as u16);
            }
            Self::Rest | Self::Nxt(_) | Self::Caa(_) => {}
        }
    }

    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        match self {
            Self::Fixed(left) => {
                if *left == 0 {
                    return Err(Error::Rdata);
                }
                *left -= 1;
                Ok(())
            }
            Self::Rest => Ok(()),
            Self::Bitmaps(bitmaps) => bitmaps.byte(byte),
            Self::SvcParams(params) => params.byte(byte),
            Self::Tsig(tsig) => tsig.byte(byte),
            Self::Nxt(nxt) => {
                nxt.byte(byte);
                Ok(())
            }
            Self::Caa(caa) => caa.byte(byte),
        }
    }

    const fn finish(&self) -> Result<(), Error> {
        match self {
            Self::Fixed(left) => whole(*left == 0),
            Self::Rest => Ok(()),
            Self::Bitmaps(bitmaps) => whole(bitmaps.whole()),
            Self::SvcParams(params) => whole(params.head == 0),
            Self::Tsig(tsig) => whole(matches!(tsig.part, TsigPart::Done)),
            Self::Nxt(nxt) => whole(nxt.whole()),
            Self::Caa(caa) => whole(caa.head == 3),
        }
    }
}

/// The check on RDATA as it goes by, one rule for the reader and the
/// writer (the spec's `decodeRData`).
enum DataRule {
    Failed(Error),
    Opaque,
    Characters {
        left: u8,
        count: usize,
        pair: bool,
    },
    /// NAPTR: order and preference (4 octets), then flags, services and
    /// regexp, three character-strings, then the replacement name.
    Naptr {
        skip: u8,
        left: u8,
        strings: u8,
    },
    /// A6 before its prefix length octet.
    A6,
    Names {
        skip: u8,
        left: u8,
        tail: TailRule,
        scan: NameScan,
    },
    /// OPT's options (RFC 6891 section 6.1.2): 0 to 3 the octets of the
    /// next option's code and length read, 4 inside its data; the length
    /// read so far, and the data octets left.
    Options {
        head: u8,
        length: u16,
        left: u16,
    },
}

impl DataRule {
    #[inline]
    fn new(kind: u16, class: u16, length: usize, start: usize) -> Result<Self, Error> {
        if kind == 41 {
            return Ok(Self::Options {
                head: 0,
                length: 0,
                left: 0,
            });
        }
        if matches!(kind, 13 | 16) {
            return Ok(Self::Characters {
                left: 0,
                count: 0,
                pair: kind == 13,
            });
        }
        if class == 1 {
            let wrong = match kind {
                1 => length != 4,
                28 => length != 16,
                11 => length < 5,
                _ => false,
            };
            if wrong {
                return Err(Error::Rdata);
            }
            if kind == 38 {
                return Ok(Self::A6);
            }
        }
        if kind == 35 {
            return Ok(Self::Naptr {
                skip: 4,
                left: 0,
                strings: 0,
            });
        }
        let Some(layout) = rdata_layout(kind, class) else {
            return Ok(Self::Opaque);
        };
        Ok(Self::Names {
            skip: layout.skip,
            left: layout.names,
            tail: TailRule::new(layout.tail),
            scan: NameScan::new(
                start
                    .checked_add(usize::from(layout.skip))
                    .ok_or(Error::Length)?,
                layout.compressed,
            ),
        })
    }

    /// The next octet starts or continues a name field.
    const fn at_name(&self) -> bool {
        matches!(self, Self::Names { skip: 0, left, .. } if *left != 0)
    }

    /// One name field was taken whole, ending before `end`.
    const fn name_taken(&mut self, end: usize) {
        if let Self::Names { left, scan, .. } = self {
            *left = left.saturating_sub(1);
            *scan = NameScan::new(end, scan.compressed);
        }
    }

    // How many of the next octets may be taken at once, the last of them
    // checked; 0 after a failure.
    const fn run_length(&self) -> usize {
        let count = match self {
            Self::Failed(_) => return 0,
            Self::Opaque => return usize::MAX,
            Self::Naptr { skip, .. } | Self::Names { skip, .. } if *skip != 0 => *skip as usize,
            Self::Characters { left, .. } | Self::Naptr { left, .. } => *left as usize,
            Self::Names { left, scan, .. } if *left != 0 => scan.left as usize,
            Self::Names { tail, .. } => return tail.run_length(),
            Self::Options { head: 4, left, .. } => *left as usize,
            Self::A6 | Self::Options { .. } => 1,
        };
        if count == 0 { 1 } else { count }
    }

    // Passes `count` octets, fewer than `run_length`, unchecked.
    const fn skip(&mut self, count: usize) {
        match self {
            Self::Failed(_) | Self::Opaque | Self::A6 => {}
            Self::Characters { left, .. } => *left = left.saturating_sub(count as u8),
            Self::Naptr { skip, left, .. } => {
                if *skip != 0 {
                    *skip = skip.saturating_sub(count as u8);
                } else {
                    *left = left.saturating_sub(count as u8);
                }
            }
            Self::Names {
                skip,
                left,
                scan,
                tail,
            } => {
                if *skip != 0 {
                    *skip = skip.saturating_sub(count as u8);
                } else if *left != 0 {
                    scan.left = scan.left.saturating_sub(count as u8);
                } else {
                    tail.skip(count);
                }
            }
            Self::Options { left, .. } => *left = left.saturating_sub(count as u16),
        }
    }

    /// Takes one octet at `offset` that is not inside a name field.
    fn plain_byte(&mut self, byte: u8, offset: usize) -> Result<(), Error> {
        match self {
            Self::Failed(error) => return Err(*error),
            Self::Opaque => {}
            Self::Characters { left, count, pair } => {
                if *left != 0 {
                    *left = left.saturating_sub(1);
                } else {
                    *count = count.checked_add(1).ok_or(Error::Length)?;
                    if *pair && *count > 2 {
                        return Err(Error::Rdata);
                    }
                    *left = byte;
                }
            }
            Self::Naptr { .. } => return self.naptr_byte(byte, offset),
            Self::A6 => return self.a6_byte(byte, offset),
            Self::Names {
                skip, left, tail, ..
            } => {
                if *skip != 0 {
                    *skip = skip.saturating_sub(1);
                } else if *left != 0 {
                    return Err(Error::Rdata);
                } else {
                    tail.byte(byte)?;
                }
            }
            Self::Options { head, length, left } => {
                if *head == 4 {
                    *left = left.saturating_sub(1);
                    if *left == 0 {
                        *head = 0;
                    }
                } else {
                    if *head == 2 {
                        *length = u16::from(byte) << 8;
                    } else if *head == 3 {
                        *length |= u16::from(byte);
                    }
                    *head += 1;
                    if *head == 4 {
                        *left = *length;
                        if *left == 0 {
                            *head = 0;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    // NAPTR: the four fixed octets, then each character-string; after the
    // third, the replacement name, which a receiver decompresses (RFC 3597
    // section 4).
    fn naptr_byte(&mut self, byte: u8, offset: usize) -> Result<(), Error> {
        let Self::Naptr {
            skip,
            left,
            strings,
        } = self
        else {
            return Err(Error::Rdata);
        };
        if *skip != 0 {
            *skip = skip.saturating_sub(1);
        } else if *left != 0 {
            *left = left.saturating_sub(1);
        } else {
            *strings = strings.saturating_add(1);
            *left = byte;
        }
        if *skip == 0 && *left == 0 && *strings == 3 {
            *self = Self::Names {
                skip: 0,
                left: 1,
                tail: TailRule::Fixed(0),
                scan: NameScan::new(
                    offset.checked_add(1).ok_or(Error::Length)?,
                    Compressed::Allowed,
                ),
            };
        }
        Ok(())
    }

    // RFC 2874 3.1.1: a prefix length of at most 128, then the octets of
    // the address suffix, (128 - prefix length + 7) / 8 of them, which is
    // 16 - prefix length / 8, then the prefix name unless the prefix length
    // is 0.
    const fn a6_byte(&mut self, byte: u8, offset: usize) -> Result<(), Error> {
        if byte > 128 {
            return Err(Error::Rdata);
        }
        let suffix = 16 - byte / 8;
        let Some(name) = offset.checked_add(1 + suffix as usize) else {
            return Err(Error::Length);
        };
        *self = Self::Names {
            skip: suffix,
            left: if byte == 0 { 0 } else { 1 },
            tail: TailRule::Fixed(0),
            scan: NameScan::new(name, Compressed::Refused),
        };
        Ok(())
    }

    const fn finish(&self) -> Result<(), Error> {
        match self {
            Self::Failed(error) => Err(*error),
            Self::Opaque => Ok(()),
            Self::Characters { left, count, pair } => {
                if *left != 0 {
                    return Err(Error::Rdata);
                }
                // HINFO holds exactly two strings, TXT one or more.
                if *pair {
                    if *count == 2 {
                        return Ok(());
                    }
                    return Err(Error::Rdata);
                }
                if *count > 0 {
                    return Ok(());
                }
                Err(Error::Rdata)
            }
            Self::Naptr { .. } | Self::A6 => Err(Error::Rdata),
            Self::Names {
                skip, left, tail, ..
            } => {
                if *skip != 0 {
                    return Err(Error::Rdata);
                }
                if *left != 0 {
                    return Err(Error::Rdata);
                }
                tail.finish()
            }
            // Every option ends inside RDATA.
            Self::Options { head, .. } => {
                if *head == 0 {
                    Ok(())
                } else {
                    Err(Error::Opt(OptFault::OptionPastEnd))
                }
            }
        }
    }
}

/// What writing needs besides the message.
///
/// It holds the pointer-chain table over the borrowed bytes. Make one and
/// keep it: each message rebuilds only the positions its pointers reach,
/// so writing a short message costs its length, not the table's size.
pub struct Scratch {
    chains: Chains,
}

impl Scratch {
    /// Empty tables, ready for a first message.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            chains: Chains::empty(),
        }
    }
}

impl Default for Scratch {
    fn default() -> Self {
        Self::new()
    }
}

/// Incremental DNS message reader that reports events in wire order.
///
/// [`Parse::reset`] clears only the history positions the last message
/// reached, so one reader can take many messages at the cost of their
/// lengths.
pub struct ReadMessage {
    lengths: [u8; 16384],
    offset: usize,
    stage: Stage,
    counts: [u16; 4],
    section: usize,
    name: Name,
    scan: NameScan,
    // Owner names and names in record data use this scratch in sequence.
    labels: LabelPositions,
    // The fixed octets of the header, a question or a record, and how many
    // of them are in.
    fixed: [u8; 12],
    have: usize,
    record: Record,
    data: DataRule,
    opt_seen: bool,
    out: Option<Result<Fed<Event>, Error>>,
}

impl ReadMessage {
    /// Whether the message carried OPT as far as it was read: an OPT record
    /// was read, or the record being read, or refused, has TYPE 41. This is
    /// what a server needs of a message it could not decode to answer
    /// FORMERR with OPT or without (RFC 6891 sections 6.1.1 and 7; the
    /// spec's `optScan`). Every `Error::Opt` comes with it set.
    #[must_use]
    pub const fn opt_present(&self) -> bool {
        self.opt_seen
            || (self.section != 0 && self.have >= 2 && self.fixed[0] == 0 && self.fixed[1] == 41)
    }

    const fn advance(&mut self) {
        while self.section < self.counts.len() && self.counts[self.section] == 0 {
            self.section = self.section.saturating_add(1);
        }
        self.stage = if self.section >= 4 {
            Stage::Done
        } else {
            Stage::Name
        };
        self.scan = NameScan::new(self.offset, Compressed::Allowed);
        self.have = 0;
    }

    fn complete(&mut self, event: Event) -> Result<(), Error> {
        let Some(left) = self.counts.get_mut(self.section) else {
            return Err(Error::Length);
        };
        *left = left.checked_sub(1).ok_or(Error::Length)?;
        self.advance();
        self.out = Some(Ok(if matches!(self.stage, Stage::Done) {
            Fed::Last(event)
        } else {
            Fed::More(event)
        }));
        Ok(())
    }

    fn record_done(&mut self) -> Result<(), Error> {
        self.data.finish()?;
        let section = match self.section {
            1 => Section::Answer,
            2 => Section::Authority,
            3 => Section::Additional,
            _ => return Err(Error::Length),
        };
        self.complete(Event::Record(section, self.record))
    }

    // The fixed octets of the header (12), a question (4) or a record (10).
    const fn fixed_size(&self) -> usize {
        match self.stage {
            Stage::Header => 12,
            Stage::Question => 4,
            _ => 10,
        }
    }

    // The fixed octets are in, read with their layouts. The header gives
    // the counts; a question is complete; a record's RDATA starts, under
    // its rule. OPT has rules of its own (RFC 6891 sections 6.1.1 and
    // 6.1.2): in the additional section, owned by the root, one per
    // message.
    fn fixed_done(&mut self, fixed: &[u8]) -> Result<(), Error> {
        if matches!(self.stage, Stage::Header) {
            let Ok((header, _)) = Header::read_from_prefix(fixed) else {
                return Err(Flaw::Cut.into());
            };
            self.counts = [
                header.questions.get(),
                header.answers.get(),
                header.authorities.get(),
                header.additionals.get(),
            ];
            self.advance();
            self.out = Some(Ok(if matches!(self.stage, Stage::Done) {
                Fed::Last(Event::Header(header))
            } else {
                Fed::More(Event::Header(header))
            }));
            return Ok(());
        }
        if matches!(self.stage, Stage::Question) {
            let Some((&[k0, k1, c0, c1], _)) = fictionet_pz::split::<4>(fixed) else {
                return Err(Flaw::Cut.into());
            };
            return self.complete(Event::Question(Question {
                name: self.name,
                kind: u16::from_be_bytes([k0, k1]),
                class: u16::from_be_bytes([c0, c1]),
            }));
        }
        let Some((&[k0, k1, c0, c1, t0, t1, t2, t3, l0, l1], _)) = fictionet_pz::split::<10>(fixed)
        else {
            return Err(Flaw::Cut.into());
        };
        let kind = u16::from_be_bytes([k0, k1]);
        let class = u16::from_be_bytes([c0, c1]);
        let length = u16::from_be_bytes([l0, l1]);
        self.record = Record {
            name: self.name,
            kind,
            class,
            ttl: u32::from_be_bytes([t0, t1, t2, t3]),
            data: Span {
                start: self.offset,
                end: self
                    .offset
                    .checked_add(usize::from(length))
                    .ok_or(Error::Length)?,
            },
        };
        if kind == 41 {
            if self.section != 3 {
                return Err(Error::Opt(OptFault::OutsideAdditional));
            }
            if self.name.wire.len() != 1 {
                return Err(Error::Opt(OptFault::NameNotRoot));
            }
            if self.opt_seen {
                return Err(Error::Opt(OptFault::Multiple));
            }
            self.opt_seen = true;
        }
        self.data = DataRule::new(kind, class, usize::from(length), self.offset)?;
        self.stage = Stage::Data;
        if length == 0 {
            self.record_done()?;
        }
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let offset = self.offset;
        self.offset = self.offset.checked_add(1).ok_or(Error::Length)?;
        match self.stage {
            Stage::Header | Stage::Question | Stage::Record => {
                let Some(slot) = self.fixed.get_mut(self.have) else {
                    return Err(Error::Length);
                };
                *slot = byte;
                self.have = self.have.checked_add(1).ok_or(Error::Length)?;
                if self.have == self.fixed_size() {
                    let fixed = self.fixed;
                    self.fixed_done(fixed.get(..self.have).ok_or(Error::Length)?)?;
                }
            }
            Stage::Name => {
                self.scan
                    .byte(byte, offset, &mut self.lengths, &mut self.labels);
                self.name_step()?;
            }
            Stage::Data => {
                self.data
                    .byte(byte, offset, &mut self.lengths, &mut self.labels);
                if let DataRule::Failed(error) = self.data {
                    return Err(error);
                }
                if self.offset == self.record.data.end {
                    self.record_done()?;
                }
            }
            Stage::Done => return Err(Error::Length),
        }
        Ok(())
    }

    const fn settle(&mut self, result: Result<(), Error>) {
        if let Err(error) = result {
            self.stage = Stage::Done;
            self.out = Some(Err(error));
        }
    }

    // The fixed octets of the header, a question or a record at once, when
    // they are all in view and none is in yet; 0 otherwise.
    fn run_fixed(&mut self, bytes: &[u8]) -> usize {
        let need = self.fixed_size();
        if self.have != 0 {
            return 0;
        }
        let Some(fixed) = bytes.get(..need) else {
            return 0;
        };
        // TYPE stays in view for `opt_present`.
        if let (Some(&high), Some(&low)) = (fixed.get(0), fixed.get(1)) {
            self.fixed[0] = high;
            self.fixed[1] = low;
        }
        self.have = need;
        self.offset = self.offset.saturating_add(need);
        let result = self.fixed_done(fixed);
        self.settle(result);
        need
    }

    // RDATA octets that need no look, the last of them taken by `byte`.
    // After octets of an owner or question name: once the field ends, its
    // fixed octets follow.
    fn name_step(&mut self) -> Result<(), Error> {
        if self.scan.result? {
            self.name = Name {
                wire: Span {
                    start: self.scan.start,
                    end: self.offset,
                },
            };
            self.stage = if self.section == 0 {
                Stage::Question
            } else {
                Stage::Record
            };
        }
        Ok(())
    }

    // The octets of an owner or question name in view, its labels in one
    // move each.
    fn run_name(&mut self, bytes: &[u8]) -> usize {
        let taken = self
            .scan
            .run(bytes, self.offset, &mut self.lengths, &mut self.labels);
        self.offset = self.offset.saturating_add(taken);
        let result = self.name_step();
        self.settle(result);
        taken
    }

    fn run_data(&mut self, bytes: &[u8]) -> usize {
        let end = self.record.data.end.saturating_sub(self.offset);
        if self.data.at_name() {
            let Some(part) = bytes.get(..bytes.len().min(end)) else {
                return 0;
            };
            let taken = self
                .data
                .run_name(part, self.offset, &mut self.lengths, &mut self.labels);
            self.offset = self.offset.saturating_add(taken);
            let result = match self.data {
                DataRule::Failed(error) => Err(error),
                _ if self.offset == self.record.data.end => self.record_done(),
                _ => Ok(()),
            };
            self.settle(result);
            return taken;
        }
        let count = bytes.len().min(self.data.run_length()).min(end);
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some(skipped) = count.checked_sub(1) else {
            return 0;
        };
        let Some(&last) = part.get(skipped) else {
            return 0;
        };
        self.offset = self.offset.saturating_add(skipped);
        self.data.skip(skipped);
        self.byte(last);
        count
    }

    // One move over the octets in view: a run the stage takes at once, or
    // else one octet.
    fn run_stage(&mut self, bytes: &[u8]) -> usize {
        let taken = match self.stage {
            Stage::Header | Stage::Question | Stage::Record => self.run_fixed(bytes),
            Stage::Name => self.run_name(bytes),
            Stage::Data => self.run_data(bytes),
            Stage::Done => return 0,
        };
        if taken != 0 {
            return taken;
        }
        let Some(&byte) = bytes.get(0) else {
            return 0;
        };
        self.byte(byte);
        1
    }
}

impl Bytewise for ReadMessage {
    fn full(&self) -> bool {
        self.out.is_some() || matches!(self.stage, Stage::Done)
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        let result = self.advance_byte(byte);
        self.settle(result);
    }

    // Every octet in view up to the next event.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0;
        let mut going = true;
        while going && !self.full() {
            let Some(rest) = bytes.get(taken..) else {
                return taken;
            };
            let step = self.run_stage(rest);
            taken = taken.saturating_add(step);
            going = step != 0;
        }
        taken
    }
}
impl SM<u8> for ReadMessage {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Event>, Error>> for ReadMessage {
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadMessage {
    type Out = Event;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.offset == 0 || matches!(self.stage, Stage::Done) {
            Ok(())
        } else {
            self.stage = Stage::Done;
            Err(Flaw::Cut.into())
        }
    }
    // Every history write is at a byte already taken, so the positions at
    // and after `offset` still hold the zero a new reader has.
    fn reset(&mut self) {
        let mut end = self.offset;
        if 16384 < end {
            end = 16384;
        }
        if let Some(reached) = self.lengths.get_mut(..end) {
            reached.fill(0);
        }
        self.offset = 0;
        self.stage = Stage::Header;
        self.counts = [0; 4];
        self.section = 0;
        self.name = Name { wire: Span::EMPTY };
        self.scan = NameScan::new(12, Compressed::Allowed);
        self.fixed = [0; 12];
        self.have = 0;
        self.record = Record {
            name: Name { wire: Span::EMPTY },
            kind: 0,
            class: 0,
            ttl: 0,
            data: Span::EMPTY,
        };
        self.data = DataRule::Opaque;
        self.opt_seen = false;
        self.out = None;
    }
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        let (name, kind, class) = match found {
            Event::Header(header) => {
                header.show(place.at.start, view);
                return;
            }
            Event::Question(question) => {
                view.open(ViewName::Is("question"), place.at);
                (question.name, question.kind, question.class)
            }
            Event::Record(section, record) => {
                let section = match section {
                    Section::Answer => "answer",
                    Section::Authority => "authority",
                    Section::Additional => "additional",
                };
                view.open(ViewName::Is(section), place.at);
                (record.name, record.kind, record.class)
            }
        };
        let name_span = place.span(name.wire);
        let at = name_span.end;
        let kind = u128::from(kind);
        let class = u128::from(class);
        view.field(ViewName::Is("name"), name_span, place.bytes(name_span));
        view.field(
            ViewName::Is("kind"),
            Span {
                start: at,
                end: at.saturating_add(2),
            },
            Value::Number(kind),
        );
        view.field(
            ViewName::Is("class"),
            Span {
                start: at.saturating_add(2),
                end: at.saturating_add(4),
            },
            Value::Number(class),
        );
        if let Event::Record(_, record) = found {
            show_record_data(record, at, place, view);
        }
        view.close();
    }
}

fn show_record_data<V: View>(record: &Record, at: usize, place: Place<'_>, view: &mut V) {
    let data = place.span(record.data);
    view.field(
        ViewName::Is("ttl"),
        Span {
            start: at.saturating_add(4),
            end: at.saturating_add(8),
        },
        Value::Number(u128::from(record.ttl)),
    );
    view.field(
        ViewName::Is("length"),
        Span {
            start: at.saturating_add(8),
            end: at.saturating_add(10),
        },
        Value::Number(record.data.len() as u128),
    );
    view.field(ViewName::Is("data"), data, place.bytes(data));
}

enum Piece {
    Header(Header),
    Question {
        kind: u16,
        class: u16,
    },
    Record {
        kind: u16,
        class: u16,
        ttl: u32,
        length: u16,
    },
    Bytes(Span),
}

impl Piece {
    fn copy(
        &self,
        bytes: &[u8],
        at: usize,
        out: &mut [u8],
        written: usize,
    ) -> Option<(usize, bool)> {
        match *self {
            Self::Header(header) => Some(copy_fixed(&header.pz_write(), at, out, written)),
            Self::Question { kind, class } => {
                let [k0, k1] = kind.to_be_bytes();
                let [c0, c1] = class.to_be_bytes();
                Some(copy_fixed(&[k0, k1, c0, c1], at, out, written))
            }
            Self::Record {
                kind,
                class,
                ttl,
                length,
            } => {
                let [k0, k1] = kind.to_be_bytes();
                let [c0, c1] = class.to_be_bytes();
                let [t0, t1, t2, t3] = ttl.to_be_bytes();
                let [l0, l1] = length.to_be_bytes();
                let part = [k0, k1, c0, c1, t0, t1, t2, t3, l0, l1];
                Some(copy_fixed(&part, at, out, written))
            }
            Self::Bytes(span) => match span.of(bytes) {
                Some(part) => Some(copy_part(part, at, out, written)),
                None => None,
            },
        }
    }
}

// Fixed octets: all of them when none is out yet and they fit, which
// copies a known count; else the part that fits.
fn copy_fixed<const N: usize>(
    part: &[u8; N],
    at: usize,
    out: &mut [u8],
    written: usize,
) -> (usize, bool) {
    if at == 0
        && let Some(to) = out.get_mut(written..written.saturating_add(N))
        && to.len() == N
    {
        to.copy_from_slice(part);
        return (N, true);
    }
    copy_part(part, at, out, written)
}

// The part of the span from `at` on that fits in `out` after `written`.
fn copy_span(bytes: &[u8], span: Span, at: usize, out: &mut [u8], written: usize) -> (usize, bool) {
    let Some(part) = span.of(bytes) else {
        return (0, true);
    };
    copy_part(part, at, out, written)
}

fn copy_part(bytes: &[u8], at: usize, out: &mut [u8], written: usize) -> (usize, bool) {
    let take = bytes
        .len()
        .saturating_sub(at)
        .min(out.len().saturating_sub(written));
    let end = at.saturating_add(take);
    let output_end = written.saturating_add(take);
    if let (Some(from), Some(to)) = (bytes.get(at..end), out.get_mut(written..output_end)) {
        to.copy_from_slice(from);
    }
    (take, end >= bytes.len())
}

// The octets from `start` to `end` as a piece, none when there are none.
const fn nonempty(start: usize, end: usize) -> Option<Piece> {
    if start < end {
        Some(Piece::Bytes(Span { start, end }))
    } else {
        None
    }
}

// Where the writer is in the current question or record.
#[derive(Clone, Copy)]
enum Part {
    Start,
    Owner,
    Fixed,
    Prefix,
    Names,
    Tail,
}

// The message as a run of pieces: the header, then each question and record
// in the order supplied. Every name, the owners and the names inside RDATA,
// goes out label by label with no pointer (`Cursor`), so a record keeps its
// meaning in any order and any place. The other octets of RDATA are copied
// as they are (RFC 3597 section 3), and RDLENGTH counts the octets written.
struct Pieces {
    header: Option<Header>,
    section: usize,
    index: usize,
    part: Part,
    cursor: Cursor,
    // The question or record being written, its first name field in
    // RDATA, and how many of those are left.
    record: Record,
    names_at: usize,
    names: u8,
}

impl Pieces {
    const fn new(header: Header) -> Self {
        Self {
            header: Some(header),
            section: 0,
            index: 0,
            part: Part::Start,
            cursor: Cursor::new(0, 0),
            record: Record {
                name: Name { wire: Span::EMPTY },
                kind: 0,
                class: 0,
                ttl: 0,
                data: Span::EMPTY,
            },
            names_at: 0,
            names: 0,
        }
    }

    fn next(
        &mut self,
        questions: &[Question],
        answers: &[Record],
        authorities: &[Record],
        additionals: &[Record],
        bytes: &[u8],
        chains: &Chains,
    ) -> Result<Option<Piece>, Error> {
        if let Some(header) = self.header.take() {
            return Ok(Some(Piece::Header(header)));
        }
        let mut found = None;
        let mut failed = None;
        while found.is_none() && failed.is_none() && self.section < 4 {
            match self.advance(questions, answers, authorities, additionals, bytes, chains) {
                Ok(piece) => found = piece,
                Err(error) => failed = Some(error),
            }
        }
        let Some(error) = failed else {
            return Ok(found);
        };
        Err(error)
    }

    // The question or record being written, a question as a record with no
    // TTL or RDATA.
    fn entry(
        &self,
        questions: &[Question],
        answers: &[Record],
        authorities: &[Record],
        additionals: &[Record],
    ) -> Option<Record> {
        let records = match self.section {
            0 => {
                return questions.get(self.index).map(|question| Record {
                    name: question.name,
                    kind: question.kind,
                    class: question.class,
                    ttl: 0,
                    data: Span::EMPTY,
                });
            }
            1 => answers,
            2 => authorities,
            _ => additionals,
        };
        match records.get(self.index) {
            Some(record) => Some(*record),
            None => None,
        }
    }

    const fn finished(&mut self) {
        self.index += 1;
        self.part = Part::Start;
    }

    // One move of the writer: a piece, or a change of part or section.
    fn advance(
        &mut self,
        questions: &[Question],
        answers: &[Record],
        authorities: &[Record],
        additionals: &[Record],
        bytes: &[u8],
        chains: &Chains,
    ) -> Result<Option<Piece>, Error> {
        match self.part {
            Part::Start => {
                let Some(record) = self.entry(questions, answers, authorities, additionals) else {
                    self.section += 1;
                    self.index = 0;
                    return Ok(None);
                };
                self.record = record;
                self.cursor = Cursor::new(record.name.wire.start, record.name.wire.end);
                self.part = Part::Owner;
                Ok(None)
            }
            Part::Owner => self.name(bytes, chains, Part::Fixed),
            Part::Fixed => self.fixed_piece(bytes, chains),
            Part::Prefix => {
                self.cursor = Cursor::new(self.names_at, self.record.data.end);
                self.part = if self.names == 0 {
                    Part::Tail
                } else {
                    Part::Names
                };
                Ok(nonempty(self.record.data.start, self.names_at))
            }
            Part::Names => {
                let piece = self.name(bytes, chains, Part::Names)?;
                if piece.is_none() {
                    self.names = self.names.saturating_sub(1);
                    if self.names == 0 {
                        self.part = Part::Tail;
                    } else {
                        self.cursor = Cursor::new(self.cursor.end, self.record.data.end);
                    }
                }
                Ok(piece)
            }
            Part::Tail => {
                self.finished();
                Ok(nonempty(self.cursor.end, self.record.data.end))
            }
        }
    }

    // The fixed fields of a question or resource record. RDLENGTH and the
    // place of the record's name fields come from its RDATA rule.
    fn fixed_piece(&mut self, bytes: &[u8], chains: &Chains) -> Result<Option<Piece>, Error> {
        let record = self.record;
        if self.section == 0 {
            self.finished();
            return Ok(Some(Piece::Question {
                kind: record.kind,
                class: record.class,
            }));
        }
        let walk = rdata_walk(record, bytes, chains)?;
        if walk.size > usize::from(u16::MAX) {
            return Err(Error::Length);
        }
        self.names_at = walk.names;
        self.names = walk.count;
        self.part = Part::Prefix;
        Ok(Some(Piece::Record {
            kind: record.kind,
            class: record.class,
            ttl: record.ttl,
            length: walk.size as u16,
        }))
    }

    // The next labels of the name under the cursor, or a move to `then`
    // once it is past the root. The cursor's steps up to the next pointer
    // give labels that follow one another in `bytes`, so they go out as
    // one span.
    fn name(&mut self, bytes: &[u8], chains: &Chains, then: Part) -> Result<Option<Piece>, Error> {
        let Some(first) = self.cursor.next(bytes, chains)? else {
            self.part = then;
            return Ok(None);
        };
        let mut end = first.end;
        while !self.cursor.done && pointer(bytes, self.cursor.at).is_none() {
            match self.cursor.next(bytes, chains)? {
                Some(span) => end = span.end,
                None => return Err(Error::Name),
            }
        }
        Ok(Some(Piece::Bytes(Span {
            start: first.start,
            end,
        })))
    }
}

/// What one pass over a record's RDATA found: where its first name field
/// starts (the end of RDATA when it has none), how many it has, and the
/// octets it is written in; and, during the pass, its rule and where it
/// is.
struct Walk {
    names: usize,
    count: u8,
    size: usize,
    rule: DataRule,
    at: usize,
}

/// A record's RDATA under its rule, the reader's (`DataRule`), with each
/// name field expanded, every label written out (RFC 1035 4.1.4: RDLENGTH
/// counts the octets as written). The name fields of every layout are
/// adjacent, two at most (SOA, MINFO, RP and PX have two): the octets
/// before them, each of them, and the octets after them. The writer's
/// pass, over a chain table the check built.
fn rdata_walk(record: Record, bytes: &[u8], chains: &Chains) -> Result<Walk, Error> {
    let end = record.data.end;
    let mut walk = Walk::new(record, bytes)?;
    walk.octets(bytes, end)?;
    if walk.rule.at_name() {
        let (size, after) = name_size(bytes, chains, walk.at, end)?;
        walk.take_name(size, after);
    }
    if walk.rule.at_name() {
        let (size, after) = name_size(bytes, chains, walk.at, end)?;
        walk.take_name(size, after);
    }
    walk.octets(bytes, end)?;
    walk.done(end)?;
    Ok(walk)
}

/// The same pass when the emitter checks its inputs: the chain table is
/// extended as each name field's pointer needs (`expand`).
fn rdata_check(record: Record, bytes: &[u8], chains: &mut Chains) -> Result<Walk, Error> {
    let end = record.data.end;
    let mut walk = Walk::new(record, bytes)?;
    walk.octets(bytes, end)?;
    if walk.rule.at_name() {
        let (size, after) = expand(bytes, chains, walk.at, end)?;
        walk.take_name(size, after);
    }
    if walk.rule.at_name() {
        let (size, after) = expand(bytes, chains, walk.at, end)?;
        walk.take_name(size, after);
    }
    walk.octets(bytes, end)?;
    walk.done(end)?;
    Ok(walk)
}

impl Walk {
    fn new(record: Record, bytes: &[u8]) -> Result<Self, Error> {
        record.data.of(bytes).ok_or(Flaw::Span)?;
        Ok(Self {
            names: record.data.end,
            count: 0,
            size: 0,
            rule: DataRule::new(
                record.kind,
                record.class,
                record.data.len(),
                record.data.start,
            )?,
            at: record.data.start,
        })
    }

    // The pass ended at the end of RDATA, and the rule accepts it there.
    fn done(&self, end: usize) -> Result<(), Error> {
        if self.at != end {
            return Err(Error::Rdata);
        }
        self.rule.finish()?;
        Ok(())
    }

    // The octets up to the next name field or the end of RDATA, each run
    // the rule passes in one move with its last octet checked.
    fn octets(&mut self, bytes: &[u8], end: usize) -> Result<(), Error> {
        let mut failed = None;
        while self.at < end && !self.rule.at_name() && failed.is_none() {
            if let Err(error) = self.run(bytes, end) {
                failed = Some(error);
            }
        }
        if let Some(error) = failed {
            return Err(error);
        }
        Ok(())
    }

    fn run(&mut self, bytes: &[u8], end: usize) -> Result<(), Error> {
        let at = self.at;
        let run = self.rule.run_length().min(end - at);
        if run == 0 {
            return Err(Error::Rdata);
        }
        self.rule.skip(run - 1);
        let last = at + (run - 1);
        let Some(&byte) = bytes.get(last) else {
            return Err(Flaw::Span.into());
        };
        self.rule.plain_byte(byte, last)?;
        self.size = self.size.saturating_add(run);
        self.at = last + 1;
        Ok(())
    }

    // The name field here was taken whole: `size` octets written, its
    // in-line octets ending before `after`.
    const fn take_name(&mut self, size: usize, after: usize) {
        if self.count == 0 {
            self.names = self.at;
        }
        self.size = self.size.saturating_add(size);
        self.count = self.count.saturating_add(1);
        self.rule.name_taken(after);
        self.at = after;
    }
}

/// Writes the validated message, filling any amount of output room.
pub struct WriteMessage<'a> {
    questions: &'a [Question],
    answers: &'a [Record],
    authorities: &'a [Record],
    additionals: &'a [Record],
    bytes: &'a [u8],
    chains: &'a Chains,
    pieces: Pieces,
    current: Option<Piece>,
    at: usize,
}

impl Emit for WriteMessage<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        loop {
            let piece = if let Some(piece) = self.current.take() {
                Some(piece)
            } else {
                self.at = 0;
                // The emitter constructor validated these same inputs.
                let Ok(piece) = self.pieces.next(
                    self.questions,
                    self.answers,
                    self.authorities,
                    self.additionals,
                    self.bytes,
                    self.chains,
                ) else {
                    return (written, true);
                };
                piece
            };
            let Some(piece) = piece else {
                return (written, true);
            };
            let Some((take, complete)) = piece.copy(self.bytes, self.at, out, written) else {
                return (written, true);
            };
            self.at = self.at.saturating_add(take);
            written = written.saturating_add(take);
            if !complete {
                self.current = Some(piece);
                return (written, false);
            }
        }
    }
}

impl NameScan {
    fn byte(
        &mut self,
        byte: u8,
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) {
        if matches!(self.result, Ok(false)) {
            self.result = self.advance_byte(byte, offset, lengths, labels);
        }
    }

    // Takes octets of the field from `bytes`, the first at `offset`, until
    // the field ends or fails or the octets run out: the octets of a label
    // in one move, each tag through `byte`. Gives how many it took.
    fn run(
        &mut self,
        bytes: &[u8],
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) -> usize {
        let mut taken = 0;
        while matches!(self.result, Ok(false)) {
            let Some(&byte) = bytes.get(taken) else {
                return taken;
            };
            if self.left == 0 {
                self.byte(byte, offset.saturating_add(taken), lengths, labels);
                taken += 1;
            } else {
                let count = (bytes.len() - taken).min(usize::from(self.left));
                self.left = self.left.saturating_sub(count as u8);
                taken += count;
            }
        }
        taken
    }

    // Each tag inside the pointer window is a label position; a pointer
    // names one that an earlier field recorded (the spec's `Table`).
    fn advance_byte(
        &mut self,
        byte: u8,
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) -> Result<bool, Error> {
        if self.at_tag() && offset < lengths.len() {
            self.record(offset, labels)?;
        }
        self.octet(byte, lengths, labels)
    }

    // Takes the octet after any label position it starts is kept; once the
    // field ends, the suffix lengths of its label positions.
    fn octet(
        &mut self,
        byte: u8,
        lengths: &mut [u8; 16384],
        labels: &LabelPositions,
    ) -> Result<bool, Error> {
        let suffix = match self.take(byte)? {
            Octet::Payload | Octet::Tag => return Ok(false),
            Octet::Root => 0,
            Octet::Pointer(target) => {
                let length = *lengths.get(target).ok_or(Error::Pointer)?;
                if length == 0 {
                    return Err(Error::Pointer);
                }
                length
            }
        };
        self.finish_name(suffix, lengths, labels)
    }

    // A tag at `offset`, inside the pointer window, is a label position:
    // keep it with the literal width before it. The window is 16384
    // octets, so `offset` fits 16 bits.
    fn record(&mut self, offset: usize, labels: &mut LabelPositions) -> Result<(), Error> {
        let Some(slot) = labels.get_mut(self.have) else {
            return Err(Error::Name);
        };
        *slot = (offset as u16, self.literal);
        self.have = self.have.checked_add(1).ok_or(Error::Length)?;
        Ok(())
    }

    fn finish_name(
        &self,
        suffix: u8,
        lengths: &mut [u8; 16384],
        labels: &LabelPositions,
    ) -> Result<bool, Error> {
        let total = self.literal.checked_add(suffix).ok_or(Error::Name)?;
        let mut valid = Ok(true);
        for &(at, before) in labels.get(..self.have).ok_or(Error::Length)? {
            if valid.is_ok() {
                match (lengths.get_mut(usize::from(at)), total.checked_sub(before)) {
                    (Some(slot), Some(size)) => *slot = size,
                    _ => valid = Err(Error::Length),
                }
            }
        }
        valid
    }
}

impl DataRule {
    fn byte(
        &mut self,
        byte: u8,
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) {
        if !matches!(self, Self::Failed(_))
            && let Err(error) = self.advance_byte(byte, offset, lengths, labels)
        {
            *self = Self::Failed(error);
        }
    }

    // A name field octet goes to its scan, which records the field's
    // labels as prior occurrences; any other to `plain_byte`.
    fn advance_byte(
        &mut self,
        byte: u8,
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) -> Result<(), Error> {
        if let Self::Names {
            skip: 0,
            left,
            scan,
            ..
        } = self
            && *left != 0
        {
            scan.byte(byte, offset, lengths, labels);
            if scan.result? {
                self.name_taken(offset.checked_add(1).ok_or(Error::Length)?);
            }
            return Ok(());
        }
        self.plain_byte(byte, offset)
    }

    // At a name field: its octets in view, the first at `offset`, as
    // `byte` would take them one by one. Gives how many it took.
    fn run_name(
        &mut self,
        bytes: &[u8],
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) -> usize {
        let Self::Names { scan, .. } = self else {
            return 0;
        };
        let taken = scan.run(bytes, offset, lengths, labels);
        match scan.result {
            Err(error) => *self = Self::Failed(error),
            Ok(true) => self.name_taken(offset.saturating_add(taken)),
            Ok(false) => {}
        }
        taken
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Tree, emit_in, run, same_however_cut};
    use fictionet_core::Piece as Input;
    use hickory_proto::op::{Message as OtherMessage, Query};
    use hickory_proto::rr::{Name as OtherName, RData, Record as OtherRecord, RecordType, rdata};
    use std::vec::Vec;

    struct Fields {
        bytes: Vec<u8>,
        flags: u16,
        questions: Vec<Question>,
        records: [Vec<Record>; 3],
    }

    impl Fields {
        fn new() -> Self {
            Self {
                bytes: vec![0; 12],
                flags: RESPONSE,
                questions: Vec::new(),
                records: Default::default(),
            }
        }
        fn name(&mut self, wire: &[u8]) -> Name {
            let start = self.bytes.len();
            self.bytes.extend(wire);
            Name {
                wire: Span {
                    start,
                    end: self.bytes.len(),
                },
            }
        }
        fn question(&mut self, wire: &[u8], kind: u16, class: u16) {
            let name = self.name(wire);
            self.bytes.extend(kind.to_be_bytes());
            self.bytes.extend(class.to_be_bytes());
            self.questions.push(Question { name, kind, class });
        }
        fn record(
            &mut self,
            section: usize,
            wire: &[u8],
            kind: u16,
            class: u16,
            data: &[u8],
        ) -> Result<(), Error> {
            let name = self.name(wire);
            // OPT's TTL holds its flags, Z among them, and TSIG's is 0
            // (RFC 6891 6.1.4, RFC 8945 4.2).
            let ttl = if matches!(kind, 41 | 250) { 0 } else { 300u32 };
            self.bytes.extend(kind.to_be_bytes());
            self.bytes.extend(class.to_be_bytes());
            self.bytes.extend(ttl.to_be_bytes());
            self.bytes.extend(
                u16::try_from(data.len())
                    .map_err(|_| Error::Length)?
                    .to_be_bytes(),
            );
            let start = self.bytes.len();
            self.bytes.extend(data);
            self.records
                .get_mut(section)
                .ok_or(Error::Length)?
                .push(Record {
                    name,
                    kind,
                    class,
                    ttl,
                    data: Span {
                        start,
                        end: self.bytes.len(),
                    },
                });
            Ok(())
        }
        // The TTL of a record already added, here and in the bytes.
        fn set_ttl(&mut self, section: usize, index: usize, ttl: u32) -> Result<(), Error> {
            let record = self
                .records
                .get_mut(section)
                .and_then(|records| records.get_mut(index))
                .ok_or(Error::Length)?;
            record.ttl = ttl;
            let at = record.data.start.checked_sub(6).ok_or(Error::Length)?;
            self.bytes
                .get_mut(at..at + 4)
                .ok_or(Error::Length)?
                .copy_from_slice(&ttl.to_be_bytes());
            Ok(())
        }
        fn message(&self) -> Message<'_> {
            let [answers, authorities, additionals] = &self.records;
            Message {
                id: 17,
                flags: self.flags,
                questions: &self.questions,
                answers,
                authorities,
                additionals,
            }
        }
    }

    fn events(wire: &[u8]) -> Result<Vec<Event>, Error> {
        Ok(run(Message::parser(), &[wire])?
            .into_iter()
            .map(Fed::found)
            .collect())
    }

    #[test]
    fn fixed_headers_and_addresses_roundtrip_at_every_cut() {
        fn roundtrip<T>(value: T, wire: &[u8])
        where
            T: FromBytes + PartialEq + core::fmt::Debug,
        {
            let mut joined = wire.to_vec();
            joined.extend([42; 3]);
            assert_eq!(T::read_from_prefix(&joined), Ok((value, &[42; 3][..])));
            for cut in 0..wire.len() {
                assert!(T::read_from_prefix(&wire[..cut]).is_err());
            }
        }
        for id in [0, 37, u16::MAX] {
            for flags in [0, 0x0100, 0x8583, 0x0030, 0x780f] {
                let value = Header::new(id, flags, 2, 7, 0, u16::MAX);
                let wire = value.as_bytes();
                assert_eq!(u16::from_be_bytes([wire[0], wire[1]]), id);
                assert_eq!(u16::from_be_bytes([wire[2], wire[3]]), flags);
                assert_eq!(u16::from_be_bytes([wire[10], wire[11]]), u16::MAX);
                roundtrip(value, &wire);
            }
        }
        for address in [[0; 4], [192, 0, 2, 19], [255; 4]] {
            let value = A { address };
            assert_eq!(value.as_bytes(), address);
            roundtrip(value, &value.as_bytes());
        }
        for address in [[0; 16], [0x20; 16], [255; 16]] {
            let value = Aaaa { address };
            assert_eq!(value.as_bytes(), address);
            roundtrip(value, &value.as_bytes());
        }
    }

    fn roundtrip(fields: &Fields) -> Result<Vec<u8>, Error> {
        let value = fields.message();
        let mut scratch = Scratch::new();
        let wire = emit_in(value.emitter(&fields.bytes, &mut scratch)?, 4096);
        for room in [1, 2, 7] {
            assert_eq!(
                emit_in(value.emitter(&fields.bytes, &mut scratch)?, room),
                wire
            );
        }
        let found = events(&wire)?;
        let header = found.first().ok_or(Flaw::Cut)?;
        let Event::Header(header) = header else {
            return Err(Error::Rdata);
        };
        assert_eq!(header.id.get(), value.id);
        assert_eq!(usize::from(header.questions.get()), value.questions.len());
        assert_eq!(usize::from(header.answers.get()), value.answers.len());
        assert_eq!(
            usize::from(header.authorities.get()),
            value.authorities.len()
        );
        assert_eq!(
            usize::from(header.additionals.get()),
            value.additionals.len()
        );
        let mut wanted = Vec::new();
        for question in value.questions {
            wanted.push((None, question.name, question.kind, question.class, 0, None));
        }
        for (section, records) in [
            (Section::Answer, value.answers),
            (Section::Authority, value.authorities),
            (Section::Additional, value.additionals),
        ] {
            for record in records {
                let (name, kind, class, ttl) = (record.name, record.kind, record.class, record.ttl);
                wanted.push((Some(section), name, kind, class, ttl, Some(*record)));
            }
        }
        assert_eq!(found.len(), wanted.len() + 1);
        for (event, (section, name, kind, class, ttl, record)) in found.iter().skip(1).zip(wanted) {
            let (found_section, found_name, found_kind, found_class, found_ttl, found_record) =
                match *event {
                    Event::Question(q) => (None, q.name, q.kind, q.class, 0, None),
                    Event::Record(s, r) => (Some(s), r.name, r.kind, r.class, r.ttl, Some(r)),
                    Event::Header(_) => return Err(Error::Length),
                };
            assert_eq!(
                (found_section, found_kind, found_class, found_ttl),
                (section, kind, class, ttl)
            );
            assert_eq!(
                meaning_of_name(&wire, found_name)?,
                meaning_of_name(&fields.bytes, name)?
            );
            if let (Some(found_record), Some(record)) = (found_record, record) {
                assert_eq!(
                    meaning_of_rdata(&wire, &found_record)?,
                    meaning_of_rdata(&fields.bytes, &record)?
                );
            }
        }
        Ok(wire)
    }

    /// What a name field means: its labels, exactly as spelled, read with
    /// the independent `Labels` walk. Also checks that an emitted name
    /// field carries no pointer when `literal` holds.
    fn meaning_of_name(bytes: &[u8], name: Name) -> Result<Vec<Vec<u8>>, Error> {
        Ok(name.labels(bytes)?.map(<[u8]>::to_vec).collect())
    }

    /// What RDATA means: the fixed octets as they are, and each embedded
    /// name by its labels. Where the names sit is the RDATA rule's.
    fn meaning_of_rdata(bytes: &[u8], record: &Record) -> Result<Vec<Vec<Vec<u8>>>, Error> {
        let chains = Chains::new(bytes, bytes.len());
        let walk = rdata_walk(*record, bytes, &chains)?;
        let mut at = walk.names;
        let mut parts = vec![vec![
            bytes.get(record.data.start..at).ok_or(Flaw::Span)?.to_vec(),
        ]];
        for _ in 0..walk.count {
            let (_, end) = name_size(bytes, &chains, at, record.data.end)?;
            parts.push(meaning_of_name(
                bytes,
                Name {
                    wire: Span { start: at, end },
                },
            )?);
            at = end;
        }
        parts.push(vec![
            bytes.get(at..record.data.end).ok_or(Flaw::Span)?.to_vec(),
        ]);
        Ok(parts)
    }

    /// Every name field the parser reports in `wire` is written in line.
    fn no_pointers(wire: &[u8]) -> Result<(), Error> {
        for event in events(wire)? {
            let name = match event {
                Event::Question(q) => q.name,
                Event::Record(_, r) => r.name,
                Event::Header(_) => continue,
            };
            let expanded: usize = name
                .labels(wire)?
                .map(|label| label.len() + 1)
                .sum::<usize>()
                + 1;
            assert_eq!(name.wire.len(), expanded);
        }
        Ok(())
    }

    #[test]
    fn messages_agree_with_an_independent_encoder_and_decoder() -> Result<(), Error> {
        let name = OtherName::from_ascii("www.example.test.").map_err(|_| Error::Name)?;
        let mut other = OtherMessage::query();
        other
            .queries
            .push(Query::query(name.clone(), RecordType::A));
        let record = OtherRecord::from_rdata(name, 300, RData::A(rdata::A::new(192, 0, 2, 7)));
        other.answers.push(record.clone());
        other.authorities.push(record.clone());
        other.additionals.push(record);
        let wire = other.to_vec().map_err(|_| Error::Length)?;
        let found = same_however_cut(Message::parser, &wire)?;
        let mut header = None;
        let mut questions = Vec::new();
        let mut records: [Vec<Record>; 3] = Default::default();
        let mut compressed = false;
        for out in found {
            match out.found() {
                Event::Header(value) => header = Some(value),
                Event::Question(value) => {
                    let query = other.queries.get(questions.len()).ok_or(Error::Length)?;
                    assert!(value.name.labels(&wire)?.eq(query.name().iter()));
                    assert_eq!(value.kind, u16::from(query.query_type()));
                    questions.push(value);
                }
                Event::Record(section, value) => {
                    let index = match section {
                        Section::Answer => 0,
                        Section::Authority => 1,
                        Section::Additional => 2,
                    };
                    let source = match section {
                        Section::Answer => &other.answers,
                        Section::Authority => &other.authorities,
                        Section::Additional => &other.additionals,
                    };
                    let record = source.first().ok_or(Error::Rdata)?;
                    let labels: Vec<_> = value.name.labels(&wire)?.collect();
                    assert!(labels.iter().copied().eq(record.name.iter()));
                    let expanded = labels.iter().fold(1usize, |sum, label| {
                        sum.saturating_add(label.len()).saturating_add(1)
                    });
                    compressed |= value.name.wire.len() < expanded;
                    assert_eq!(value.ttl, record.ttl);
                    records.get_mut(index).ok_or(Error::Length)?.push(value);
                }
            }
        }
        assert!(compressed);
        let header = header.ok_or(Flaw::Cut)?;
        let [answers, authorities, additionals] = &records;
        let value = Message {
            id: header.id.get(),
            flags: header.flags.get(),
            questions: &questions,
            answers,
            authorities,
            additionals,
        };
        let output = emit_in(value.emitter(&wire, &mut Scratch::new())?, 7);
        assert_eq!(
            OtherMessage::from_vec(&output).map_err(|_| Error::Rdata)?,
            other
        );
        assert_message_view_covers(&wire)?;
        Ok(())
    }

    fn assert_message_view_covers(wire: &[u8]) -> Result<(), Error> {
        for base in [0, 7] {
            let mut input = vec![0; base];
            input.extend_from_slice(wire);
            let mut tree = Tree::default();
            fictionet_codec::view::read(&mut Message::parser(), &input, base, &mut tree)?;
            tree.closed();
            tree.covers(Span {
                start: base,
                end: input.len(),
            });
        }
        Ok(())
    }

    #[test]
    fn root_literal_suffix_and_chained_names_expand_without_copying() -> Result<(), Error> {
        let mut prefix = vec![0; 12];
        prefix.extend(b"\x03www\x07example\0");
        let chain = u16::try_from(prefix.len()).map_err(|_| Error::Length)?;
        prefix.extend([0xc0, 12]);
        for name in [
            &b"\0"[..],
            &b"\x03A\0\xff\0"[..],
            &b"\xc0\x0c"[..],
            &b"\x03ftp\xc0\x10"[..],
            &(chain | 0xc000).to_be_bytes()[..],
        ] {
            let mut bytes = prefix.clone();
            bytes.extend(name);
            let out = same_however_cut(|| Name::parser(&prefix), name)?;
            let found = out.first().ok_or(Flaw::Cut)?.found();
            let labels = found.labels(&bytes)?;
            for label in labels {
                let start = label.as_ptr() as usize;
                let end = bytes.as_ptr() as usize;
                assert!(
                    start >= end
                        && start.saturating_sub(end).saturating_add(label.len()) <= bytes.len()
                );
                assert!(label.len() <= 63);
            }
            assert_eq!(found.wire.of(&bytes), Some(name));
            let mut tree = Tree::default();
            fictionet_codec::view::read(
                &mut Name::parser(&prefix),
                &bytes,
                prefix.len(),
                &mut tree,
            )?;
            tree.closed();
            tree.covers(Span {
                start: prefix.len(),
                end: bytes.len(),
            });
        }
        Ok(())
    }

    fn wire_pointer(at: usize) -> Result<[u8; 2], Error> {
        if at >= 16_384 {
            return Err(Error::Pointer);
        }
        let at = u16::try_from(at).map_err(|_| Error::Pointer)?;
        Ok((at | 0xc000).to_be_bytes())
    }

    fn compression_history_chain(count: usize) -> Result<(), Error> {
        let mut prefix = vec![0; 12];
        let questions = u16::try_from(count + 1).map_err(|_| Error::Length)?;
        prefix[4..6].copy_from_slice(&questions.to_be_bytes());
        prefix.extend([0, 0, 1, 0, 1]);
        let mut last = 12;
        for _ in 1..count {
            let pointer = wire_pointer(last)?;
            last = prefix.len();
            prefix.extend(pointer);
            prefix.extend([0, 1, 0, 1]);
        }
        let parser = Name::parser(std::hint::black_box(&prefix));
        assert_eq!(suffix_length(&prefix, last, prefix.len())?.0, 1);
        let pointer = wire_pointer(last)?;
        let out = run(parser, &[&pointer])?;
        assert_eq!(
            out.first().ok_or(Flaw::Cut)?.found().wire,
            Span {
                start: prefix.len(),
                end: prefix.len() + 2,
            }
        );
        Ok(())
    }

    #[test]
    fn compression_history_chain_small() -> Result<(), Error> {
        compression_history_chain(128)
    }

    #[test]
    fn compression_history_chain_medium() -> Result<(), Error> {
        compression_history_chain(512)
    }

    #[test]
    fn compression_history_chain_large() -> Result<(), Error> {
        compression_history_chain(2048)
    }

    #[test]
    fn compression_history_chain_window() -> Result<(), Error> {
        compression_history_chain(2700)
    }

    #[test]
    fn message_emitter_validates_chained_names_in_one_parser_pass() -> Result<(), Error> {
        let mut fields = Fields::new();
        // RFC 9619 section 4 limits OPCODE 0 to one question, not the others.
        fields.flags = STATUS;
        fields.question(b"\0", 1, 1);
        let mut previous = 12;
        for _ in 0..2700 {
            let pointer = wire_pointer(previous)?;
            previous = fields.bytes.len();
            fields.question(&pointer, 1, 1);
        }
        let value = fields.message();
        let wire = emit_in(value.emitter(&fields.bytes, &mut Scratch::new())?, 4096);
        assert_eq!(events(&wire)?.len(), fields.questions.len() + 1);

        no_pointers(&wire)?;

        // A pointer means what the borrowed bytes hold at its target: the
        // zero octet of QTYPE reads as the root, written in line. A pointer
        // to itself is not earlier and is refused.
        let last = fields.questions.last().ok_or(Error::Length)?.name;
        let low = last.wire.start + 1;
        *fields.bytes.get_mut(low).ok_or(Error::Length)? = 13;
        *fields.bytes.get_mut(last.wire.start).ok_or(Error::Length)? = 0xc0;
        assert!(name_field(last, &fields.bytes).is_ok());
        roundtrip(&fields)?;
        let [high_byte, low_byte] = wire_pointer(last.wire.start)?;
        *fields.bytes.get_mut(low).ok_or(Error::Length)? = low_byte;
        *fields.bytes.get_mut(last.wire.start).ok_or(Error::Length)? = high_byte;
        assert!(
            fields
                .message()
                .emitter(&fields.bytes, &mut Scratch::new())
                .is_err()
        );
        Ok(())
    }

    /// A pointer after `prefix` to each offset in the pointer window reads
    /// exactly when a valid suffix starts there.
    fn check_history(prefix: &[u8]) {
        for at in 12..prefix.len().min(16384) {
            let expected = suffix_length(prefix, at, prefix.len()).is_ok();
            let pointer = wire_pointer(at).expect("an offset in the pointer window");
            let read = run(Name::parser(prefix), &[&pointer]).is_ok();
            assert_eq!(read, expected, "suffix at {at}");
        }
    }

    #[test]
    fn compression_history_matches_independent_suffix_validation() {
        for end in [255, 256, 257, 16383, 16384, 16385] {
            let mut prefix = vec![0xff; end];
            prefix[12] = 0;
            prefix[end - 2] = 0xc0;
            prefix[end - 1] = 12;
            check_history(&prefix);
        }
        for bytes in [
            &b"\x01x\xc0\x0c"[..],
            &b"\x01\0\xc0\x0d"[..],
            &b"\x02\0\0\xc0\x0d"[..],
        ] {
            let mut prefix = vec![0; 12];
            prefix.extend(bytes);
            check_history(&prefix);
        }
        let mut prefix = vec![0; 12];
        let mut state = 17u32;
        for _ in 0..128 {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            match state % 6 {
                0 => prefix.push(0),
                1 => prefix.extend([1, state.to_le_bytes()[0], 0]),
                2 => {
                    let target = 12 + state as usize % (prefix.len() - 11);
                    prefix.extend(wire_pointer(target).expect("fixture offset fits a pointer"));
                }
                3 => prefix.extend([1, state.to_le_bytes()[0], 0xc0, 12]),
                4 => prefix.extend([63, 0xff, 0, 0xc0]),
                _ => prefix.extend([0x40, 0x80, 0xff, state.to_le_bytes()[0]]),
            }
            check_history(&prefix);
        }
    }

    #[test]
    fn compression_history_keeps_names_crossing_the_pointer_window() {
        for tail in [&b"\0"[..], &b"\xc0\x0c"[..]] {
            let mut prefix = vec![0xff; 16383];
            prefix[12] = 0;
            for length in [63u8, 63, 63, 61] {
                prefix.push(length);
                prefix.extend(core::iter::repeat_n(b'x', usize::from(length)));
            }
            prefix.extend(tail);
            check_history(&prefix);
            assert!(run(Name::parser(&prefix), &[b"\xff\xff"]).is_ok());
            assert!(run(Name::parser(&prefix), &[b"\x01x\xff\xff"]).is_err());
            assert_eq!(prefix.pop(), Some(tail[tail.len() - 1]));
            check_history(&prefix);
            assert!(run(Name::parser(&prefix), &[b"\xff\xff"]).is_err());
        }
    }

    #[test]
    fn all_record_shapes_roundtrip_and_are_independent_of_cuts() -> Result<(), Error> {
        for (kind, data) in [
            (1, &b"\xc0\0\x02\x01"[..]),
            (28, &[0u8; 16][..]),
            (2, &b"\xc0\x0c"[..]),
            (3, &b"\0"[..]),
            (4, &b"\0"[..]),
            (5, &b"\0"[..]),
            (7, &b"\0"[..]),
            (8, &b"\0"[..]),
            (9, &b"\0"[..]),
            (12, &b"\0"[..]),
            (6, &[0u8; 22][..]),
            (14, &b"\0\0"[..]),
            (15, &b"\0\x01\0"[..]),
            (13, &b"\x01a\0"[..]),
            (16, &b"\x03txt\0"[..]),
            (11, &[0u8; 5][..]),
            (10, &b""[..]),
            (65000, &b"opaque"[..]),
            // The extension formats the spec reads (`extensionLayout`).
            (
                24,
                &b"\0\x01\x08\x02\0\0\x01\x2c\0\0\0\0\0\0\0\0\0\x01\x01s\0sig"[..],
            ),
            (25, &b"\x01\0\x03\x08key"[..]),
            (30, &b"\x01n\0\x40\0\0\x02"[..]),
            (35, &b"\0\x0a\0\x14\x01S\0\0\x01r\0"[..]),
            (36, &b"\0\x05\x01k\0"[..]),
            (38, &[0u8; 17][..]),
            (38, &b"\x40\0\0\0\0\0\0\0\x01\x01p\0"[..]),
            (39, &b"\x01d\0"[..]),
            (43, &b"\x30\x39\x08\x02digest"[..]),
            (
                46,
                &b"\0\x01\x08\x02\0\0\x01\x2c\0\0\0\0\0\0\0\0\0\x01\x01z\0sig"[..],
            ),
            (47, &b"\x01n\0\0\x01\x40\x01\x01\x80"[..]),
            (64, &b"\0\x01\0\0\x01\0\x02h2\0\x03\0\x02\x01\xbb"[..]),
            (65, &b"\0\0\x01h\0"[..]),
            (
                250,
                &b"\x04hmac\0\0\0\0\0\0\x01\x01\x2c\0\x02ab\x12\x34\0\0\0\x01o"[..],
            ),
            (257, &b"\0\x05issueca"[..]),
        ] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", kind, 1);
            if kind == 250 {
                // TSIG only last in the additional section, CLASS ANY
                // (RFC 8945 4.1, 4.2).
                fields.record(2, b"\xc0\x0c", kind, 255, data)?;
            } else {
                for section in 0..3 {
                    fields.record(section, b"\xc0\x0c", kind, 1, data)?;
                }
            }
            let wire = roundtrip(&fields)?;
            same_however_cut(Message::parser, &wire)?;
        }
        roundtrip(&Fields::new())?;
        Ok(())
    }

    #[test]
    fn malformed_record_shapes_fail_in_both_directions() -> Result<(), Error> {
        for (kind, data) in [
            (1, &b""[..]),
            (1, &[0u8; 5][..]),
            (28, &[0u8; 15][..]),
            (2, &b""[..]),
            (2, &b"\0\0"[..]),
            (6, &[0u8; 21][..]),
            (6, &[0u8; 23][..]),
            (14, &b"\0"[..]),
            (15, &b"\0\0"[..]),
            (13, &b"\0"[..]),
            (13, &b"\0\0\0"[..]),
            (16, &b""[..]),
            (16, &b"\x02x"[..]),
            (11, &[0u8; 4][..]),
            (24, &[0u8; 18][..]),
            (25, &b"\x01\0\x03"[..]),
            (30, &b"\0"[..]),
            (30, &b"\0\x40\0\0\0"[..]),
            (35, &b"\0\x0a\0\x14\x01"[..]),
            (35, &b"\0\x0a\0\x14\0\0\0\x01r\0\0"[..]),
            (38, &[129][..]),
            (38, &[0u8; 16][..]),
            (38, &b"\x40\0\0\0\0\0\0\0\x01"[..]),
            (39, &b"\x01d\0\0"[..]),
            (43, &b"\0\x01\x08"[..]),
            (47, &b"\0\0\0"[..]),
            (47, &b"\0\x01\x01\x40\0\x01\x40"[..]),
            (47, &b"\0\0\x21\0"[..]),
            (64, &b"\0\x01\0\0\x03\0\0\0\x01\0\0"[..]),
            (64, &b"\0\x01\0\0\x01\0\x02h"[..]),
            (250, &b"\0\0\0\0\0\0\0\x01\x2c\0\x01"[..]),
            (250, &b"\0\0\0\0\0\0\0\x01\x2c\0\0\x12\x34\0\0\0\0\0"[..]),
            (257, &b"\0\0"[..]),
            (257, &b"\0\x03i-e"[..]),
        ] {
            let mut fields = Fields::new();
            fields.record(0, b"\0", kind, 1, data)?;
            assert!(
                fields
                    .message()
                    .emitter(&fields.bytes, &mut Scratch::new())
                    .is_err()
            );
            let mut wire = fields.bytes;
            *wire.get_mut(7).ok_or(Error::Length)? = 1;
            assert!(events(&wire).is_err());
        }
        Ok(())
    }

    /// The borrowed bytes of `fields` as a message: the header counts its
    /// questions and records.
    fn as_message(fields: &Fields) -> Result<Vec<u8>, Error> {
        let mut wire = fields.bytes.clone();
        let counts = [
            fields.questions.len(),
            fields.records[0].len(),
            fields.records[1].len(),
            fields.records[2].len(),
        ];
        for (at, count) in [4usize, 6, 8, 10].into_iter().zip(counts) {
            let count = u16::try_from(count).map_err(|_| Error::Length)?;
            wire.get_mut(at..at + 2)
                .ok_or(Error::Length)?
                .copy_from_slice(&count.to_be_bytes());
        }
        Ok(wire)
    }

    #[test]
    fn names_of_newer_formats_are_never_read_compressed_and_written_in_full() -> Result<(), Error> {
        // RFC 3597 section 4: only the RFC 1035 types and the legacy ones a
        // receiver decompresses may carry a pointer (the spec's
        // `decodeRDataNames` reads the others with an empty table). A
        // writer handed such a pointer writes the name out in full.
        let mut sig = vec![0u8; 18];
        sig.extend(b"\xc0\x0csig");
        let mut tsig = b"\xc0\x0c".to_vec();
        tsig.extend([0, 0, 0, 0, 0, 1, 1, 44, 0, 0, 0x12, 0x34, 0, 0, 0, 0]);
        for (kind, data) in [
            (36u16, &b"\0\x05\xc0\x0c"[..]),
            (38, b"\x40\0\0\0\0\0\0\0\x01\xc0\x0c"),
            (39, b"\xc0\x0c"),
            (46, &sig),
            (47, b"\xc0\x0c\0\x01\x40"),
            (64, b"\0\x01\xc0\x0c"),
            (250, &tsig),
        ] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", 1, 1);
            if kind == 250 {
                // TSIG goes last in the additional section, CLASS ANY and
                // TTL 0 (RFC 8945 4.2).
                fields.record(2, b"\xc0\x0c", kind, 255, data)?;
                fields.set_ttl(2, 0, 0)?;
            } else {
                fields.record(0, b"\xc0\x0c", kind, 1, data)?;
            }
            assert_eq!(
                events(&as_message(&fields)?),
                Err(Error::Pointer),
                "TYPE {kind}"
            );
            let wire = roundtrip(&fields)?;
            same_however_cut(Message::parser, &wire)?;
        }
        Ok(())
    }

    /// What our reader makes of `wire`: the error it refuses it with, and
    /// whether it found OPT; or None when it reads it whole.
    fn refusal(wire: &[u8]) -> Option<(Error, bool)> {
        let mut reader = Message::parser();
        let mut input = Input::new(wire);
        loop {
            reader.step(Time(0), &mut input);
            match reader.next() {
                Some(Ok(fed)) if fed.is_last() => return None,
                Some(Err(error)) => return Some((error, reader.opt_present())),
                None if input.is_empty() => {
                    return reader
                        .end()
                        .err()
                        .map(|error| (error, reader.opt_present()));
                }
                Some(Ok(_)) | None => {}
            }
        }
    }

    /// An OPT record to place: its section, owner and RDATA.
    type OptRecord<'a> = (usize, &'a [u8], &'a [u8]);

    #[test]
    fn opt_rules_bind_the_reader_and_the_writer() -> Result<(), Error> {
        // RFC 6891 6.1.1 and 6.1.2: one OPT, in the additional section,
        // owned by the root, its options filling RDATA.
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        fields.record(2, b"\0", 41, 1232, b"\0\x0a\0\x02ab\0\x0c\0\0")?;
        let wire = roundtrip(&fields)?;
        same_however_cut(Message::parser, &wire)?;
        assert_eq!(refusal(&wire), None);
        let one_opt = [(2usize, &b"\0"[..], &b""[..])];
        let two_opts = [(2, &b"\0"[..], &b""[..]), (2, b"\0", b"")];
        let cases: [(&[OptRecord<'_>], OptFault); 6] = [
            (&[(0, b"\0", b"")], OptFault::OutsideAdditional),
            (&[(1, b"\0", b"")], OptFault::OutsideAdditional),
            (&[(2, b"\x01x\0", b"")], OptFault::NameNotRoot),
            (&[(2, b"\0", b"\0\x0a\0\x04ab")], OptFault::OptionPastEnd),
            (&[(2, b"\0", b"\0")], OptFault::OptionPastEnd),
            (&two_opts, OptFault::Multiple),
        ];
        for (records, fault) in cases {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", 1, 1);
            for &(section, owner, data) in records {
                fields.record(section, owner, 41, 1232, data)?;
            }
            let wire = as_message(&fields)?;
            assert_eq!(refusal(&wire), Some((Error::Opt(fault), true)), "{fault:?}");
            assert!(matches!(
                fields.message().emitter(&fields.bytes, &mut Scratch::new()),
                Err(Error::Opt(found)) if found == fault
            ));
        }
        // A record cut after TYPE 41 is OPT too (the spec's `optScan`);
        // a message refused before any OPT is not.
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        for &(section, owner, data) in &one_opt {
            fields.record(section, owner, 41, 1232, data)?;
        }
        let wire = as_message(&fields)?;
        let cut = wire.len() - 6;
        assert_eq!(
            refusal(wire.get(..cut).ok_or(Flaw::Span)?),
            Some((Flaw::Cut.into(), true))
        );
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        fields.record(2, b"\0", 1, 1, b"\0\0\0")?;
        fields.record(2, b"\0", 41, 1232, b"")?;
        assert_eq!(refusal(&as_message(&fields)?), Some((Error::Rdata, false)));
        Ok(())
    }

    #[test]
    fn tags_pointers_and_expanded_name_lengths_are_checked() -> Result<(), Error> {
        let prefix = [0; 12];
        for name in [
            &b"\x40\0"[..],
            &b"\x80\0"[..],
            &b"\x03ab"[..],
            &b"\xc0"[..],
            &b"\xc0\0"[..],
            &b"\xc0\x0c"[..],
            &b"\xff\xff"[..],
        ] {
            assert!(run(Name::parser(&prefix), &[name]).is_err());
        }
        let mut boundary = Vec::new();
        for length in [63u8, 63, 63, 61] {
            boundary.push(length);
            boundary.extend(core::iter::repeat_n(b'x', usize::from(length)));
        }
        boundary.push(0);
        assert!(run(Name::parser(&prefix), &[&boundary]).is_ok());
        let mut too_long = boundary.clone();
        too_long.pop();
        too_long.extend([1, b'x', 0]);
        assert!(run(Name::parser(&prefix), &[&too_long]).is_err());
        let mut history = prefix.to_vec();
        history.extend(boundary);
        assert!(run(Name::parser(&history), &[b"\xc0\x0c"]).is_ok());
        assert!(run(Name::parser(&history), &[b"\x01x\xc0\x0c"]).is_err());
        // The borrowed pointer means the octets at its target (here an
        // interior zero octet, the root); the output spells that in line.
        let mut fields = Fields::new();
        // RFC 9619 section 4 limits OPCODE 0 to one question, not the others.
        fields.flags = STATUS;
        fields.question(b"\x01\0\0", 1, 1);
        fields.question(b"\xc0\x0d", 1, 1);
        no_pointers(&roundtrip(&fields)?)?;
        Ok(())
    }

    #[test]
    fn incomplete_counts_reserved_flags_and_payload_spans_are_rejected() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        fields.record(0, b"\xc0\x0c", 1, 1, &[0; 4])?;
        let wire = roundtrip(&fields)?;
        for cut in 1..wire.len() {
            assert!(events(wire.get(..cut).ok_or(Flaw::Span)?).is_err());
        }
        for at in [4usize, 6, 8, 10] {
            let mut bad = wire.clone();
            let field = bad
                .get_mut(at..at.saturating_add(2))
                .and_then(|bytes| bytes.first_chunk_mut::<2>())
                .ok_or(Error::Length)?;
            *field = u16::from_be_bytes(*field)
                .checked_add(1)
                .ok_or(Error::Length)?
                .to_be_bytes();
            assert!(events(&bad).is_err());
        }
        // Z binds senders (RFC 1035 4.1.1, RFC 6895 2): the reader reads
        // it as sent, the writer refuses to send it.
        let mut zed = wire;
        *zed.get_mut(3).ok_or(Error::Length)? |= 0x40;
        match events(&zed)?.first() {
            Some(Event::Header(header)) => assert_eq!(header.flags.get() & 0x0040, 0x0040),
            _ => return Err(Error::Length),
        }
        let mut value = fields.message();
        value.flags |= 0x0040;
        assert!(value.emitter(&fields.bytes, &mut Scratch::new()).is_err());
        for span in [
            Span {
                start: 1,
                end: usize::MAX,
            },
            Span { start: 2, end: 1 },
        ] {
            assert!(
                Name { wire: span }
                    .emitter(&fields.bytes, &mut Scratch::new())
                    .is_err()
            );
        }
        Ok(())
    }

    #[test]
    fn emitters_refuse_unrepresentable_counts_lengths_and_record_spans() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(b"\0", 1, 1);
        let question = *fields.questions.first().ok_or(Error::Length)?;
        fields.questions = vec![question; usize::from(u16::MAX).saturating_add(1)];
        assert!(
            fields
                .message()
                .emitter(&fields.bytes, &mut Scratch::new())
                .is_err()
        );
        let mut fields = Fields::new();
        fields.record(0, b"\0", 65000, 1, &[])?;
        fields
            .bytes
            .resize(usize::from(u16::MAX).saturating_add(1), 0);
        for data in [
            Span {
                start: 1,
                end: usize::MAX,
            },
            Span { start: 2, end: 1 },
            Span {
                start: 0,
                end: fields.bytes.len(),
            },
        ] {
            fields
                .records
                .get_mut(0)
                .and_then(|records| records.first_mut())
                .ok_or(Error::Length)?
                .data = data;
            assert!(
                fields
                    .message()
                    .emitter(&fields.bytes, &mut Scratch::new())
                    .is_err()
            );
        }
        Ok(())
    }

    /// The fault `Message::emitter` refuses `fields` with, sent with
    /// `flags`; or None when it writes them, and then the reader reads
    /// what it wrote whole.
    fn sender_fault(fields: &Fields, flags: u16) -> Result<Option<SenderFault>, Error> {
        let mut value = fields.message();
        value.flags = flags;
        match value.emitter(&fields.bytes, &mut Scratch::new()) {
            Ok(writer) => {
                let wire = emit_in(writer, 4096);
                same_however_cut(Message::parser, &wire)?;
                Ok(None)
            }
            Err(Error::Sender(fault)) => Ok(Some(fault)),
            Err(error) => Err(error),
        }
    }

    /// Two A records in `section`, the first with `class` and `ttl`.
    fn two_records(section: usize, class: u16, ttl: u32) -> Result<Fields, Error> {
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        fields.record(section, b"\xc0\x0c", 1, class, &[192, 0, 2, 1])?;
        fields.set_ttl(section, 0, ttl)?;
        fields.record(section, b"\xc0\x0c", 1, 1, &[192, 0, 2, 2])?;
        Ok(fields)
    }

    const RESPONSE: u16 = 0x8180;
    const QUERY: u16 = 0x0100;
    // A response with OPCODE 2, STATUS.
    const STATUS: u16 = 0x9180;

    #[test]
    fn ttls_and_query_only_types_bind_the_writer() -> Result<(), Error> {
        // RFC 2181 section 8: TTLs are sent below 2^31. The reader reads
        // the sign bit as it is.
        for section in 0..3 {
            let fields = two_records(section, 1, 0x7fff_ffff)?;
            assert_eq!(sender_fault(&fields, RESPONSE)?, None);
            let fields = two_records(section, 1, 0x8000_0000)?;
            assert_eq!(sender_fault(&fields, RESPONSE)?, Some(SenderFault::Ttl));
            assert!(events(&as_message(&fields)?).is_ok());
        }
        // RFC 1035 3.2.3: 251 to 255 are QTYPEs; 250 and 256 are not.
        for kind in 251u16..=255 {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", kind, 1);
            assert_eq!(sender_fault(&fields, QUERY)?, None);
            fields.record(0, b"\xc0\x0c", kind, 1, &[])?;
            assert_eq!(
                sender_fault(&fields, RESPONSE)?,
                Some(SenderFault::QueryOnlyType),
                "TYPE {kind}"
            );
            assert!(events(&as_message(&fields)?).is_ok());
        }
        let mut fields = Fields::new();
        fields.record(0, b"\0", 256, 1, &[1, 2])?;
        assert_eq!(sender_fault(&fields, RESPONSE)?, None);
        Ok(())
    }

    #[test]
    fn class_any_and_tsig_only_as_the_last_meta_record() -> Result<(), Error> {
        let mut tsig = b"\0".to_vec();
        tsig.extend([0, 0, 0, 0, 0, 1, 1, 44, 0, 0, 0x12, 0x34, 0, 0, 0, 0]);
        let mut sig0 = vec![0u8; 18];
        sig0.extend(b"\0sig");
        let mut sig = sig0.clone();
        if let Some(covered) = sig.get_mut(1) {
            *covered = 1;
        }
        // CLASS ANY on an ordinary record: never in answer or authority,
        // and in additional only on TSIG and SIG(0) (RFC 1035 3.2.5, RFC
        // 6891 6.1.1).
        for section in 0..3 {
            let fields = two_records(section, 255, 300)?;
            assert_eq!(
                sender_fault(&fields, RESPONSE)?,
                Some(SenderFault::AnyClass)
            );
            assert!(events(&as_message(&fields)?).is_ok());
        }
        // TSIG: additional only, CLASS ANY, TTL 0 (RFC 8945 4.1, 4.2).
        for (section, class, ttl, fault) in [
            (0, 255, 0, Some(SenderFault::Tsig)),
            (1, 255, 0, Some(SenderFault::Tsig)),
            (2, 1, 0, Some(SenderFault::Tsig)),
            (2, 255, 1, Some(SenderFault::Tsig)),
            (2, 255, 0, None),
        ] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", 1, 1);
            fields.record(section, b"\0", 250, class, &tsig)?;
            fields.set_ttl(section, 0, ttl)?;
            assert_eq!(
                sender_fault(&fields, RESPONSE)?,
                fault,
                "{section} {class} {ttl}"
            );
        }
        // SIG(0) may have CLASS ANY in additional; a SIG covering a TYPE
        // may not.
        for (data, fault) in [(&sig0, None), (&sig, Some(SenderFault::AnyClass))] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", 1, 1);
            fields.record(2, b"\0", 24, 255, data)?;
            assert_eq!(sender_fault(&fields, RESPONSE)?, fault);
        }
        Ok(())
    }

    #[test]
    fn nothing_follows_tsig_or_sig0() -> Result<(), Error> {
        let mut tsig = b"\0".to_vec();
        tsig.extend([0, 0, 0, 0, 0, 1, 1, 44, 0, 0, 0x12, 0x34, 0, 0, 0, 0]);
        let mut sig0 = vec![0u8; 18];
        sig0.extend(b"\0sig");
        // Nothing after TSIG or SIG(0), OPT included (RFC 6891 6.1.1).
        for (kind, class, data) in [(250u16, 255u16, &tsig), (24, 1, &sig0)] {
            for (after_kind, after_class, after) in [
                (1u16, 1u16, &[192u8, 0, 2, 1][..]),
                (41, 1232, &[][..]),
                (250, 255, &tsig[..]),
            ] {
                let mut fields = Fields::new();
                fields.question(b"\x01x\0", 1, 1);
                fields.record(2, b"\0", kind, class, data)?;
                fields.set_ttl(2, 0, 0)?;
                fields.record(2, b"\0", after_kind, after_class, after)?;
                fields.set_ttl(2, 1, 0)?;
                assert_eq!(
                    sender_fault(&fields, RESPONSE)?,
                    Some(SenderFault::NotLast),
                    "{kind} then {after_kind}"
                );
                assert!(events(&as_message(&fields)?).is_ok());
                // The other order is allowed, but for two meta records.
                let mut fields = Fields::new();
                fields.question(b"\x01x\0", 1, 1);
                fields.record(2, b"\0", after_kind, after_class, after)?;
                fields.set_ttl(2, 0, 0)?;
                fields.record(2, b"\0", kind, class, data)?;
                fields.set_ttl(2, 1, 0)?;
                let fault = if after_kind == 250 {
                    Some(SenderFault::NotLast)
                } else {
                    None
                };
                assert_eq!(sender_fault(&fields, RESPONSE)?, fault);
            }
        }
        Ok(())
    }

    #[test]
    fn opt_flags_option_codes_and_rcodes_bind_the_writer() -> Result<(), Error> {
        // RFC 6891 6.1.4: Z is zero; DO may be set. Section 9: option
        // code 65535 is reserved.
        for (ttl, data, fault) in [
            (0x0000_8000u32, &[][..], None),
            (0x0000_0001, &[][..], Some(SenderFault::OptFlags)),
            (0x0000_4000, &[][..], Some(SenderFault::OptFlags)),
            (0, &[0xff, 0xfe, 0, 1, 7][..], None),
            (
                0,
                &[0, 3, 0, 0, 0xff, 0xff, 0, 0][..],
                Some(SenderFault::OptionCode),
            ),
            (0, &[0xff, 0xff, 0, 0][..], Some(SenderFault::OptionCode)),
        ] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", 1, 1);
            fields.record(2, b"\0", 41, 1232, data)?;
            fields.set_ttl(2, 0, ttl)?;
            assert_eq!(sender_fault(&fields, RESPONSE)?, fault, "{ttl:x} {data:?}");
            assert!(events(&as_message(&fields)?).is_ok());
        }
        // RCODE: 0 in a query; 0 to 6, 9, and 16 with OPT in a response
        // (RFC 1035 4.1.1, RFC 6672 3.2, RFC 8945 5.2, RFC 6891 6.1.3).
        for (flags, extended, fault) in [
            (QUERY, None, None),
            (QUERY | 0x1, None, Some(SenderFault::Rcode)),
            (QUERY, Some(1u8), Some(SenderFault::Rcode)),
            (QUERY, Some(0), None),
            (RESPONSE | 0x6, None, None),
            (RESPONSE | 0x7, None, Some(SenderFault::Rcode)),
            (RESPONSE | 0x9, None, None),
            (RESPONSE | 0x9, Some(0), None),
            (RESPONSE | 0xa, None, Some(SenderFault::Rcode)),
            (RESPONSE | 0xf, None, Some(SenderFault::Rcode)),
            (RESPONSE, Some(1), None),
            (RESPONSE | 0x1, Some(1), Some(SenderFault::Rcode)),
            (RESPONSE | 0x3, Some(0), None),
        ] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", 1, 1);
            if let Some(extended) = extended {
                fields.record(2, b"\0", 41, 1232, &[])?;
                fields.set_ttl(2, 0, u32::from(extended) << 24)?;
            }
            assert_eq!(
                sender_fault(&fields, flags)?,
                fault,
                "{flags:x} {extended:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn opcode_zero_carries_one_question_at_most() -> Result<(), Error> {
        // RFC 9619 section 4, for queries and responses alike.
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        fields.question(b"\xc0\x0c", 28, 1);
        for (flags, fault) in [
            (QUERY, Some(SenderFault::Questions)),
            (RESPONSE, Some(SenderFault::Questions)),
            (QUERY | 0x1000, None),
            (RESPONSE | 0x2000, None),
        ] {
            assert_eq!(sender_fault(&fields, flags)?, fault, "{flags:x}");
        }
        assert!(events(&as_message(&fields)?).is_ok());
        let mut fields = Fields::new();
        fields.question(b"\x01x\0", 1, 1);
        assert_eq!(sender_fault(&fields, QUERY)?, None);
        Ok(())
    }

    #[test]
    fn output_backpressure_and_reset_preserve_following_messages() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(b"\0", 1, 1);
        let wire = roundtrip(&fields)?;
        let mut bytes = wire.clone();
        bytes.extend(&wire);
        let mut input = Input::new(bytes.as_slice());
        let mut parser = Message::parser();
        for _ in 0..2 {
            parser.step(Time(0), &mut input);
            let left = input.len();
            assert!(parser.step(Time(0), &mut input).is_none());
            assert_eq!(input.len(), left);
            assert!(!parser.next().ok_or(Flaw::Cut)??.is_last());
            parser.step(Time(0), &mut input);
            assert!(parser.next().ok_or(Flaw::Cut)??.is_last());
            let left = input.len();
            assert!(parser.step(Time(0), &mut input).is_none());
            assert_eq!(input.len(), left);
            parser.reset();
        }
        assert!(input.is_empty());
        Ok(())
    }

    #[test]
    fn compression_can_point_to_a_name_that_crosses_the_address_boundary() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.record(0, b"\0", 65000, 1, &vec![0xff; 16358])?;
        let at = fields.bytes.len();
        assert!(at < 16384);
        let mut long_name = Vec::new();
        for length in [63u8, 63, 63, 61] {
            long_name.push(length);
            long_name.extend(core::iter::repeat_n(b'x', usize::from(length)));
        }
        long_name.extend([0xc0, 12]);
        fields.record(0, &long_name, 65000, 1, &[])?;
        let pointer = (u16::try_from(at).map_err(|_| Error::Length)? | 0xc000).to_be_bytes();
        fields.record(0, &pointer, 65000, 1, &vec![0xff; 40000])?;
        let wire = roundtrip(&fields)?;
        let chunks: Vec<_> = wire.chunks(1).collect();
        assert_eq!(
            run(Message::parser(), &chunks)?,
            run(Message::parser(), &[&wire])?
        );
        Ok(())
    }

    /// The review's case: two owners of equal length, then a third owner
    /// pointing to the first. Supplying the first two in swapped order must
    /// not move the third record to the other owner, and a CNAME's embedded
    /// name pointing to the second must keep naming it.
    #[test]
    fn records_keep_their_names_when_emitted_in_a_new_order() -> Result<(), Error> {
        let mut fields = Fields::new();
        let first = fields.bytes.len();
        fields.record(0, b"\x03one\x04test\0", 1, 1, &[192, 0, 2, 1])?;
        let second = fields.bytes.len();
        fields.record(0, b"\x03two\x04test\0", 1, 1, &[192, 0, 2, 2])?;
        fields.record(0, &wire_pointer(first)?, 1, 1, &[192, 0, 2, 3])?;
        fields.record(0, b"\0", 5, 1, &wire_pointer(second)?)?;
        let wanted: Vec<_> = [&b"one"[..], b"two", b"one"]
            .iter()
            .map(|owner| vec![owner.to_vec(), b"test".to_vec()])
            .collect();
        let records = fields.records[0].clone();
        for order in [[0, 1, 2, 3], [1, 0, 2, 3], [3, 2, 1, 0], [2, 3, 0, 1]] {
            fields.records[0] = order.iter().map(|&i| records[i]).collect();
            let wire = roundtrip(&fields)?;
            no_pointers(&wire)?;
            let mut found = Vec::new();
            for event in events(&wire)? {
                if let Event::Record(_, record) = event {
                    found.push((meaning_of_name(&wire, record.name)?, record));
                }
            }
            for (&i, (owner, record)) in order.iter().zip(&found) {
                if i < 3 {
                    assert_eq!(owner, &wanted[i]);
                    assert_eq!(record.data.of(&wire), records[i].data.of(&fields.bytes));
                } else {
                    let target = meaning_of_rdata(&wire, record)?;
                    assert_eq!(target[1], wanted[1]);
                }
            }
        }
        Ok(())
    }

    /// A name that is only a pointer may itself be a pointer target. Long
    /// runs of such names, written in reverse, each come out as the
    /// original literal, and the run is crossed once, not once per name.
    #[test]
    fn runs_of_pointers_expand_in_any_order() -> Result<(), Error> {
        let mut fields = Fields::new();
        // RFC 9619 section 4 limits OPCODE 0 to one question, not the others.
        fields.flags = STATUS;
        fields.question(b"\x01a\x01b\0", 1, 1);
        let mut previous = 12;
        for _ in 0..2700 {
            let pointer = wire_pointer(previous)?;
            previous = fields.bytes.len();
            fields.question(&pointer, 1, 1);
        }
        fields.questions.reverse();
        let wire = roundtrip(&fields)?;
        no_pointers(&wire)?;
        assert_eq!(wire.len(), 12 + 2701 * (5 + 4));
        Ok(())
    }

    /// SRV (RFC 2782): priority, weight and port, then the target. The
    /// receiver accepts a compressed target (RFC 3597 section 4), records the
    /// target's literal labels as prior occurrences, and refuses RDATA too
    /// short for the fixed fields or with octets after the target.
    #[test]
    fn srv_records_are_read_by_their_layout() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(b"\x04_sip\x04test\0", 33, 1);
        let target = fields.bytes.len() + 2 + 2 + 2 + 4 + 2 + 6;
        fields.record(
            0,
            b"\xc0\x0c",
            33,
            1,
            b"\0\x01\0\x02\x13\xc4\x03srv\xc0\x11",
        )?;
        fields.record(0, &wire_pointer(target)?, 1, 1, &[192, 0, 2, 9])?;
        let mut source = fields.bytes.clone();
        source[5] = 1;
        source[7] = 2;
        let found = events(&source)?;
        let Some(Event::Record(_, srv)) = found.get(2) else {
            return Err(Error::Rdata);
        };
        let target_meaning = meaning_of_rdata(&source, srv)?;
        assert_eq!(target_meaning[1], vec![b"srv".to_vec(), b"test".to_vec()]);
        let Some(Event::Record(_, address)) = found.get(3) else {
            return Err(Error::Rdata);
        };
        assert_eq!(
            meaning_of_name(&source, address.name)?,
            vec![b"srv".to_vec(), b"test".to_vec()]
        );
        // Re-emitted, the target is written in line (RFC 3597 section 4).
        let wire = roundtrip(&fields)?;
        no_pointers(&wire)?;
        // Every SRV RDATA shorter than its fixed fields and a root target,
        // or longer than the target, is refused, by the parser and the
        // emitter alike.
        for data in [
            &b""[..],
            &b"\0\x01\0\x02\x13"[..],
            &b"\0\x01\0\x02\x13\xc4"[..],
            &b"\0\x01\0\x02\x13\xc4\0\0"[..],
            &b"\0\x01\0\x02\x13\xc4\x01"[..],
        ] {
            let mut fields = Fields::new();
            fields.record(0, b"\0", 33, 1, data)?;
            assert!(
                fields
                    .message()
                    .emitter(&fields.bytes, &mut Scratch::new())
                    .is_err()
            );
            let mut wire = fields.bytes;
            wire[7] = 1;
            assert!(events(&wire).is_err());
        }
        let mut fields = Fields::new();
        fields.record(0, b"\0", 33, 1, b"\0\x01\0\x02\x13\xc4\0")?;
        roundtrip(&fields)?;
        Ok(())
    }

    /// The events a reader gives for one message, after its reset.
    fn read_with(reader: &mut ReadMessage, wire: &[u8]) -> Result<Vec<Event>, Error> {
        reader.reset();
        let mut input = Input::new(wire);
        let mut found = Vec::new();
        loop {
            reader.step(Time(0), &mut input);
            let Some(out) = reader.next() else {
                reader.end()?;
                return Ok(found);
            };
            let out = out?;
            let last = out.is_last();
            found.push(out.found());
            if last {
                return Ok(found);
            }
        }
    }

    /// A scratch and a reader kept across messages answer as new ones do. A
    /// long message with a run of pointers comes first, so the tables hold
    /// entries past the short messages' ends and at their positions. In the
    /// refused message the second question points at offset 14, inside the
    /// first name's label: the long message had a label there.
    #[test]
    fn a_kept_scratch_and_reader_answer_as_new_ones() -> Result<(), Error> {
        let mut long = Fields::new();
        long.question(b"\x01a\x01b\0", 1, 1);
        let mut previous = 12;
        for _ in 0..300 {
            let pointer = wire_pointer(previous)?;
            previous = long.bytes.len();
            long.question(&pointer, 1, 1);
        }
        let mut short = Fields::new();
        short.question(b"\x03abc\0", 1, 1);
        short.question(b"\xc0\x0c", 28, 1);
        let mut refused = Fields::new();
        refused.question(b"\x03abc\0", 1, 1);
        refused.question(b"\xc0\x0e", 28, 1);
        let mut scratch = Scratch::new();
        let mut reader = Message::parser();
        for fields in [&long, &short, &refused, &short, &long] {
            let message = fields.message();
            let mut new = Scratch::new();
            let fresh = message.emitter(&fields.bytes, &mut new);
            let kept = message.emitter(&fields.bytes, &mut scratch);
            match (fresh, kept) {
                (Ok(fresh), Ok(kept)) => assert_eq!(emit_in(kept, 4096), emit_in(fresh, 4096)),
                (Err(fresh), Err(kept)) => assert_eq!(kept, fresh),
                _ => panic!("a kept scratch and a new one disagree"),
            }
            let mut source = fields.bytes.clone();
            let count = u16::try_from(fields.questions.len()).map_err(|_| Error::Length)?;
            source[4..6].copy_from_slice(&count.to_be_bytes());
            let fresh = read_with(&mut Message::parser(), &source);
            assert_eq!(read_with(&mut reader, &source), fresh);
        }
        let mut source = refused.bytes.clone();
        source[5] = 2;
        assert_eq!(read_with(&mut reader, &source), Err(Error::Pointer));
        Ok(())
    }
}

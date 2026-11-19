//! DNS message headers, questions, records, and compression.
//!
//! Names and record data remain spans in bytes held by the caller
//! (RFC 1035 and RFC 3596).
//! Compression history contains suffix lengths at label positions, never
//! wire bytes. Only the fourteen bit pointer address space needs retained history.

use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name as ViewName, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Layout, Parse, layout};
use fictionet_core::{SM, Source, Time};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// DNS wire parsing or emission error.
pub enum Error {
    /// The reserved flag bit was set.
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
}

impl From<Flaw> for Error {
    fn from(value: Flaw) -> Self {
        Self::Shape(value)
    }
}

layout! {
    /// The reserved Z flag is zero; AD and CD remain valid flags.
    pub struct Header else Error {
        /// Transaction identifier.
        id: u16 be,
        /// Message flags and response status.
        flags: u16 be where { flags & 0x0040 == 0, else Error::Flags },
        /// Number of entries in the question section.
        questions: u16 be,
        /// Number of records in the answer section.
        answers: u16 be,
        /// Number of records in the authority section.
        authorities: u16 be,
        /// Number of records in the additional section.
        additionals: u16 be,
    }
}

layout! {
    /// Internet A RDATA, in network order.
    pub struct A {
        /// IPv4 address octets.
        address: [u8; 4],
    }
}

layout! {
    /// Internet AAAA RDATA, in network order.
    pub struct Aaaa {
        /// IPv6 address octets.
        address: [u8; 16],
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Encoded domain name in the caller's message, which can contain pointers.
pub struct Name {
    /// Span of the encoded name, including its root label or final pointer.
    pub wire: Span,
}

impl Name {
    /// Reads after a borrowed prefix. The prefix is inspected here, then
    /// discarded; the machine retains only expanded suffix lengths.
    #[must_use]
    pub fn parser(prefix: &[u8]) -> ReadName {
        let mut lengths = [0; 16384];
        // Short prefixes need no scratch entries beyond their last byte.
        if prefix.len() <= 256 {
            NameHistory::<256>::read(prefix, &mut lengths);
        } else {
            NameHistory::<PREFIX_SUFFIXES>::read(prefix, &mut lengths);
        }
        ReadName {
            lengths,
            scan: NameScan::new(prefix.len()),
            labels: [(0, 0); 128],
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
        check_name_span(*self, bytes)?;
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

// A suffix starting in the pointer window can end outside it. The maximum
// expanded name length bounds that literal tail, regardless of pointer depth.
const PREFIX_SUFFIXES: usize = 16384 + 255;

struct NameHistory<const N: usize> {
    ends: [u16; N],
    sizes: [u8; N],
    waiting: [u16; N],
    links: [u16; N],
}

impl<const N: usize> NameHistory<N> {
    fn read(prefix: &[u8], lengths: &mut [u8; 16384]) {
        if prefix.len() <= 12 {
            return;
        }
        let mut history = Self {
            ends: [0; N],
            sizes: [0; N],
            waiting: [0; N],
            links: [0; N],
        };
        let mut at = 12;
        while at < prefix.len().min(N) {
            history.byte(prefix, at, lengths);
            at += 1;
        }
    }

    fn byte(&mut self, prefix: &[u8], at: usize, lengths: &mut [u8; 16384]) {
        let Some(&tag) = prefix.get(at) else {
            return;
        };
        if tag == 0 {
            self.complete(at, 1, at + 1, 0, lengths);
            return;
        }
        match tag & 0xc0 {
            0 => {
                let after = at + usize::from(tag) + 1;
                if after < N {
                    self.sizes[at] = tag + 1;
                    self.links[at] = self.waiting[after];
                    self.waiting[after] = at as u16;
                }
            }
            0xc0 => {
                let Some(&low) = prefix.get(at + 1) else {
                    return;
                };
                let target = usize::from(u16::from(tag & 0x3f) << 8 | u16::from(low));
                if target < 12 {
                    return;
                }
                if target >= at {
                    return;
                }
                let size = lengths[target];
                if size == 0 {
                    return;
                }
                let before = usize::from(self.ends[target]);
                if before > at {
                    return;
                }
                self.complete(at, size, at + 2, before, lengths);
            }
            _ => {}
        }
    }

    // Each literal adds one forward edge. Completing a suffix drains its
    // waiting edges once; pointers consult completed results without walking.
    fn complete(
        &mut self,
        at: usize,
        size: u8,
        end: usize,
        before: usize,
        lengths: &mut [u8; 16384],
    ) {
        self.sizes[at] = size;
        let mut pending = at;
        while pending != 0 {
            let suffix = pending;
            pending = usize::from(self.links[suffix]);
            self.publish(suffix, end, lengths);
            let mut parent = usize::from(self.waiting[suffix]);
            while parent != 0 {
                let label = parent;
                parent = usize::from(self.links[label]);
                pending = self.ready(label, self.sizes[suffix], before, pending);
            }
        }
    }

    const fn publish(&mut self, suffix: usize, end: usize, lengths: &mut [u8; 16384]) {
        if suffix >= lengths.len() {
            return;
        }
        lengths[suffix] = self.sizes[suffix];
        self.ends[suffix] = end as u16;
    }

    fn ready(&mut self, label: usize, suffix: u8, before: usize, pending: usize) -> usize {
        // A waiting label holds its literal width. A ready label holds the
        // expanded suffix length, so each wire tag is inspected only once.
        let expanded = u16::from(suffix) + u16::from(self.sizes[label]);
        if expanded > 255 {
            return pending;
        }
        // A compressed target must finish before the whole literal prefix
        // that references it, including each earlier label.
        if before > label {
            return pending;
        }
        self.sizes[label] = expanded as u8;
        self.links[label] = pending as u16;
        label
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
                    encoded_end = next.checked_add(1).ok_or(Error::Length)?;
                }
                limit = start;
                start = target;
                at = target;
            }
            _ => return Err(Error::Name),
        }
    }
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
        let mut stop = bytes.len();
        if end < stop {
            stop = end;
        }
        if 16384 < stop {
            stop = 16384;
        }
        let mut at = 12;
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
    fn next(&mut self, bytes: &[u8], chains: &Chains) -> Result<Option<Span>, Error> {
        if self.done {
            return Ok(None);
        }
        self.jump(bytes, chains)?;
        self.literal(bytes)
    }

    // Moves past a pointer at `at` to the labels it stands for.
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

struct NameScan {
    result: Result<bool, Error>,
    start: usize,
    literal: u8,
    left: u8,
    pointer: Option<u8>,
    have: usize,
}

impl NameScan {
    const fn new(start: usize) -> Self {
        Self {
            result: Ok(false),
            start,
            literal: 0,
            left: 0,
            pointer: None,
            have: 0,
        }
    }
}

/// Incremental reader for a name following the supplied message prefix.
pub struct ReadName {
    lengths: [u8; 16384],
    scan: NameScan,
    labels: LabelPositions,
    offset: usize,
    done: bool,
    out: Option<Result<Fed<Name>, Error>>,
}

impl Bytewise for ReadName {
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

        let offset = self.offset;
        let result = match self.offset.checked_add(1) {
            Some(end) => {
                self.offset = end;
                self.scan
                    .byte(byte, offset, &mut self.lengths, &mut self.labels);
                self.scan.result
            }
            None => Err(Error::Length),
        };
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
impl SM<u8> for ReadName {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Name>, Error>> for ReadName {
    fn next(&mut self) -> Option<Result<Fed<Name>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadName {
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
        if let Some(lengths) = self.lengths.get_mut(start..) {
            lengths.fill(0);
        }
        self.scan = NameScan::new(start);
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
    pub fn parser() -> ReadMessage {
        ReadMessage {
            header: Header::parser(),
            lengths: [0; 16384],
            offset: 0,
            stage: Stage::Header,
            counts: [0; 4],
            section: 0,
            name: Name { wire: Span::EMPTY },
            scan: NameScan::new(12),
            labels: [(0, 0); 128],
            fixed: [0; 5],
            have: 0,
            record: Record {
                name: Name { wire: Span::EMPTY },
                kind: 0,
                class: 0,
                ttl: 0,
                data: Span::EMPTY,
            },
            data: DataRule::Opaque,
            out: None,
        }
    }

    /// Validates the borrowed fields and prepares the uncompressed message for emission.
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
        let header = Header {
            id: self.id,
            flags: self.flags,
            questions: u16::try_from(self.questions.len()).map_err(|_| Error::Length)?,
            answers: u16::try_from(self.answers.len()).map_err(|_| Error::Length)?,
            authorities: u16::try_from(self.authorities.len()).map_err(|_| Error::Length)?,
            additionals: u16::try_from(self.additionals.len()).map_err(|_| Error::Length)?,
        };
        check_questions(self.questions, bytes)?;
        check_records(self.answers, bytes)?;
        check_records(self.authorities, bytes)?;
        check_records(self.additionals, bytes)?;
        scratch.chains.build(bytes, bytes.len());
        Pieces::new(header).check(
            self.questions,
            self.answers,
            self.authorities,
            self.additionals,
            bytes,
            scratch,
        )?;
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

fn check_part(parser: &mut ReadMessage, last: &mut bool, bytes: &[u8]) -> Result<(), Error> {
    let mut valid = Ok(());
    let mut input = fictionet_core::Piece::new(bytes);
    while !input.is_empty() && valid.is_ok() {
        if *last {
            valid = Err(Error::Length);
        } else {
            parser.step(Time(0), &mut input);
            if let Some(out) = parser.next() {
                match out {
                    Ok(value) => *last = value.is_last(),
                    Err(error) => valid = Err(error),
                }
            }
        }
    }
    valid
}

fn check_questions(questions: &[Question], bytes: &[u8]) -> Result<(), Error> {
    let mut valid = Ok(());
    for &question in questions {
        if valid.is_ok() {
            valid = check_name_span(question.name, bytes);
        }
    }
    valid
}

fn check_records(records: &[Record], bytes: &[u8]) -> Result<(), Error> {
    let mut valid = Ok(());
    for &record in records {
        if valid.is_ok() {
            valid = check_name_span(record.name, bytes).and_then(|()| {
                record.data.of(bytes).ok_or(Flaw::Span)?;
                u16::try_from(record.data.len()).map_err(|_| Error::Length)?;
                Ok(())
            });
        }
    }
    valid
}

// Check each field boundary in its own span. Pieces::check validates the
// assembled message once, using the parser's cached suffix lengths. Walking
// each borrowed field's pointer chain here would repeat earlier work for
// every question or record in a chain of compressed names.
fn check_name_span(name: Name, bytes: &[u8]) -> Result<(), Error> {
    let field = name.wire.of(bytes).ok_or(Flaw::Span)?;
    let mut at = 0;
    let mut running = true;
    let mut valid = Ok(());
    while running {
        match name_span_step(field, at) {
            Ok(Some(next)) => at = next,
            Ok(None) => running = false,
            Err(error) => {
                valid = Err(error);
                running = false;
            }
        }
    }
    valid
}

fn name_span_step(field: &[u8], at: usize) -> Result<Option<usize>, Error> {
    let Some(&tag) = field.get(at) else {
        return Err(Flaw::Cut.into());
    };
    let next = at.checked_add(1).ok_or(Error::Length)?;
    if tag == 0 {
        return if next == field.len() {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        };
    }
    if tag & 0xc0 == 0xc0 {
        let end = next.checked_add(1).ok_or(Error::Length)?;
        return if end == field.len() {
            Ok(None)
        } else {
            Err(Error::Pointer)
        };
    }
    if tag & 0xc0 != 0 {
        return Err(Error::Name);
    }
    Ok(Some(
        next.checked_add(usize::from(tag)).ok_or(Error::Length)?,
    ))
}

enum Stage {
    Header,
    Name,
    Question,
    Record,
    Data,
    Done,
}

/// RDATA that holds domain names: the fixed octets before them, how many
/// adjacent name fields, and the fixed octets after them. RFC 1035 3.3 for
/// the standard types; RFC 1183 (RP 17: two names; AFSDB 18 and RT 21: a
/// 16-bit preference, then a name), RFC 2163 (PX 26: a preference, then two
/// names) and RFC 2782 (SRV 33: priority, weight and port, then the target).
/// These are the class-independent layouts of the spec's `extensionLayout`
/// with only fixed octets around their names. Their names are prior
/// occurrences for later pointers, and a receiver decompresses them (RFC 3597
/// section 4 recommends it for RP, AFSDB, RT, PX and SRV). Any other type is
/// opaque.
const fn rdata_layout(kind: u16) -> Option<(u8, u8, u8)> {
    match kind {
        2 | 3 | 4 | 5 | 7 | 8 | 9 | 12 => Some((0, 1, 0)),
        6 => Some((0, 2, 20)),
        14 | 17 => Some((0, 2, 0)),
        15 | 18 | 21 => Some((2, 1, 0)),
        26 => Some((2, 2, 0)),
        33 => Some((6, 1, 0)),
        _ => None,
    }
}

enum DataRule {
    Failed(Error),
    Opaque,
    Names {
        skip: u8,
        left: u8,
        tail: u8,
        scan: NameScan,
    },
    Characters {
        left: u8,
        count: usize,
        pair: bool,
    },
}

impl DataRule {
    fn new(kind: u16, class: u16, length: usize, start: usize) -> Result<Self, Error> {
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
        }
        let Some((skip, left, tail)) = rdata_layout(kind) else {
            return Ok(Self::Opaque);
        };
        Ok(Self::Names {
            skip,
            left,
            tail,
            scan: NameScan::new(start.checked_add(usize::from(skip)).ok_or(Error::Length)?),
        })
    }

    const fn finish(&self) -> Result<(), Error> {
        match self {
            Self::Failed(error) => Err(*error),
            Self::Opaque => Ok(()),
            Self::Names {
                skip, left, tail, ..
            } => {
                if *skip != 0 {
                    return Err(Error::Rdata);
                }
                if *left != 0 {
                    return Err(Error::Rdata);
                }
                if *tail != 0 {
                    return Err(Error::Rdata);
                }
                Ok(())
            }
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
        }
    }
}

/// What writing needs besides the message.
///
/// It holds the pointer-chain table over the borrowed bytes and the parser
/// that checks each assembled message. Make one and keep it: each message
/// rebuilds and clears only the positions it uses, so writing a short
/// message costs its length, not the tables' size.
pub struct Scratch {
    chains: Chains,
    parser: ReadMessage,
}

impl Scratch {
    /// Empty tables, ready for a first message.
    #[must_use]
    pub fn new() -> Self {
        Self {
            chains: Chains::empty(),
            parser: Message::parser(),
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
    header: <Header as Layout<'static>>::Parser,
    lengths: [u8; 16384],
    offset: usize,
    stage: Stage,
    counts: [u16; 4],
    section: usize,
    name: Name,
    scan: NameScan,
    // Owner names and names in record data use this scratch in sequence.
    labels: LabelPositions,
    fixed: [u16; 5],
    have: usize,
    record: Record,
    data: DataRule,
    out: Option<Result<Fed<Event>, Error>>,
}

impl ReadMessage {
    fn advance(&mut self) {
        while self.counts.get(self.section).copied() == Some(0) {
            self.section = self.section.saturating_add(1);
        }
        self.stage = if self.section >= 4 {
            Stage::Done
        } else {
            Stage::Name
        };
        self.scan = NameScan::new(self.offset);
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

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let offset = self.offset;
        self.offset = self.offset.checked_add(1).ok_or(Error::Length)?;
        match self.stage {
            Stage::Header => {
                self.header.byte(byte);
                if let Some(out) = self.header.next() {
                    let header = out?.found();
                    self.counts = [
                        header.questions,
                        header.answers,
                        header.authorities,
                        header.additionals,
                    ];
                    self.advance();
                    self.out = Some(Ok(if matches!(self.stage, Stage::Done) {
                        Fed::Last(Event::Header(header))
                    } else {
                        Fed::More(Event::Header(header))
                    }));
                }
            }
            Stage::Name => {
                self.scan
                    .byte(byte, offset, &mut self.lengths, &mut self.labels);
                if self.scan.result? {
                    self.name = Name {
                        wire: Span {
                            start: self.scan.start,
                            end: self.offset,
                        },
                    };
                    self.fixed.fill(0);
                    self.have = 0;
                    self.stage = if self.section == 0 {
                        Stage::Question
                    } else {
                        Stage::Record
                    };
                }
            }
            Stage::Question | Stage::Record => self.fixed_byte(byte)?,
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
    fn fixed_byte(&mut self, byte: u8) -> Result<(), Error> {
        let Some(word) = self.fixed.get_mut(self.have / 2) else {
            return Err(Error::Length);
        };
        *word = *word << 8 | u16::from(byte);
        self.have = self.have.checked_add(1).ok_or(Error::Length)?;
        let [kind, class, high, low, length] = self.fixed;
        if matches!(self.stage, Stage::Question) && self.have == 4 {
            self.complete(Event::Question(Question {
                name: self.name,
                kind,
                class,
            }))?;
        } else if self.have == 10 {
            self.record = Record {
                name: self.name,
                kind,
                class,
                ttl: u32::from(high) << 16 | u32::from(low),
                data: Span {
                    start: self.offset,
                    end: self
                        .offset
                        .checked_add(usize::from(length))
                        .ok_or(Error::Length)?,
                },
            };
            self.data = DataRule::new(kind, class, usize::from(length), self.offset)?;
            self.stage = Stage::Data;
            if length == 0 {
                self.record_done()?;
            }
        }
        Ok(())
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

        if let Err(error) = self.advance_byte(byte) {
            self.stage = Stage::Done;
            self.out = Some(Err(error));
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        if matches!(self.stage, Stage::Name) {
            let count = bytes
                .len()
                .min(usize::from(self.scan.left))
                .min(usize::MAX.saturating_sub(self.offset));
            self.offset = self.offset.saturating_add(count);
            self.scan.left = self.scan.left.saturating_sub(count as u8);
            return count;
        }
        if !matches!(self.stage, Stage::Data) {
            return 0;
        }
        let available = match &self.data {
            DataRule::Failed(_) => 0,
            DataRule::Opaque => bytes.len(),
            DataRule::Names { skip, .. } if *skip != 0 => usize::from(*skip),
            DataRule::Names { left, scan, .. } if *left != 0 => usize::from(scan.left),
            DataRule::Names { tail, .. } => usize::from(*tail),
            DataRule::Characters { left, .. } => usize::from(*left),
        };
        let count = bytes
            .len()
            .min(available)
            .min(self.record.data.end.saturating_sub(self.offset));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.offset = self.offset.saturating_add(skipped);
        match &mut self.data {
            DataRule::Failed(_) => return 0,
            DataRule::Opaque => {}
            DataRule::Names { skip, .. } if *skip != 0 => {
                *skip = skip.saturating_sub(skipped as u8);
            }
            DataRule::Names { left, scan, .. } if *left != 0 => {
                scan.left = scan.left.saturating_sub(skipped as u8);
            }
            DataRule::Names { tail, .. } => *tail = tail.saturating_sub(skipped as u8),
            DataRule::Characters { left, .. } => *left = left.saturating_sub(skipped as u8),
        }
        self.byte(*last);
        count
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
        self.header = Header::parser();
        self.offset = 0;
        self.stage = Stage::Header;
        self.counts = [0; 4];
        self.section = 0;
        self.name = Name { wire: Span::EMPTY };
        self.scan = NameScan::new(12);
        self.labels = [(0, 0); 128];
        self.fixed = [0; 5];
        self.have = 0;
        self.record = Record {
            name: Name { wire: Span::EMPTY },
            kind: 0,
            class: 0,
            ttl: 0,
            data: Span::EMPTY,
        };
        self.data = DataRule::Opaque;
        self.out = None;
    }
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        let (name, kind, class) = match found {
            Event::Header(header) => {
                Header::show(
                    header,
                    ViewName::Is("header"),
                    place.at.start,
                    place.input,
                    view,
                );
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
    Header([u8; 12]),
    Question([u8; 4]),
    Record([u8; 10]),
    Bytes(Span),
}

impl Piece {
    fn check(&self, parser: &mut ReadMessage, last: &mut bool, bytes: &[u8]) -> Result<(), Error> {
        match *self {
            Self::Header(part) => check_part(parser, last, &part),
            Self::Question(part) => check_part(parser, last, &part),
            Self::Record(part) => check_part(parser, last, &part),
            Self::Bytes(span) => check_part(parser, last, span.of(bytes).ok_or(Flaw::Span)?),
        }
    }

    fn copy(
        &self,
        bytes: &[u8],
        at: usize,
        out: &mut [u8],
        written: usize,
    ) -> Option<(usize, bool)> {
        match *self {
            Self::Header(part) => Some(copy_part(&part, at, out, written)),
            Self::Question(part) => Some(copy_part(&part, at, out, written)),
            Self::Record(part) => Some(copy_part(&part, at, out, written)),
            Self::Bytes(span) => Some(copy_part(span.of(bytes)?, at, out, written)),
        }
    }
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
// meaning in any order and any place. RDATA of other types is copied as it
// is (RFC 3597 section 3), and RDLENGTH counts the octets written.
struct Pieces {
    header: Option<Header>,
    section: usize,
    index: usize,
    part: Part,
    cursor: Cursor,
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
            names: 0,
        }
    }

    fn check(
        mut self,
        questions: &[Question],
        answers: &[Record],
        authorities: &[Record],
        additionals: &[Record],
        bytes: &[u8],
        scratch: &mut Scratch,
    ) -> Result<(), Error> {
        let mut valid = Ok(());
        scratch.parser.reset();
        let mut last = false;
        let mut running = true;
        while running {
            match self.next(
                questions,
                answers,
                authorities,
                additionals,
                bytes,
                &scratch.chains,
            ) {
                Ok(Some(piece)) => {
                    valid = piece.check(&mut scratch.parser, &mut last, bytes);
                    running = valid.is_ok();
                }
                Ok(None) => running = false,
                Err(error) => {
                    valid = Err(error);
                    running = false;
                }
            }
        }
        valid?;
        scratch.parser.end()?;
        if !last {
            return Err(Flaw::Cut.into());
        }
        Ok(())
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
            let [id_hi, id_lo] = header.id.to_be_bytes();
            let [flags_hi, flags_lo] = header.flags.to_be_bytes();
            let [questions_hi, questions_lo] = header.questions.to_be_bytes();
            let [answers_hi, answers_lo] = header.answers.to_be_bytes();
            let [authorities_hi, authorities_lo] = header.authorities.to_be_bytes();
            let [additionals_hi, additionals_lo] = header.additionals.to_be_bytes();
            return Ok(Some(Piece::Header([
                id_hi,
                id_lo,
                flags_hi,
                flags_lo,
                questions_hi,
                questions_lo,
                answers_hi,
                answers_lo,
                authorities_hi,
                authorities_lo,
                additionals_hi,
                additionals_lo,
            ])));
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
        records.get(self.index).copied()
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
        let Some(record) = self.entry(questions, answers, authorities, additionals) else {
            self.section += 1;
            self.index = 0;
            self.part = Part::Start;
            return Ok(None);
        };
        match self.part {
            Part::Start => {
                self.cursor = Cursor::new(record.name.wire.start, record.name.wire.end);
                self.part = Part::Owner;
                Ok(None)
            }
            Part::Owner => self.name(bytes, chains, Part::Fixed),
            Part::Fixed => self.fixed_piece(record, bytes, chains),
            Part::Prefix => {
                let Some((skip, count, _)) = rdata_layout(record.kind) else {
                    self.finished();
                    return Ok(Some(Piece::Bytes(record.data)));
                };
                let names = rdata_names(record.data, usize::from(skip))?;
                self.cursor = Cursor::new(names, record.data.end);
                self.names = count;
                self.part = Part::Names;
                Ok(Some(Piece::Bytes(Span {
                    start: record.data.start,
                    end: names,
                })))
            }
            Part::Names => {
                let piece = self.name(bytes, chains, Part::Names)?;
                if piece.is_none() {
                    self.names = self.names.saturating_sub(1);
                    if self.names == 0 {
                        self.part = Part::Tail;
                    } else {
                        self.cursor = Cursor::new(self.cursor.end, record.data.end);
                    }
                }
                Ok(piece)
            }
            Part::Tail => {
                self.finished();
                Ok(Some(Piece::Bytes(Span {
                    start: self.cursor.end,
                    end: record.data.end,
                })))
            }
        }
    }

    // The fixed fields of a question or resource record.
    fn fixed_piece(
        &mut self,
        record: Record,
        bytes: &[u8],
        chains: &Chains,
    ) -> Result<Option<Piece>, Error> {
        let [kind_hi, kind_lo] = record.kind.to_be_bytes();
        let [class_hi, class_lo] = record.class.to_be_bytes();
        if self.section == 0 {
            self.finished();
            return Ok(Some(Piece::Question([
                kind_hi, kind_lo, class_hi, class_lo,
            ])));
        }
        let length = rdata_size(record, bytes, chains)?;
        if length > usize::from(u16::MAX) {
            return Err(Error::Length);
        }
        self.part = Part::Prefix;
        let [ttl_0, ttl_1, ttl_2, ttl_3] = record.ttl.to_be_bytes();
        let [length_hi, length_lo] = (length as u16).to_be_bytes();
        Ok(Some(Piece::Record([
            kind_hi, kind_lo, class_hi, class_lo, ttl_0, ttl_1, ttl_2, ttl_3, length_hi, length_lo,
        ])))
    }

    // The next label of the name under the cursor, or a move to `then`.
    fn name(&mut self, bytes: &[u8], chains: &Chains, then: Part) -> Result<Option<Piece>, Error> {
        let Some(span) = self.cursor.next(bytes, chains)? else {
            self.part = then;
            return Ok(None);
        };
        Ok(Some(Piece::Bytes(span)))
    }
}

// Where the name fields of RDATA at `data` start, after `skip` fixed octets.
fn rdata_names(data: Span, skip: usize) -> Result<usize, Error> {
    if data.end < data.start {
        return Err(Flaw::Span.into());
    }
    if data.end - data.start < skip {
        return Err(Error::Rdata);
    }
    Ok(data.start + skip)
}

/// The RDLENGTH of a record as written: its fixed octets and each embedded
/// name with every label in line.
fn rdata_size(record: Record, bytes: &[u8], chains: &Chains) -> Result<usize, Error> {
    let (skip, count) = match rdata_layout(record.kind) {
        Some((skip, count, _)) => (usize::from(skip), count),
        None => return Ok(record.data.len()),
    };
    let mut at = rdata_names(record.data, skip)?;
    let mut size = skip;
    let mut left = count;
    let mut failed = None;
    while left != 0 && failed.is_none() {
        match name_size(bytes, chains, at, record.data.end) {
            Ok((expanded, end)) => {
                size += expanded;
                at = end;
                left -= 1;
            }
            Err(error) => failed = Some(error),
        }
    }
    let Some(error) = failed else {
        return Ok(size + (record.data.end - at));
    };
    Err(error)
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
                // The emitter constructor validated these same pieces.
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
    fn advance_byte(
        &mut self,
        byte: u8,
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) -> Result<bool, Error> {
        if self.left != 0 {
            self.left = self.left.saturating_sub(1);
            return Ok(false);
        }
        let suffix = if let Some(high) = self.pointer.take() {
            let target = usize::from(u16::from(high & 0x3f) << 8 | u16::from(byte));
            if target < 12 || target >= self.start {
                return Err(Error::Pointer);
            }
            let length = *lengths.get(target).ok_or(Error::Pointer)?;
            if length == 0 {
                return Err(Error::Pointer);
            }
            length
        } else {
            if offset < lengths.len() {
                let Some(slot) = labels.get_mut(self.have) else {
                    return Err(Error::Name);
                };
                *slot = (
                    u16::try_from(offset).map_err(|_| Error::Length)?,
                    self.literal,
                );
                self.have = self.have.checked_add(1).ok_or(Error::Length)?;
            }
            match byte & 0xc0 {
                0 => {
                    self.literal = self
                        .literal
                        .checked_add(byte.saturating_add(1))
                        .ok_or(Error::Name)?;
                    if byte != 0 {
                        if self.literal == 255 {
                            return Err(Error::Name);
                        }
                        self.left = byte;
                        return Ok(false);
                    }
                    0
                }
                0xc0 => {
                    self.pointer = Some(byte);
                    return Ok(false);
                }
                _ => return Err(Error::Name),
            }
        };
        self.finish_name(suffix, lengths, labels)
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
    fn advance_byte(
        &mut self,
        byte: u8,
        offset: usize,
        lengths: &mut [u8; 16384],
        labels: &mut LabelPositions,
    ) -> Result<(), Error> {
        match self {
            Self::Failed(error) => return Err(*error),
            Self::Opaque => {}
            Self::Names {
                skip,
                left,
                tail,
                scan,
            } => {
                if *skip != 0 {
                    *skip = skip.saturating_sub(1);
                } else if *left != 0 {
                    scan.byte(byte, offset, lengths, labels);
                    if scan.result? {
                        *left = left.saturating_sub(1);
                        *scan = NameScan::new(offset.checked_add(1).ok_or(Error::Length)?);
                    }
                } else if *tail != 0 {
                    *tail = tail.saturating_sub(1);
                } else {
                    return Err(Error::Rdata);
                }
            }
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
        }
        Ok(())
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
        questions: Vec<Question>,
        records: [Vec<Record>; 3],
    }

    impl Fields {
        fn new() -> Self {
            Self {
                bytes: vec![0; 12],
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
            let ttl = 300u32;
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
        fn message(&self) -> Message<'_> {
            let [answers, authorities, additionals] = &self.records;
            Message {
                id: 17,
                flags: 0x8180,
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
    fn fixed_headers_and_addresses_roundtrip_at_every_cut() -> Result<(), Error> {
        for id in [0, 37, u16::MAX] {
            for flags in [0, 0x0100, 0x8583, 0x0030, 0x780f] {
                let value = Header {
                    id,
                    flags,
                    questions: 2,
                    answers: 7,
                    authorities: 0,
                    additionals: u16::MAX,
                };
                let wire = emit_in(Header::emitter(&value, &[])?, 1);
                let out = same_however_cut(Header::parser, &wire)?;
                assert_eq!(out.first().ok_or(Flaw::Cut)?.found(), value);
            }
        }
        for address in [[0; 4], [192, 0, 2, 19], [255; 4]] {
            let value = A { address };
            let wire = emit_in(A::emitter(&value, &[])?, 1);
            let out = same_however_cut(A::parser, &wire)?;
            assert_eq!(out.first().ok_or(Flaw::Cut)?.found(), value);
        }
        for address in [[0; 16], [0x20; 16], [255; 16]] {
            let value = Aaaa { address };
            let wire = emit_in(Aaaa::emitter(&value, &[])?, 1);
            let out = same_however_cut(Aaaa::parser, &wire)?;
            assert_eq!(out.first().ok_or(Flaw::Cut)?.found(), value);
        }
        Ok(())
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
        assert_eq!(header.id, value.id);
        assert_eq!(usize::from(header.questions), value.questions.len());
        assert_eq!(usize::from(header.answers), value.answers.len());
        assert_eq!(usize::from(header.authorities), value.authorities.len());
        assert_eq!(usize::from(header.additionals), value.additionals.len());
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
    /// name by its labels.
    fn meaning_of_rdata(bytes: &[u8], record: &Record) -> Result<Vec<Vec<Vec<u8>>>, Error> {
        let data = record.data.of(bytes).ok_or(Flaw::Span)?;
        let Some((skip, count, _)) = rdata_layout(record.kind) else {
            return Ok(vec![vec![data.to_vec()]]);
        };
        let chains = Chains::new(bytes, bytes.len());
        let mut at = record.data.start + usize::from(skip);
        let mut parts = vec![vec![
            bytes.get(record.data.start..at).ok_or(Flaw::Span)?.to_vec(),
        ]];
        for _ in 0..count {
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
            id: header.id,
            flags: header.flags,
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
        assert_eq!(parser.lengths[last], 1);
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
        assert!(check_name_span(last, &fields.bytes).is_ok());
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

    fn check_history(prefix: &[u8]) {
        let parser = Name::parser(prefix);
        for at in 12..prefix.len().min(parser.lengths.len()) {
            let expected = match suffix_length(prefix, at, prefix.len()) {
                Ok((size, _)) => size,
                Err(_) => 0,
            };
            assert_eq!(parser.lengths[at], expected, "suffix at {at}");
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
        ] {
            let mut fields = Fields::new();
            fields.question(b"\x01x\0", kind, 1);
            for section in 0..3 {
                fields.record(section, b"\xc0\x0c", kind, 1, data)?;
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
        let mut bad = wire;
        *bad.get_mut(3).ok_or(Error::Length)? |= 0x40;
        assert!(events(&bad).is_err());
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

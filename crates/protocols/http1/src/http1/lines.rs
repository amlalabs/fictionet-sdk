//! The lines of a head or of a trailer section, and where the section ends.
//!
//! RFC 9112 2.1 and 2.2: a head is a start-line and field lines, each ended
//! by CRLF, up to the first empty line. The scanner here finds those line
//! ends (`HeadSplitAny` with the strict choices: CRLF only, a bare CR left
//! in its line) in blocks, and stops as soon as a size limit that is judged
//! on unfinished octets is passed (`headerTooLargeAt`, `FieldLineTooLong`,
//! `ChunkedTrailerPart`). It reads nothing inside a line: it only tells
//! whether a line holds a control character or a bare CR.
//!
//! The scanner looks at one contiguous slice that starts at the section's
//! first octet. When more octets arrive, the slice grows and the scan goes
//! on from where it stopped; nothing is looked at twice.

use super::class::{FieldByte, NotCrLf, NotLf, NotSp, WordByte, at, part, scan, tail};
use alloc::vec::Vec;
use fictionet_codec::ascii::{Token, leading_short};

/// One line of a section: where its octets are, and what the parser found
/// in it. Offsets are from the section's first octet.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    /// The line's first octet.
    pub(super) start: u32,
    /// One past the line's last octet (the CRLF is not part of the line).
    pub(super) end: u32,
    /// One past the field name.
    pub(super) name_end: u32,
    /// The field value, without the whitespace around it.
    pub(super) value_start: u32,
    pub(super) value_end: u32,
    /// The next line of the same known field, plus one; zero when there is
    /// none.
    pub(super) next: u32,
    /// Every octet is HTAB, SP, VCHAR or obs-text.
    pub(super) clean: bool,
    /// The line holds a bare CR.
    pub(super) bare_cr: bool,
    /// Which known field this is (`Known`), once the line is parsed.
    pub(super) known: u8,
}

impl Row {
    pub(super) const EMPTY: Self = Self {
        start: 0,
        end: 0,
        name_end: 0,
        value_start: 0,
        value_end: 0,
        next: 0,
        clean: false,
        bare_cr: false,
        known: 0,
    };
}

/// Row `index`, or an empty one when the table is shorter.
#[inline]
pub(super) fn row(rows: &[Row], index: usize) -> Row {
    match rows.get(index) {
        Some(row) => *row,
        None => Row::EMPTY,
    }
}

/// Writes row `index`, when the table is that long.
#[inline]
pub(super) fn set_row(rows: &mut [Row], index: usize, row: Row) {
    if let Some(slot) = rows.get_mut(index) {
        *slot = row;
    }
}

/// The rows of a head or of a trailer section, which has at most `LINES`
/// lines. They take memory as lines come, and keep it for the next section.
#[derive(Clone)]
pub(super) struct Rows<const LINES: usize> {
    list: Vec<Row>,
}

impl<const LINES: usize> Rows<LINES> {
    pub(super) const fn new() -> Self {
        Self { list: Vec::new() }
    }

    pub(super) fn all(&self) -> &[Row] {
        &self.list
    }

    pub(super) fn all_mut(&mut self) -> &mut [Row] {
        &mut self.list
    }

    /// Writes `row` at `index`, the number of rows the section has so far.
    #[inline]
    pub(super) fn put(&mut self, index: usize, row: Row) {
        if index >= self.list.len() {
            self.grow(index);
        }
        set_row(&mut self.list, index, row);
    }

    /// Makes a place for row `index`. It runs seldom: a section writes over
    /// the rows of the ones before.
    #[cold]
    #[inline(never)]
    fn grow(&mut self, index: usize) {
        self.list.resize(index + 1, Row::EMPTY);
    }
}

/// What a section may hold, in octets (`Limits`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Bounds {
    /// Empty lines ignored before the start-line
    /// (`Choices.emptyLinesBefore`).
    pub(super) empties: usize,
    /// The start-line is a request-line, judged while unfinished by its
    /// words: the longest method and the longest request-target (RFC 9112
    /// 3).
    pub(super) words: bool,
    pub(super) max_method: usize,
    pub(super) max_target: usize,
    /// The section limit counts from the first octet, start-line included:
    /// a client's bound on what it holds of a response head. A head that
    /// ends inside it is never over it.
    pub(super) whole: bool,
    /// The largest field section. A head counts its closing empty line
    /// (`headPart`); a trailer section does not (`ChunkedTrailerPart`).
    pub(super) max_section: usize,
    pub(super) counts_end: bool,
    /// The longest field line (`FieldLineTooLong`).
    pub(super) max_line: usize,
    /// An LF with no CR before it is reported whatever limit it passes: a
    /// client's order (the reference's `trailerRun` and `responseOpen`).
    pub(super) lf_first: bool,
}

/// Where the scan stands inside the line it is in.
#[derive(Clone, Copy, Debug)]
enum Phase {
    /// Only HTAB, SP, VCHAR and obs-text so far.
    Plain,
    /// A control character was seen, and no CR yet.
    Control,
    /// The last octet was a CR.
    Cr,
    /// A bare CR was seen; the line ends at the next CRLF.
    Bare,
}

/// What rules out a request-line, found before the line ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StartFlaw {
    /// The first word is longer than the longest method, and a token up to
    /// the octet that passed the limit (`RequestError.methodTooLong`).
    Method,
    /// The second word is longer than the longest request-target
    /// (`RequestError.targetTooLong`).
    Target,
    /// It can become no request-line: the first word is over the method
    /// limit and no token up to the octet that passed it, more than an
    /// HTTP-version follows the second SP, or the second word is over the
    /// target limit after a first word that is no token or a CR
    /// (`RequestError.badRequestLine`).
    Bad,
}

/// The line a scan stopped in.
#[derive(Clone, Copy, Debug)]
pub(super) struct Tail {
    pub(super) start: usize,
    /// One past its last octet read, not counting a last CR that an LF can
    /// still make its line end.
    pub(super) end: usize,
    /// Such a CR was read.
    pub(super) pending: bool,
    /// It holds a control character or a bare CR.
    pub(super) flawed: bool,
}

/// What a scan found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Found {
    /// The section is not over and no limit is passed.
    More,
    /// The section ends after this many octets, within its limits.
    End(usize),
    /// The section ends after this many octets, and is over its limit.
    EndOver(usize),
    /// An LF with no CR before it: no line can end here, so no head can
    /// (`Lines` with `lfAlone = false`).
    BareLf,
    /// The start-line can become no request-line the reader takes.
    Start(StartFlaw),
    /// The field section or one of its lines is over its limit.
    TooLarge,
    /// An LF with no CR before it, and with it the field section or the
    /// line it is in is over its limit.
    BareLfOver,
}

/// Finds the lines of one section.
#[derive(Clone, Copy, Debug)]
pub(super) struct Scanner {
    /// Octets looked at.
    at: usize,
    /// Where the line being read starts.
    line: usize,
    phase: Phase,
    /// The line being read holds a control character.
    dirty: bool,
    /// The line being read holds a bare CR.
    bare: bool,
    /// The length of the line's part before its first CR, once one is seen.
    first_cr: usize,
    /// Empty lines ignored so far.
    empties: usize,
    /// The start-line is read (or the section has none).
    started: bool,
    /// Where the field section starts.
    section: usize,
    /// A field line with no CR that does not start with whitespace was read
    /// (`FieldLineTooLong` counts whitespace-led lines only after one).
    proper: bool,
    /// How far the start-line was searched for its first two SP, how many
    /// of them were found, and where.
    words_at: usize,
    spaces: usize,
    first_sp: usize,
    second_sp: usize,
    /// The start-line.
    pub(super) start: Row,
    /// Field lines read.
    pub(super) count: usize,
}

impl Scanner {
    pub(super) const fn new(start_line: bool) -> Self {
        Self {
            at: 0,
            line: 0,
            phase: Phase::Plain,
            dirty: false,
            bare: false,
            first_cr: 0,
            empties: 0,
            started: !start_line,
            section: 0,
            proper: false,
            words_at: 0,
            spaces: 0,
            first_sp: 0,
            second_sp: 0,
            start: Row::EMPTY,
            count: 0,
        }
    }

    /// Octets looked at so far: all of them belong to the section.
    pub(super) fn taken(&self) -> usize {
        self.at
    }

    /// The unfinished line.
    pub(super) fn tail(&self) -> Tail {
        let pending = matches!(self.phase, Phase::Cr) & !self.bare;
        let mut end = self.at;
        if pending {
            end = self.line.wrapping_add(self.first_cr);
        }
        Tail {
            start: self.line,
            end,
            pending,
            flawed: self.dirty | self.bare,
        }
    }

    /// After a scan found a limit passed: how many octets of the section had
    /// been read when it first was. The scan may have looked further, to
    /// the end of the octets it was given or of the line.
    pub(super) fn over_at(&self, bytes: &[u8], bounds: &Bounds) -> usize {
        let mut first = usize::MAX;
        let section = self
            .section
            .saturating_add(bounds.max_section)
            .saturating_add(1);
        if section <= self.at {
            first = section;
            // A section that does not count its closing CRLF does not count
            // a CR that starts a line while it can still begin that CRLF:
            // the octet after it, no LF, passes the limit.
            if !bounds.counts_end
                & (self.line.wrapping_add(1) == section)
                & (at(bytes, self.line) == b'\r' as u16)
            {
                first = section.saturating_add(1);
            }
        }
        if self.line_over(bounds, self.length(), at(bytes, self.line)) {
            let line = self.line.saturating_add(bounds.max_line).saturating_add(1);
            if line < first {
                first = line;
            }
        }
        first
    }

    /// Whether the start-line has been read to its end.
    pub(super) fn started(&self) -> bool {
        self.started
    }

    /// The length of the unfinished line's part before its first CR.
    fn length(&self) -> usize {
        match self.phase {
            Phase::Plain | Phase::Control => self.at.wrapping_sub(self.line),
            Phase::Cr | Phase::Bare => self.first_cr,
        }
    }

    /// Whether a field line of `length` octets before its first CR, starting
    /// with `first`, is over the line limit (`FieldLineTooLong`).
    fn line_over(&self, bounds: &Bounds, length: usize, first: u16) -> bool {
        if length <= bounds.max_line {
            return false;
        }
        if self.proper {
            return true;
        }
        (first != b' ' as u16) & (first != b'\t' as u16)
    }

    /// Whether the field section, read as far as `end` and not over, is past
    /// its limit. A CR that starts a line can still become the closing
    /// CRLF, which a trailer section does not count.
    fn section_over(&self, bounds: &Bounds, end: usize) -> bool {
        let mut size = end.wrapping_sub(self.section);
        if !bounds.counts_end {
            if let Phase::Cr = self.phase {
                if (self.line.wrapping_add(1) == end) & !self.bare {
                    size = size.wrapping_sub(1);
                }
            }
        }
        size > bounds.max_section
    }

    /// The length of the unfinished start-line: all of it, but for a last
    /// CR that can still become its CRLF.
    fn start_length(&self) -> usize {
        if matches!(self.phase, Phase::Cr) {
            return self.at.wrapping_sub(self.line).wrapping_sub(1);
        }
        self.at.wrapping_sub(self.line)
    }

    /// Where the first CR of the unfinished line is; past every offset when
    /// it has none.
    fn cr_at(&self) -> usize {
        match self.phase {
            Phase::Plain | Phase::Control => usize::MAX,
            Phase::Cr | Phase::Bare => self.line.wrapping_add(self.first_cr),
        }
    }

    /// Finds the first two SP of the start-line among its octets before
    /// `upto`, going on from where the last search stopped.
    fn words(&mut self, bytes: &[u8], upto: usize) {
        let line = part(bytes, 0, upto);
        while (self.spaces < 2) & (self.words_at < upto) {
            self.words_at = self
                .words_at
                .wrapping_add(scan::<NotSp>(line, self.words_at));
            if self.words_at < upto {
                if self.spaces == 0 {
                    self.first_sp = self.words_at;
                } else {
                    self.second_sp = self.words_at;
                }
                self.spaces = self.spaces.wrapping_add(1);
                self.words_at = self.words_at.wrapping_add(1);
            }
        }
    }

    /// What the request-line read as far as `upto` already rules out, in
    /// the order the octets settle it: a first word over the method limit,
    /// a second word over the target limit, more than the eight octets of
    /// an HTTP-version after the second SP (`RequestErrorAt` for
    /// `methodTooLong`, `targetTooLong` and `badRequestLine` on an
    /// unfinished request-line).
    fn start_flaw(
        &self,
        bytes: &[u8],
        bounds: &Bounds,
        from: usize,
        upto: usize,
        cr_at: usize,
    ) -> Option<StartFlaw> {
        let method_end = if self.spaces == 0 {
            upto
        } else {
            self.first_sp
        };
        if method_end.wrapping_sub(from) > bounds.max_method {
            // The octet that passed the limit settles it: a method too long
            // needs a token up to there (`methodTooLong`); a first word that
            // is already no token makes every request-line the octets can
            // become invalid (`badRequestLine`), a mandatory error that comes
            // first.
            let passed = from.saturating_add(bounds.max_method).saturating_add(1);
            let first = part(bytes, from, passed);
            if leading_short::<Token>(first) == first.len() {
                return Some(StartFlaw::Method);
            }
            return Some(StartFlaw::Bad);
        }
        if self.spaces == 0 {
            return None;
        }
        let target_end = if self.spaces == 1 {
            upto
        } else {
            self.second_sp
        };
        if target_end.wrapping_sub(self.first_sp).wrapping_sub(1) > bounds.max_target {
            // A target too long needs request words around it
            // (`RecvRequestWords`): a token before it, and no CR up to the
            // octet that passed the limit.
            let method = part(bytes, from, self.first_sp);
            let token = (self.first_sp != from) & (leading_short::<Token>(method) == method.len());
            let passed = self
                .first_sp
                .saturating_add(bounds.max_target)
                .saturating_add(1);
            if token & (cr_at > passed) {
                return Some(StartFlaw::Target);
            }
            return Some(StartFlaw::Bad);
        }
        if self.spaces == 1 {
            return None;
        }
        if upto.wrapping_sub(self.second_sp).wrapping_sub(1) > 8 {
            return Some(StartFlaw::Bad);
        }
        None
    }

    /// Whether the CR just read can still end, with an LF, a start-line or
    /// a trailer section within its limit.
    fn may_end(&self, bounds: &Bounds) -> bool {
        if !self.started {
            // A head counted whole is past its limit at this CR already.
            return !self.bare & !bounds.whole;
        }
        if bounds.counts_end {
            return false;
        }
        self.line.wrapping_add(1) == self.at
    }

    /// The octets of `bytes` this scan may look at: no further than the
    /// first octet that puts the field section past its limit, or a
    /// request-line past the longest one its words allow. One octet more
    /// when the last one is a CR that the next octet can still make the end
    /// of a start-line, or of a trailer section within its limit.
    fn window(&self, bytes: &[u8], bounds: &Bounds) -> usize {
        let mut end = if self.started | bounds.whole {
            self.section
                .saturating_add(bounds.max_section)
                .saturating_add(1)
        } else {
            self.line
                .saturating_add(bounds.max_method)
                .saturating_add(bounds.max_target)
                .saturating_add(12)
        };
        if matches!(self.phase, Phase::Cr) & (end == self.at) & self.may_end(bounds) {
            end = end.saturating_add(1);
        }
        if end < bytes.len() {
            return end;
        }
        bytes.len()
    }

    /// The line from `self.line` ends with the CRLF whose LF is at `lf`.
    /// Gives the end of the section when this is the empty line that closes
    /// it.
    fn close<const LINES: usize>(
        &mut self,
        bytes: &[u8],
        rows: &mut Rows<LINES>,
        bounds: &Bounds,
        lf: usize,
    ) -> Found {
        let end = lf.wrapping_sub(1);
        let next = lf.wrapping_add(1);
        let empty = end == self.line;
        let mut found = Row::EMPTY;
        found.start = self.line as u32;
        found.end = end as u32;
        found.clean = !self.dirty & !self.bare;
        found.bare_cr = self.bare;
        let length = if self.bare {
            self.first_cr
        } else {
            end.wrapping_sub(self.line)
        };
        let first = at(bytes, self.line);
        if self.started & !empty & self.line_over(bounds, length, first) {
            // The line stays the unfinished one, so that `tail` and
            // `over_at` still describe it.
            return Found::TooLarge;
        }
        let started = self.started;
        let line = self.line;
        self.line = next;
        self.at = next;
        self.phase = Phase::Plain;
        self.dirty = false;
        self.bare = false;
        if !started {
            if empty & (self.empties < bounds.empties) {
                self.empties = self.empties.wrapping_add(1);
                self.section = next;
                self.words_at = next;
                return Found::More;
            }
            if bounds.words {
                self.words(bytes, end);
                let mut cr_at = usize::MAX;
                if found.bare_cr {
                    cr_at = line.wrapping_add(self.first_cr);
                }
                if let Some(flaw) = self.start_flaw(bytes, bounds, line, end, cr_at) {
                    return Found::Start(flaw);
                }
            }
            self.start = found;
            self.started = true;
            if !bounds.whole {
                self.section = next;
            }
            return Found::More;
        }
        if empty {
            // A head counted whole ends inside its window, so its field
            // section, all that its limit is on (`ResponseWithin`), is
            // within it.
            if bounds.whole {
                return Found::End(next);
            }
            let size = if bounds.counts_end { next } else { line };
            if size.wrapping_sub(self.section) > bounds.max_section {
                return Found::EndOver(next);
            }
            return Found::End(next);
        }
        if !found.bare_cr & (first != b' ' as u16) & (first != b'\t' as u16) {
            self.proper = true;
        }
        // No section within its limit has more than `LINES` lines.
        if self.count >= LINES {
            return Found::TooLarge;
        }
        rows.put(self.count, found);
        self.count = self.count.wrapping_add(1);
        Found::More
    }

    /// One move inside a line: a run of octets that leaves the phase as it
    /// is, then the octet that ends the run.
    fn advance<const LINES: usize>(
        &mut self,
        bytes: &[u8],
        rows: &mut Rows<LINES>,
        bounds: &Bounds,
        end: usize,
    ) -> Found {
        let rest = tail(part(bytes, 0, end), self.at);
        match self.phase {
            Phase::Plain => {
                self.at = self.at.wrapping_add(scan::<FieldByte>(rest, 0));
                let lf = self.at.wrapping_add(1);
                if (lf < end)
                    & (at(bytes, self.at) == b'\r' as u16)
                    & (at(bytes, lf) == b'\n' as u16)
                {
                    return self.close(bytes, rows, bounds, lf);
                }
                self.stop(bytes, end)
            }
            Phase::Control => {
                self.at = self.at.wrapping_add(scan::<NotCrLf>(rest, 0));
                self.stop(bytes, end)
            }
            Phase::Cr => {
                let byte = at(rest, 0);
                if byte == b'\n' as u16 {
                    return self.close(bytes, rows, bounds, self.at);
                }
                if byte == b'\r' as u16 {
                    self.bare = true;
                    self.at = self.at.wrapping_add(1);
                    return Found::More;
                }
                if byte != 256 {
                    self.bare = true;
                    self.phase = Phase::Bare;
                }
                Found::More
            }
            Phase::Bare => {
                self.at = self.at.wrapping_add(scan::<NotLf>(rest, 0));
                if self.at >= end {
                    // The last octet may be the CR of the closing CRLF.
                    if at(bytes, self.at.wrapping_sub(1)) == b'\r' as u16 {
                        self.phase = Phase::Cr;
                    }
                    return Found::More;
                }
                if at(bytes, self.at.wrapping_sub(1)) == b'\r' as u16 {
                    return self.close(bytes, rows, bounds, self.at);
                }
                Found::BareLf
            }
        }
    }

    /// After a run in `Plain` or `Control`: the octet at `self.at`, if the
    /// window has one, is a control character, a CR or an LF.
    fn stop(&mut self, bytes: &[u8], end: usize) -> Found {
        if self.at >= end {
            return Found::More;
        }
        let byte = at(bytes, self.at);
        if byte == b'\r' as u16 {
            self.first_cr = self.at.wrapping_sub(self.line);
            self.phase = Phase::Cr;
            self.at = self.at.wrapping_add(1);
            return Found::More;
        }
        if byte == b'\n' as u16 {
            return Found::BareLf;
        }
        self.dirty = true;
        self.phase = Phase::Control;
        self.at = self.at.wrapping_add(1);
        Found::More
    }

    /// An offset up to which the unfinished line, with no CR and no LF in
    /// it, passes no limit: `judge` finds nothing while the octets end at or
    /// before it, and `window` reaches past it.
    #[inline]
    fn quiet(&self, bounds: &Bounds) -> usize {
        let section = self.section.saturating_add(bounds.max_section);
        if self.started {
            let line = self.line.saturating_add(bounds.max_line);
            if line < section {
                return line;
            }
            return section;
        }
        if !bounds.words {
            return section;
        }
        // A request-line, as far as its SP were found (`words` has found
        // every SP read: an SP ends the run this offset is for). Its word
        // in progress passes no limit up to here (`start_flaw`).
        if self.spaces == 0 {
            return self.line.saturating_add(bounds.max_method);
        }
        if self.spaces == 1 {
            return self
                .first_sp
                .saturating_add(bounds.max_target)
                .saturating_add(1);
        }
        self.second_sp.saturating_add(9)
    }

    /// Whether the scan can move: octets are left in the window, or a line
    /// just ended and the window may have grown.
    fn settled(&self, end: usize) -> bool {
        self.at >= end
    }

    /// The limits as they stand when the window is used up and the section
    /// is not over (`headerTooLargeAt` on an unfinished head).
    fn judge(&mut self, bytes: &[u8], bounds: &Bounds, end: usize) -> Found {
        if !self.started & bounds.words {
            let upto = self.line.wrapping_add(self.start_length());
            self.words(bytes, upto);
            return match self.start_flaw(bytes, bounds, self.line, upto, self.cr_at()) {
                Some(flaw) => Found::Start(flaw),
                None => Found::More,
            };
        }
        if !self.started {
            if self.section_over(bounds, end) {
                return Found::TooLarge;
            }
            return Found::More;
        }
        if self.section_over(bounds, end) {
            return Found::TooLarge;
        }
        if self.line_over(bounds, self.length(), at(bytes, self.line)) {
            return Found::TooLarge;
        }
        Found::More
    }

    /// Reads on in `bytes`, which starts at the section's first octet and
    /// holds everything scanned before. Lines found go to `rows`. A result
    /// other than `More` is final.
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn scan<const LINES: usize>(
        &mut self,
        bytes: &[u8],
        rows: &mut Rows<LINES>,
        bounds: &Bounds,
    ) -> Found {
        if matches!(self.phase, Phase::Plain) & (bytes.len() <= self.quiet(bounds)) {
            // Far from every limit: a run of plain octets needs no window
            // and no judging. This is the whole step when the octets end
            // inside the run, as when they come one at a time. In a
            // request-line the run stops at an SP, which moves its limits.
            let run = if self.started | !bounds.words {
                scan::<FieldByte>(bytes, self.at)
            } else {
                scan::<WordByte>(bytes, self.at)
            };
            self.at = self.at.wrapping_add(run);
            if self.at >= bytes.len() {
                return Found::More;
            }
        }
        self.lines(bytes, rows, bounds)
    }

    /// `scan`, from any place in a line and up to any limit. Kept out of
    /// line so that `scan` stays the few instructions of its fast path.
    #[inline(never)]
    fn lines<const LINES: usize>(
        &mut self,
        bytes: &[u8],
        rows: &mut Rows<LINES>,
        bounds: &Bounds,
    ) -> Found {
        let mut found = Found::More;
        let mut going = true;
        while going {
            let end = self.window(bytes, bounds);
            if self.settled(end) {
                going = false;
                found = self.judge(bytes, bounds, end);
            } else {
                found = self.advance(bytes, rows, bounds, end);
                going = matches!(found, Found::More);
            }
        }
        if let Found::BareLf = found {
            // A limit passed on the way to the LF comes first: it has a
            // required status (`ErrorHasRequiredStatus`).
            let end = self.at.wrapping_add(1);
            if !self.started & bounds.words {
                // So does what the request-line's words ruled out before
                // the LF: those octets came first.
                self.words(bytes, self.at);
                if let Some(flaw) = self.start_flaw(bytes, bounds, self.line, self.at, self.cr_at())
                {
                    return Found::Start(flaw);
                }
            }
            if self.started & !bounds.lf_first {
                if self.section_over(bounds, end) {
                    return Found::BareLfOver;
                }
                if self.line_over(bounds, self.length(), at(bytes, self.line)) {
                    return Found::BareLfOver;
                }
            }
        }
        found
    }
}

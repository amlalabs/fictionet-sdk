extern crate alloc;

use alloc::vec::Vec;
use core::{convert::Infallible, error::Error, fmt, marker::PhantomData};
use fictionet::stdlib::codec::{Buffer, Decode, ReserveError, Step, Wire, reserve_bytes};
use fictionet_buf::Audit;

/// Applies a closure to each item without changing framing or errors.
pub struct Map<D, F> {
    inner: D,
    f: F,
}
impl<D, F> Map<D, F> {
    /// Wraps a decoder and its item mapping closure.
    pub fn new(inner: D, f: F) -> Self {
        Self { inner, f }
    }
    /// Access to the wrapped decoder for mode changes between items.
    pub fn inner(&mut self) -> &mut D {
        &mut self.inner
    }
}
impl<D: Decode, U, F: FnMut(D::Item) -> U> Decode for Map<D, F> {
    type Item = U;
    type Error = D::Error;
    const NAME: &'static str = D::NAME;
    fn capacity(&self) -> usize {
        self.inner.capacity()
    }
    fn held(&self) -> usize {
        self.inner.held()
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<U>, D::Error> {
        Ok(self.inner.decode(input, eof)?.map(&mut self.f))
    }
}

/// Collects one complete [`Wire`] value at EOF, including empty values.
/// [`Collect::bytes`] yields the raw bytes without parsing.
/// Input stays in the driver's buffer.
///
/// Read with a fresh collector and EOF for each datagram, as a datagram
/// [layer](fictionet::stdlib::layer) may, `Collect<T>` yields one `T: Wire`
/// per datagram. A parse error rejects that datagram without ending the socket.
pub struct Collect<M, const RAW: bool = false> {
    limit: usize,
    taken: bool,
    marker: PhantomData<M>,
}
impl<M, const RAW: bool> Collect<M, RAW> {
    /// Accepts at most `limit` bytes. Clamps to [`Buffer::MAX_LIMIT`] minus
    /// one so a byte beyond the limit can be refused before EOF.
    pub fn new(limit: usize) -> Self {
        Self {
            limit: limit.min(Buffer::MAX_LIMIT.saturating_sub(1)),
            taken: false,
            marker: PhantomData,
        }
    }
}
impl Collect<Vec<u8>, true> {
    /// Collects one raw byte vector at EOF, bounded by `limit`.
    pub fn bytes(limit: usize) -> Self {
        Self::new(limit)
    }
}
/// Why collection failed.
#[derive(Audit, Clone, Debug, PartialEq, Eq)]
pub enum CollectError<E> {
    /// The input exceeded the configured limit.
    TooLong {
        /// Maximum accepted bytes.
        limit: usize,
    },
    /// The complete bytes failed to parse.
    Parse(E),
}
impl<E: fmt::Display> fmt::Display for CollectError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong { limit } => write!(f, "collection exceeds {limit} bytes"),
            Self::Parse(_) => f.write_str("the collected bytes did not parse"),
        }
    }
}
impl<E: Error + 'static> Error for CollectError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Parse(e) => Some(e),
            Self::TooLong { .. } => None,
        }
    }
}
impl<M: Wire> Decode for Collect<M> {
    type Item = M;
    type Error = CollectError<M::ParseError>;
    const NAME: &'static str = "collection";
    fn capacity(&self) -> usize {
        self.limit.saturating_add(1)
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<M>, Self::Error> {
        self.collect(input, eof, M::parse)
    }
}

impl Decode for Collect<Vec<u8>, true> {
    type Item = Vec<u8>;
    type Error = CollectError<core::convert::Infallible>;
    const NAME: &'static str = "bytes";
    fn capacity(&self) -> usize {
        self.limit.saturating_add(1)
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error> {
        self.collect(input, eof, |bytes| Ok(bytes.to_vec()))
    }
}

impl<M, const RAW: bool> Collect<M, RAW> {
    fn collect<T, E>(
        &mut self,
        input: &[u8],
        eof: bool,
        parse: impl FnOnce(&[u8]) -> Result<T, E>,
    ) -> Result<Step<T>, CollectError<E>> {
        if self.taken {
            return Ok(Step::End);
        }
        if input.len() > self.limit {
            return Err(CollectError::TooLong { limit: self.limit });
        }
        if !eof {
            return Ok(Step::Need);
        }
        let item = parse(input).map_err(CollectError::Parse)?;
        self.taken = true;
        Ok(Step::Item(item, input.len()))
    }
}

/// Accepted line terminators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ending {
    /// Only CR followed by LF.
    Crlf,
    /// LF, optionally preceded by CR.
    LfOrCrlf,
    /// LF, CR, or CR followed by LF. A final CR ends its line at once.
    /// If the next byte, in a later chunk, is LF, it is skipped, so a
    /// split CRLF remains one terminator.
    LfOrCrOrCrlf,
}
/// Why one line was refused. Framing continues after the refused line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineError {
    /// The content, excluding its terminator, was too long.
    TooLong {
        /// Maximum content bytes.
        max: usize,
    },
    /// A bare LF was used when CRLF was required.
    BareLf,
    /// EOF arrived before the line terminator.
    Unterminated,
}
impl fmt::Display for LineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong { max } => write!(f, "line exceeds {max} bytes"),
            Self::BareLf => f.write_str("line requires CRLF"),
            Self::Unterminated => f.write_str("unterminated line"),
        }
    }
}
impl Error for LineError {}

/// Incremental line framing with a content limit and an ending policy.
/// Overlong lines produce one error item, then skip through their terminator.
/// The scan cursor keeps work linear, including split terminators.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Lines {
    max: usize,
    ending: Ending,
    scanned: usize,
    examined: u64,
    skipping: bool,
    // The last terminator was a CR at the end of the input, so an LF that
    // starts the next input belongs to it.
    after_cr: bool,
}
impl Lines {
    /// Creates a reader. `max` excludes the terminator and is clamped to
    /// [`Buffer::MAX_LIMIT`] minus two. Capacity includes both CR and LF.
    pub fn new(max: usize, ending: Ending) -> Self {
        Self {
            max: max.min(Buffer::MAX_LIMIT.saturating_sub(2)),
            ending,
            scanned: 0,
            examined: 0,
            skipping: false,
            after_cr: false,
        }
    }
    /// Bytes searched for line terminators, including discarded overlong
    /// lines, saturating at `u64::MAX`. Cumulative across lines. Constant-time
    /// CRLF lookahead and copying the line's content are not counted.
    pub fn examined(&self) -> u64 {
        self.examined
    }
}
impl Decode for Lines {
    type Item = Result<Vec<u8>, LineError>;
    type Error = Infallible;
    const NAME: &'static str = "lines";
    fn capacity(&self) -> usize {
        self.max.saturating_add(2)
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Infallible> {
        Ok(self.scan(input, eof).map(|line| line.map(<[u8]>::to_vec)))
    }
}
impl Lines {
    /// Scans a line borrowed from the input, without copying its content.
    pub fn scan<'a>(&mut self, input: &'a [u8], eof: bool) -> Step<Result<&'a [u8], LineError>> {
        if self.after_cr && !input.is_empty() {
            self.after_cr = false;
            if input.first() == Some(&b'\n') {
                return Step::Skip(1);
            }
        }
        if self.skipping {
            self.scanned = 0;
            let newline = input
                .iter()
                .position(|b| *b == b'\n' || (self.ending == Ending::LfOrCrOrCrlf && *b == b'\r'));
            self.examined = self
                .examined
                .saturating_add(newline.map_or(input.len(), |i| i.saturating_add(1)) as u64);
            if let Some(i) = newline {
                let mut n = i.saturating_add(1);
                if self.ending == Ending::LfOrCrOrCrlf && input.get(i) == Some(&b'\r') {
                    if input.get(n) == Some(&b'\n') {
                        n = n.saturating_add(1);
                    } else {
                        self.after_cr = n == input.len() && !eof;
                    }
                }
                self.skipping = false;
                return Step::Skip(n);
            }
            return if input.is_empty() {
                Step::Need
            } else {
                Step::Skip(input.len())
            };
        }
        let scan = self.scanned.min(input.len());
        // Stop at capacity even if the caller supplied a larger buffer.
        // This keeps the TooLong decision independent of chunk boundaries.
        let stop = input.len().min(self.capacity());
        let scanned = input.get(scan..stop).unwrap_or_default();
        let newline = scanned
            .iter()
            .position(|b| *b == b'\n' || (self.ending == Ending::LfOrCrOrCrlf && *b == b'\r'));
        self.examined = self
            .examined
            .saturating_add(newline.map_or(scanned.len(), |i| i.saturating_add(1)) as u64);
        let newline = newline.map(|i| scan.saturating_add(i));
        if let Some(i) = newline {
            let any_cr = self.ending == Ending::LfOrCrOrCrlf;
            let mut n = i.saturating_add(1);
            if any_cr && input.get(i) == Some(&b'\r') {
                if input.get(n) == Some(&b'\n') {
                    n = n.saturating_add(1);
                } else {
                    self.after_cr = n == input.len() && !eof;
                }
            }
            let cr = !any_cr && i.checked_sub(1).and_then(|p| input.get(p)) == Some(&b'\r');
            let content = i.saturating_sub(usize::from(cr));
            self.scanned = 0;
            let line = if content > self.max {
                Err(LineError::TooLong { max: self.max })
            } else if !cr && self.ending == Ending::Crlf {
                Err(LineError::BareLf)
            } else {
                Ok(input.get(..content).unwrap_or_default())
            };
            return Step::Item(line, n);
        }
        self.scanned = stop;
        if stop >= self.capacity() {
            self.scanned = 0;
            self.skipping = true;
            return Step::Item(Err(LineError::TooLong { max: self.max }), stop);
        }
        if eof && !input.is_empty() {
            self.scanned = 0;
            return Step::Item(Err(LineError::Unterminated), input.len());
        }
        Step::Need
    }
}

/// The contribution of one decoded fragment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fragment<T> {
    /// Bytes to append to the current message.
    Part {
        /// Fragment payload.
        data: Vec<u8>,
        /// Whether this completes the message.
        last: bool,
    },
    /// A control item that passes through without changing the assembly.
    Whole(T),
}
/// A completed message or a control item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Assembled<T> {
    /// The joined fragment bytes.
    Message(Vec<u8>),
    /// An unchanged control item.
    Whole(T),
}
/// Why fragment assembly failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AssembleError<E> {
    /// The fragment decoder failed.
    Inner(E),
    /// The message exceeded its limit.
    TooLong {
        /// Maximum message bytes.
        limit: usize,
    },
    /// Storage for the message could not be allocated.
    Allocation,
    /// The stream ended before the final fragment, even for an empty message.
    Incomplete {
        /// Payload bytes awaiting a final fragment.
        held: usize,
    },
}
impl<E: fmt::Display> fmt::Display for AssembleError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Inner(_) => f.write_str("the fragment decoder failed"),
            Self::TooLong { limit } => write!(f, "assembly exceeds {limit} bytes"),
            Self::Allocation => f.write_str("assembly allocation failed"),
            Self::Incomplete { held } => write!(f, "incomplete assembly of {held} bytes"),
        }
    }
}
impl<E: Error + 'static> Error for AssembleError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Inner(e) => Some(e),
            Self::TooLong { .. } | Self::Allocation | Self::Incomplete { .. } => None,
        }
    }
}
/// Joins fragments under one message limit. Control items pass through.
pub struct Assemble<D, F> {
    inner: D,
    f: F,
    buf: Vec<u8>,
    limit: usize,
    active: bool,
}
impl<D, F> Assemble<D, F> {
    /// Creates an assembler. `limit` bounds the retained message bytes and
    /// is clamped to [`Buffer::MAX_LIMIT`].
    pub fn new(inner: D, limit: usize, f: F) -> Self {
        Self {
            inner,
            f,
            buf: Vec::new(),
            limit: limit.min(Buffer::MAX_LIMIT),
            active: false,
        }
    }
}
impl<D: Decode, T, F: FnMut(D::Item) -> Fragment<T>> Decode for Assemble<D, F> {
    type Item = Assembled<T>;
    type Error = AssembleError<D::Error>;
    const NAME: &'static str = D::NAME;
    fn capacity(&self) -> usize {
        self.inner.capacity()
    }
    fn held(&self) -> usize {
        self.buf.len().saturating_add(self.inner.held())
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error> {
        match self
            .inner
            .decode(input, eof)
            .map_err(AssembleError::Inner)?
        {
            Step::Item(item, n) => match (self.f)(item) {
                Fragment::Whole(item) => Ok(Step::Item(Assembled::Whole(item), n)),
                Fragment::Part { data, last } => {
                    reserve_bytes(&mut self.buf, data.len(), self.limit).map_err(|error| {
                        match error {
                            ReserveError::TooLong { limit } => AssembleError::TooLong { limit },
                            ReserveError::Allocation => AssembleError::Allocation,
                        }
                    })?;
                    self.buf.extend_from_slice(&data);
                    self.active = !last;
                    Ok(if last {
                        Step::Item(Assembled::Message(core::mem::take(&mut self.buf)), n)
                    } else {
                        Step::Skip(n)
                    })
                }
            },
            Step::Skip(n) => Ok(Step::Skip(n)),
            Step::Need if eof && input.is_empty() && self.active => {
                Err(AssembleError::Incomplete {
                    held: self.buf.len(),
                })
            }
            Step::End if self.active => Err(AssembleError::Incomplete {
                held: self.buf.len(),
            }),
            Step::Need => Ok(Step::Need),
            Step::End => Ok(Step::End),
        }
    }
}

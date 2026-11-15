//! Handles: how an output points at bytes its parser kept.
//!
//! What a parser finds borrows only the input of the call that gave it. A
//! line or a string cut across inputs is in none of them whole, so the
//! parser keeps it in a [`Scratch`] and gives a [`Text`]: a handle that
//! says where the bytes are. Whoever fed the parser reads the handle with
//! the parser's kept bytes and the input of that call:
//!
//! ```
//! use fictionet_codec::parse::{Fed, Parse, Until};
//!
//! let mut lines = Until::<b'\n', 16>::new();
//! assert!(matches!(lines.feed(b"cut in "), Ok((7, Fed::Nothing))));
//! let input = b"two\nrest";
//! let Ok((4, Fed::Last(line))) = lines.feed(input) else {
//!     panic!("a line ends in this input");
//! };
//! assert_eq!(line.of(lines.held(), input), Some(&b"cut in two"[..]));
//! ```
//!
//! Bytes that are whole in one input stay there and are not copied: the
//! handle then points into the input.

use crate::parse::Span;

/// A scratch has no room for the bytes it was given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full;

/// The bytes a parser keeps: at most `CAP` of them, in the parser itself.
#[derive(Clone, Copy, Debug)]
pub struct Scratch<const CAP: usize> {
    pub(crate) bytes: [u8; CAP],
    pub(crate) len: usize,
}

impl<const CAP: usize> Scratch<CAP> {
    /// A scratch that keeps nothing.
    pub const fn new() -> Self {
        Scratch {
            bytes: [0; CAP],
            len: 0,
        }
    }

    /// Forgets every byte kept.
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// The count of bytes kept.
    pub fn len(&self) -> usize {
        self.len.min(CAP)
    }

    /// Whether nothing is kept.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The bytes kept, oldest first.
    pub fn bytes(&self) -> &[u8] {
        match self.bytes.get(..self.len) {
            Some(kept) => kept,
            None => &self.bytes,
        }
    }

    /// Keeps one more byte.
    #[inline]
    pub fn push(&mut self, byte: u8) -> Result<(), Full> {
        let slot = self.bytes.get_mut(self.len).ok_or(Full)?;
        *slot = byte;
        self.len = self.len.saturating_add(1);
        Ok(())
    }

    /// Keeps `more` after what is kept, or nothing of it if it does not
    /// all fit.
    #[inline]
    pub fn extend(&mut self, more: &[u8]) -> Result<(), Full> {
        let end = self.len.checked_add(more.len()).ok_or(Full)?;
        self.bytes
            .get_mut(self.len..end)
            .ok_or(Full)?
            .copy_from_slice(more);
        self.len = end;
        Ok(())
    }

    /// Forgets the bytes kept after the first `len`.
    pub fn truncate(&mut self, len: usize) {
        self.len = self.len.min(len);
    }

    /// A handle to the bytes kept from position `start` on.
    pub fn since(&self, start: usize) -> Text {
        let end = self.len();
        Text::held(Span {
            start: start.min(end),
            end,
        })
    }
}

impl<const CAP: usize> Default for Scratch<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

/// A handle to a run of bytes: either in the input of the call that gave
/// the handle, or kept by the parser that gave it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Text {
    pub(crate) span: Span,
    pub(crate) kept: bool,
}

impl Text {
    /// A handle to no bytes.
    pub const EMPTY: Text = Text::input(Span::EMPTY);

    /// A handle to bytes of the input, at `span` of it.
    pub const fn input(span: Span) -> Text {
        Text { span, kept: false }
    }

    /// A handle to bytes the parser kept, at `span` of them.
    pub const fn held(span: Span) -> Text {
        Text { span, kept: true }
    }

    /// The count of bytes.
    pub const fn len(&self) -> usize {
        self.span.len()
    }

    /// Whether there are no bytes.
    pub const fn is_empty(&self) -> bool {
        self.span.is_empty()
    }

    /// Whether the bytes are kept by the parser. If not, they are in the
    /// input.
    pub const fn is_held(&self) -> bool {
        self.kept
    }

    /// The bytes: `held` is what the parser that gave this handle keeps,
    /// and `input` the input of the call that gave it. `None` if the
    /// handle is read with other bytes than those and does not fit them.
    pub fn of<'a>(&self, held: &'a [u8], input: &'a [u8]) -> Option<&'a [u8]> {
        self.span.of(if self.kept { held } else { input })
    }

    /// The same handle, for an input that began `by` bytes earlier: a
    /// parser that fed a part the rest of its own input gives the part's
    /// handle out with this. Bytes the parser keeps do not move.
    pub fn shifted(self, by: usize) -> Text {
        if self.kept {
            return self;
        }
        Text::input(Span {
            start: self.span.start.saturating_add(by),
            end: self.span.end.saturating_add(by),
        })
    }

    /// A handle to a part of these bytes: from position `start` of them up
    /// to position `end`. Positions past the last byte mean the last byte.
    pub fn part(&self, start: usize, end: usize) -> Text {
        let len = self.len();
        let end = end.min(len);
        let start = start.min(end);
        Text {
            span: Span {
                start: self.span.start.saturating_add(start),
                end: self.span.start.saturating_add(end),
            },
            kept: self.kept,
        }
    }
}

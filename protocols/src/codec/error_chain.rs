use core::fmt::{self, Debug, Display};

/// An error with every error it wraps, as one line: each error's own text,
/// then its source's, joined by `: `.
///
/// An error's own text names only its own context, and the error it wraps
/// comes through `source`, so a log or a screen that shows an error shows
/// it this way.
#[derive(Clone, Copy)]
pub struct ErrorChain<'a>(pub &'a (dyn core::error::Error + 'static));

impl Display for ErrorChain<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for e in core::iter::successors(Some(self.0), |e| e.source()) {
            if !first {
                f.write_str(": ")?;
            }
            first = false;
            Display::fmt(e, f)?;
        }
        Ok(())
    }
}

impl Debug for ErrorChain<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

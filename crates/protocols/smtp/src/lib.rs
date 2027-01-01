#![no_std]
//! SMTP wire values, delivery notifications and delivery planning.
//! Command parsers take one complete line without its CRLF.
//! Writers include CRLF. Reply text permits horizontal tabs.

extern crate alloc;
mod envelope;
mod report;
mod route;
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::{fmt, str::FromStr};
pub use envelope::{Body, Mail, Notify, Recipient, Return, domain};
pub use report::{Action, Delivery, Report};
pub use route::{Mx, Retry, RouteError, exchangers};

/// Invalid wire value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Bad grammar or control character.
    Syntax,
    /// Invalid mailbox or path.
    Path,
    /// Repeated parameter.
    Duplicate,
    /// Unknown extension.
    Unsupported,
    /// Too many octets.
    Length,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::error::Error for Error {}

/// An enhanced mail status. The class is 2, 4 or 5.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Status {
    /// Success, temporary failure or permanent failure.
    pub class: u8,
    /// General cause.
    pub subject: u16,
    /// Specific cause.
    pub detail: u16,
}

fn number(s: &str) -> Result<u16, Error> {
    if s.is_empty() || s.len() > 3 || s.starts_with('+') || s.len() > 1 && s.starts_with('0') {
        return Err(Error::Syntax);
    }
    s.parse().map_err(|_| Error::Syntax)
}

impl FromStr for Status {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self, Error> {
        let (class, tail) = s.split_once('.').ok_or(Error::Syntax)?;
        let (subject, detail) = tail.split_once('.').ok_or(Error::Syntax)?;
        if !matches!(class, "2" | "4" | "5") {
            return Err(Error::Syntax);
        }
        Ok(Self {
            class: class.as_bytes()[0] - b'0',
            subject: number(subject)?,
            detail: number(detail)?,
        })
    }
}
impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.class, self.subject, self.detail)
    }
}

/// One complete SMTP reply. Multiline reply text is joined with LF.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Reply {
    /// Three digit SMTP reply code.
    pub code: u16,
    /// Text including any enhanced status code.
    pub text: String,
}
impl Reply {
    /// Read a single reply line and whether more lines follow.
    ///
    /// # Errors
    /// Invalid code, separator, control or line length.
    pub fn line(line: &str) -> Result<(Self, bool), Error> {
        if line.len() > 510 {
            return Err(Error::Length);
        }
        let code = number(line.get(..3).ok_or(Error::Syntax)?)?;
        if !(200..600).contains(&code) {
            return Err(Error::Syntax);
        }
        let more = match line.as_bytes().get(3) {
            Some(b'-') => true,
            None | Some(b' ') => false,
            _ => return Err(Error::Syntax),
        };
        let text = line.get(4..).unwrap_or("");
        for c in text.chars() {
            if c.is_control() && c != '\t' {
                return Err(Error::Syntax);
            }
        }
        Ok((
            Self {
                code,
                text: text.to_string(),
            },
            more,
        ))
    }

    /// Recognize an enhanced status only when the classes agree.
    #[must_use]
    pub fn status(&self) -> Option<Status> {
        let status = self
            .text
            .split_ascii_whitespace()
            .next()?
            .parse::<Status>()
            .ok()?;
        if u16::from(status.class) == self.code / 100 {
            Some(status)
        } else {
            None
        }
    }

    /// Format one or more reply lines.
    ///
    /// # Errors
    /// Invalid code, control or line length.
    pub fn write(&self) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        let mut lines = self.text.split('\n').peekable();
        while let Some(s) = lines.next() {
            let sep = if lines.peek().is_some() { '-' } else { ' ' };
            let line = format!("{}{sep}{s}", self.code);
            Self::line(&line)?;
            out.extend_from_slice(line.as_bytes());
            out.extend_from_slice(b"\r\n");
        }
        Ok(out)
    }
}

fn safe(s: &str) -> Result<(), Error> {
    for c in s.chars() {
        if c.is_control() {
            return Err(Error::Syntax);
        }
    }
    Ok(())
}

/// Parse a nonnegative decimal number with no sign.
///
/// # Errors
/// Empty, nondecimal or too large.
pub fn decimal(s: &str) -> Result<u64, Error> {
    if s.starts_with('+') {
        return Err(Error::Syntax);
    }
    s.parse().map_err(|_| Error::Syntax)
}

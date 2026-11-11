//! The line a costed session prints when it ends: `Costs::print` (cost.rs
//! beside this file) writes it, and the verify commands read it back
//! (`xtask/src/resources.rs`, which includes this file too). Its
//! [`Display`](fmt::Display) is the one definition of the format;
//! [`CostLine::find`] reads it back piece by piece, with the same words.

// Each binary that includes it uses only part of it.
#![allow(dead_code)]

use core::fmt;
use std::string::String;

/// What a session's steps came to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CostLine {
    /// The session, as named to `Costs::new`.
    pub session: String,
    /// The steps checked.
    pub steps: usize,
    /// The step that came closest to its charge: the most bytes live at
    /// once, against the bytes charged.
    pub charge: Closest,
    /// The step that came closest to its linear bound: the bytes asked
    /// for, against the bytes allowed.
    pub linear: Closest,
}

/// How close a bound came: `used` of `allowed` bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Closest {
    pub used: usize,
    pub allowed: usize,
}

impl Closest {
    /// No step yet: nothing of one byte.
    pub(crate) const NONE: Closest = Closest {
        used: 0,
        allowed: 1,
    };

    /// Whichever of `self` and `other` used the larger share of what it
    /// was allowed.
    pub(crate) fn nearer(self, other: Closest) -> Closest {
        let ours = self.used as u128 * other.allowed as u128;
        let theirs = other.used as u128 * self.allowed as u128;
        if theirs > ours {
            return other;
        }
        self
    }

    /// `"<used> of <allowed>"` at the start of `text`, and what follows.
    fn read(text: &str) -> Option<(Closest, &str)> {
        let (used, rest) = number(text)?;
        let (allowed, rest) = number(rest.strip_prefix(OF)?)?;
        Some((Closest { used, allowed }, rest))
    }
}

/// A line that starts a cost line but is not one [`CostLine`] prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Malformed<'a>(pub &'a str);

/// The words between the numbers, as [`CostLine`]'s
/// [`Display`](fmt::Display) prints them and [`CostLine::find`] reads them.
const STEPS: &str = " steps within their charge and linear bound, closest ";
const OF: &str = " of ";
const CHARGED: &str = " bytes charged and ";
const ALLOWED: &str = " bytes allowed";

/// The decimal number at the start of `text`, written as `Display` writes
/// a `usize` (no sign, no leading zero), and what follows it.
fn number(text: &str) -> Option<(usize, &str)> {
    let end = text
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(text.len());
    let (digits, rest) = text.split_at(end);
    if digits.len() > 1 && digits.starts_with('0') {
        return None;
    }
    Some((digits.parse().ok()?, rest))
}

impl CostLine {
    /// What every cost line starts with.
    pub(crate) const PREFIX: &'static str = "cost: ";

    /// The cost line in `line`, if it has one. It may start after other
    /// output on the same line, as when tests print side by side.
    pub(crate) fn find(line: &str) -> Option<Result<Self, Malformed<'_>>> {
        let start = line.find(Self::PREFIX)?;
        let text = &line[start..];
        Some(Self::parse(text).ok_or(Malformed(text)))
    }

    /// `text` as a cost line: the session, the steps, and how close each
    /// bound came, with the words [`Display`](fmt::Display) puts between
    /// them and nothing after.
    fn parse(text: &str) -> Option<Self> {
        let (session, rest) = text.strip_prefix(Self::PREFIX)?.rsplit_once(": ")?;
        let (steps, rest) = number(rest)?;
        let (charge, rest) = Closest::read(rest.strip_prefix(STEPS)?)?;
        let (linear, rest) = Closest::read(rest.strip_prefix(CHARGED)?)?;
        (rest == ALLOWED).then(|| Self {
            session: session.into(),
            steps,
            charge,
            linear,
        })
    }
}

impl fmt::Display for Closest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{OF}{}", self.used, self.allowed)
    }
}

impl fmt::Display for CostLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}{}: {}{STEPS}{}{CHARGED}{}{ALLOWED}",
            Self::PREFIX,
            self.session,
            self.steps,
            self.charge,
            self.linear,
        )
    }
}

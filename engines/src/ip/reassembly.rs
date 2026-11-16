use super::Error;
use fictionet_core::{SM, Source, Time};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Range {
    pub start: usize,
    pub end: usize,
}

pub(crate) fn overlaps(a: Range, b: Range) -> bool {
    a.start < b.end && b.start < a.end
}

/// Coverage is disjoint. A final fragment fixes the datagram's end.
#[derive(Clone, Copy)]
pub(crate) struct Coverage<const F: usize> {
    out: Option<Result<bool, Error>>,
    pub ranges: [Range; F],
    pub count: usize,
    pub received: usize,
    pub end: Option<usize>,
}

impl<const F: usize> Coverage<F> {
    pub const fn new() -> Self {
        Self {
            out: None,
            ranges: [Range { start: 0, end: 0 }; F],
            count: 0,
            received: 0,
            end: None,
        }
    }
}

impl<const F: usize> SM<(usize, usize, bool)> for Coverage<F> {
    fn step<I: Source<(usize, usize, bool)>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.out.is_some() {
            return None;
        }
        let (start, length, more) = inputs.next()?;
        self.out = Some((|| {
            let end = start.checked_add(length).ok_or(Error::Length)?;
            if length == 0 || end > 65535 || (more && !length.is_multiple_of(8)) {
                return Err(Error::Length);
            }
            let range = Range { start, end };
            let mut overlap = false;
            let mut length_error = false;
            let mut capacity_error = false;
            let mut at = 0;
            while at < self.count {
                match self.ranges.get(at) {
                    Some(&old) => {
                        if overlaps(old, range) {
                            overlap = true;
                        } else if !more && old.end > end {
                            length_error = true;
                        }
                    }
                    None => capacity_error = true,
                }
                at = at.saturating_add(1);
            }
            if let Some(final_end) = self.end
                && (end > final_end || (!more && end != final_end) || (more && end >= final_end))
            {
                length_error = true;
            }
            if overlap {
                return Err(Error::Overlap);
            }
            if length_error {
                return Err(Error::Length);
            }
            if capacity_error {
                return Err(Error::Capacity);
            }
            let received = self.received.checked_add(length).ok_or(Error::Length)?;
            let count = self.count.checked_add(1).ok_or(Error::Capacity)?;
            *self.ranges.get_mut(self.count).ok_or(Error::Capacity)? = range;
            self.received = received;
            self.count = count;
            if !more {
                self.end = Some(end);
            }
            Ok(self.end == Some(self.received))
        })());
        Some(now)
    }
}
impl<const F: usize> Source<Result<bool, Error>> for Coverage<F> {
    fn next(&mut self) -> Option<Result<bool, Error>> {
        self.out.take()
    }
}

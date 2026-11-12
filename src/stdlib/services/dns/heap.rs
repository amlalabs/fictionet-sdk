//! Heap layouts shared by DNS engines and the resolver cache.

use fictionet::stdlib::protocols::dns::op::Edns;
use fictionet::stdlib::protocols::dns::rr::Name;
use fictionet::stdlib::protocols::dns::rr::rdata::opt::{EdnsCode, EdnsOption};

/// The bytes and label ends hickory's `Name` keeps inline.
const INLINE_LABEL_BYTES: usize = 32;
const INLINE_LABEL_ENDS: usize = 24;

/// The heap `name` holds: its label bytes and its label ends, each when
/// there are more than it keeps inline.
pub(super) fn name(name: &Name) -> usize {
    let (labels, bytes) = name.iter().fold((0, 0), |(labels, bytes), label| {
        (labels + 1, bytes + label.len())
    });
    spilled(bytes, INLINE_LABEL_BYTES) + spilled(labels, INLINE_LABEL_ENDS)
}

/// `len` bytes, when that is more than fits inline in `inline`.
pub(super) fn spilled(len: usize, inline: usize) -> usize {
    if len > inline { len } else { 0 }
}

/// A parsed EDNS record's option vector and its payloads. NSID is read
/// into a vector with no spare room; unknown options expose their capacity.
/// The other options, algorithm bits and a client subnet, are inline.
pub(super) fn edns(edns: &Edns) -> usize {
    let options = &edns.options().options;
    options.capacity() * size_of::<(EdnsCode, EdnsOption)>()
        + options
            .iter()
            .map(|(_, option)| match option {
                EdnsOption::Unknown(_, data) => data.capacity(),
                EdnsOption::NSID(data) => data.as_ref().len(),
                _ => 0,
            })
            .sum::<usize>()
}

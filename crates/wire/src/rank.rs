//! The links with a packet on them, kept in the order in which their first
//! packets arrive: a binary min-heap of ports. Row `r` of that heap is the
//! field `port` of link `r`, so it takes no memory but that of the links.
//! Each link also knows the row its own port is in, so its time can change.

use crate::Link;

/// What a link keeps for the heap of ports.
#[derive(Clone, Copy)]
pub struct Rank {
    /// The port in the row of this link's number, if the heap reaches it.
    port: usize,
    /// The row that this link's own port is in.
    row: Option<usize>,
    /// When the first packet on this link arrives.
    time: Option<u128>,
}

impl Rank {
    /// Nothing on the link, and no port in its row.
    pub const NONE: Self = Self {
        port: 0,
        row: None,
        time: None,
    };
}

/// The port with the least time, and that time, in a heap of `len` rows.
pub const fn least<R>(links: &[Link<R>], len: usize) -> Option<(usize, u128)> {
    if len == 0 {
        return None;
    }
    let port = links[0].rank.port;
    let time = links[port].rank.time;
    match time {
        Some(time) => Some((port, time)),
        None => None,
    }
}

/// Gives `port` the time `time`, in place of any time it had. Gives the new
/// length of the heap.
pub const fn set<R>(links: &mut [Link<R>], len: usize, port: usize, time: u128) -> usize {
    links[port].rank.time = Some(time);
    let row = links[port].rank.row;
    let (row, len) = if let Some(row) = row {
        (row, len)
    } else {
        place(links, port, len);
        (len, len + 1)
    };
    let row = up(links, row);
    down(links, len, row);
    len
}

/// Takes away the time of `port`, if it has one. Gives the new length of the
/// heap.
pub const fn clear<R>(links: &mut [Link<R>], len: usize, port: usize) -> usize {
    let row = links[port].rank.row;
    let Some(row) = row else {
        return len;
    };
    links[port].rank.row = None;
    links[port].rank.time = None;
    let last = len - 1;
    if row == last {
        return last;
    }
    let moved = links[last].rank.port;
    place(links, moved, row);
    let row = up(links, row);
    down(links, last, row);
    last
}

/// Puts `port` in the row `row`.
const fn place<R>(links: &mut [Link<R>], port: usize, row: usize) {
    links[row].rank.port = port;
    links[port].rank.row = Some(row);
}

/// Moves the port in the row `at` toward row 0 while its time comes first,
/// and gives the row it ends in.
const fn up<R>(links: &mut [Link<R>], at: usize) -> usize {
    let mut at = at;
    while at > 0 {
        let parent = (at - 1) / 2;
        if !sooner(links, at, parent) {
            return at;
        }
        exchange(links, at, parent);
        at = parent;
    }
    at
}

/// Moves the port in the row `at` away from row 0 while a child's time comes
/// first.
#[allow(
    clippy::collapsible_if,
    reason = "`&&` makes Charon copy the rest of the loop for each operand"
)]
const fn down<R>(links: &mut [Link<R>], len: usize, at: usize) {
    let mut at = at;
    // `2 * at + 1 < len`, written so it cannot overflow.
    while at < len / 2 {
        let left = 2 * at + 1;
        let mut child = left;
        if left + 1 < len {
            if sooner(links, left + 1, left) {
                child = left + 1;
            }
        }
        if !sooner(links, child, at) {
            return;
        }
        exchange(links, at, child);
        at = child;
    }
}

/// Whether the time of the port in row `a` comes before that in row `b`.
const fn sooner<R>(links: &[Link<R>], a: usize, b: usize) -> bool {
    let first = links[links[a].rank.port].rank.time;
    let second = links[links[b].rank.port].rank.time;
    match (first, second) {
        (Some(first), Some(second)) => first < second,
        (Some(_), None) => true,
        (None, _) => false,
    }
}

/// Exchanges the ports in rows `a` and `b`.
const fn exchange<R>(links: &mut [Link<R>], a: usize, b: usize) {
    let first = links[a].rank.port;
    let second = links[b].rank.port;
    place(links, second, a);
    place(links, first, b);
}

//! What an Echo program on Linux sends back when urgent octets came to it.
//!
//! With `SO_OOBINLINE` off (the default), Linux's `tcp_recvmsg` leaves the
//! octet at `urg_seq` out of what a read gives (`urg_hole`), so the program
//! has nothing to send back in its place. That the octet was left out is
//! `urgent-octets-lost`'s to say (RFC 9293 3.8.5); the echo is right.

use std::collections::{BTreeMap, BTreeSet};

use fictionet_difftest_guest::mismatch;

use super::edge::tcp_at;
use super::plan::{Conn, Scenario};
use super::world::{Outcome, subject_send_seed};
use crate::app::Mode;
use crate::link::Direction;
use crate::wire::{self, Packet, Transport, flag};

/// An echo that is the stream but for urgent octets.
pub(super) struct Echo {
    /// The first octet sent back that is not the stream's of that number.
    pub differs: Option<u64>,
    /// How many octets it sent back.
    sent: u64,
    /// How many of the stream those account for.
    read: u64,
    /// The urgent octets that came to it, by their place in the stream.
    urgent: BTreeSet<u64>,
}

impl Echo {
    /// How many octets it has to send back of the `taken` first ones.
    pub fn owed(&self, taken: u64) -> u64 {
        let left = (self.read..taken).filter(|at| !self.urgent.contains(at));
        self.sent + left.count() as u64
    }
}

/// The octets the peer of `c` sent, and the urgent octets that
/// came to it, by their places in the two streams. None if it sent two
/// different octets at one place.
fn octets(out: &Outcome, c: &Conn) -> Option<(BTreeMap<u64, u8>, BTreeSet<u64>)> {
    let mut starts = [None; 2];
    let mut back = BTreeMap::new();
    let mut urgent = BTreeSet::new();
    for e in &out.events {
        let Some(Packet::Ip(ip)) = wire::parse(&e.frame).map(|f| f.packet) else {
            continue;
        };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        let (way, ports) = match (e.direction, e.sent) {
            (Direction::Out, false) => (0, (c.subject_port, c.peer_port)),
            (Direction::In, true) => (1, (c.peer_port, c.subject_port)),
            _ => continue,
        };
        if (t.sport, t.dport) != ports || !t.checksum_ok {
            continue;
        }
        if t.has(flag::SYN) {
            starts[way] = Some(t.seq.wrapping_add(1));
        }
        let Some(start) = starts[way] else { continue };
        let place = |seq: u32| u64::from(seq.wrapping_sub(start));
        if way == 1 {
            for (at, octet) in (place(t.seq)..).zip(&t.payload) {
                if *back.entry(at).or_insert(*octet) != *octet {
                    return None;
                }
            }
        } else if t.has(flag::URG)
            && let Some((at, _)) = tcp_at(&e.frame)
        {
            // Linux takes the pointer to be one past the urgent octet
            // (`tcp_check_urg`).
            let pointer = u16::from_be_bytes([e.frame[at + 18], e.frame[at + 19]]);
            let octet = u32::from(pointer.saturating_sub(1));
            urgent.insert(place(t.seq.wrapping_add(octet)));
        }
    }
    Some((back, urgent))
}

/// What the Linux peer of connection `i` sent back, if its Echo program sent
/// the stream without some of the urgent octets in it, and otherwise
/// unchanged.
pub(super) fn without_urgent(s: &Scenario, out: &Outcome, i: usize) -> Option<Echo> {
    let c = &s.conns[i];
    if !out.real_time || !matches!(c.peer.mode, Mode::Echo) {
        return None;
    }
    let (back, urgent) = octets(out, c)?;
    let seed = subject_send_seed(c, true);
    let is = |at: u64, octet: u8| mismatch(seed, at, &[octet]).is_none();
    // How many urgent octets may be missing so far: more than one number
    // fits while the octets beside them are equal.
    let mut missing = BTreeSet::from([0]);
    let mut differs = None;
    for (n, (&at, &octet)) in (0..).zip(&back) {
        if at != n {
            return None;
        }
        let mut fits = BTreeSet::new();
        for &gone in &missing {
            for gone in gone.. {
                if is(at + gone, octet) {
                    fits.insert(gone);
                }
                if !urgent.contains(&(at + gone)) {
                    break;
                }
            }
        }
        missing = fits;
        if differs.is_none() && !is(at, octet) {
            differs = Some(at);
        }
    }
    let sent = back.len() as u64;
    Some(Echo {
        differs,
        sent,
        read: sent + *missing.last()?,
        urgent,
    })
}

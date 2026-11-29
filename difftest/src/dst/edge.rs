//! Round 11: the middlebox next to each stack.
//!
//! What no stack's API asks for, done to the frames a side sends before the
//! link logs them (so the monitor and the judge read the wire as the other
//! side sees it) and undone on the frames delivered to it: a tiny MSS
//! written into its SYNs, URG and the urgent pointer set on its data
//! segments, its sequence and timestamp spaces moved to wrap past 2^32, and
//! the drops and widened SACK blocks of a renege ([`super::plan::Extra`]).
//! Every rewrite keeps the checksum right by RFC 1624's incremental update,
//! so it works on the first fragment of a packet too.

use super::frames;
use super::plan::{Renege, Scenario, Urgent, UrgentPointer, Wrap};
use crate::link::Direction;
use crate::wire::flag;

/// What the middlebox did on one connection, for the judge.
#[derive(Debug, Clone, Default)]
pub struct EdgeLog {
    /// SYNs whose MSS option was rewritten.
    pub mss_written: u32,
    /// Data segments marked urgent, per sender (`[Out, In]`).
    pub urgent_marks: [u32; 2],
    /// The offsets added to each sender's sequence numbers and `TSval`s
    /// (`[Out, In]`), once learned from its first SYN and `TSopt`.
    pub shift: [(Option<u32>, Option<u32>); 2],
    /// The renege: the two segments dropped (start, end), and when a SACK
    /// block was first widened over the second.
    pub renege_dropped: Vec<(u32, u32)>,
    /// How many of the receiver's ACKs had a block widened.
    pub renege_widened: u32,
    /// When the first was.
    pub renege_first_at: Option<i64>,
    /// The SYN sent to the side in TIME-WAIT: (when, its sequence number,
    /// whether its `TSopt` was newer, the stack under test's state then).
    pub time_wait_syn: Option<(i64, u32, bool, crate::stack::TcpState)>,
    /// The SYNs sent to the listener from other ports: (when, source
    /// port, sequence number).
    pub flood: Vec<(i64, u16, u32)>,
}

#[derive(Debug, Default)]
struct RenegeState {
    max_end: Option<u32>,
    count: u32,
    block: Option<(u32, u32)>,
    done: bool,
}

#[derive(Debug)]
struct ConnEdge {
    subject_port: u16,
    peer_port: u16,
    mss: Option<(Direction, u16)>,
    urgent: [Option<Urgent>; 2],
    wrap: [Option<Wrap>; 2],
    renege: Option<Renege>,
    sack_offered: [bool; 2],
    urgent_max_end: [Option<u32>; 2],
    urgent_count: [u32; 2],
    renege_state: RenegeState,
    log: EdgeLog,
}

/// The middlebox of one run.
#[derive(Debug)]
pub struct Edge {
    conns: Vec<ConnEdge>,
}

const fn index(d: Direction) -> usize {
    match d {
        Direction::Out => 0,
        Direction::In => 1,
    }
}

const fn other(d: Direction) -> Direction {
    match d {
        Direction::Out => Direction::In,
        Direction::In => Direction::Out,
    }
}

const fn after(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) > 0
}

/// Writes `new` over `buf[at..]` and keeps the one's complement checksum
/// at `buf[check..check + 2]` right (RFC 1624 equation 3); 16-bit words
/// are counted from `base`.
pub fn patch(buf: &mut [u8], base: usize, check: usize, at: usize, new: &[u8]) {
    let mut acc = u32::from(!u16::from_be_bytes([buf[check], buf[check + 1]]));
    for (k, &b) in new.iter().enumerate() {
        let pos = at + k;
        let old = buf[pos];
        if old == b {
            continue;
        }
        let shift = if (pos - base).is_multiple_of(2) { 8 } else { 0 };
        acc += (!(u32::from(old) << shift)) & 0xffff;
        acc += u32::from(b) << shift;
        buf[pos] = b;
    }
    while acc > 0xffff {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    let c = !(acc as u16);
    buf[check..check + 2].copy_from_slice(&c.to_be_bytes());
}

/// The TCP header of an IP packet in `frame`: its offset, the payload
/// length, and whether it is a fragment that carries no TCP header.
fn tcp_at(frame: &[u8]) -> Option<(usize, usize)> {
    let p = frames::ip_of(frame);
    let v = frames::view(p)?;
    if v.protocol != 6 {
        return None;
    }
    let (ip_len, offset) = if v.src.is_ipv4() {
        let flags = u16::from_be_bytes([p[6], p[7]]);
        (
            usize::from(u16::from_be_bytes([p[2], p[3]])),
            flags & 0x1fff,
        )
    } else {
        (40 + usize::from(u16::from_be_bytes([p[4], p[5]])), 0)
    };
    if offset != 0 {
        return None;
    }
    let t = frames::ETH + v.header;
    if frame.len() < t + 20 {
        return None;
    }
    let doff = usize::from(frame[t + 12] >> 4) * 4;
    let more = v.fragment;
    let payload = if more {
        // A first fragment: the payload length is not all here; only
        // whether there is any matters.
        1
    } else {
        (frames::ETH + ip_len).saturating_sub(t + doff)
    };
    Some((t, payload))
}

/// The options of the TCP header at `t`: (kind, offset of the option).
fn options(frame: &[u8], t: usize) -> Vec<(u8, usize)> {
    let doff = usize::from(frame[t + 12] >> 4) * 4;
    let end = (t + doff).min(frame.len());
    let mut out = Vec::new();
    let mut i = t + 20;
    while i < end {
        match frame[i] {
            0 => break,
            1 => i += 1,
            kind => {
                let Some(&len) = frame.get(i + 1) else { break };
                let len = usize::from(len);
                if len < 2 || i + len > end {
                    break;
                }
                out.push((kind, i));
                i += len;
            }
        }
    }
    out
}

const fn get32(frame: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([frame[at], frame[at + 1], frame[at + 2], frame[at + 3]])
}

fn add32(frame: &mut [u8], t: usize, at: usize, by: u32) {
    let v = get32(frame, at).wrapping_add(by);
    patch(frame, t, t + 16, at, &v.to_be_bytes());
}

impl Edge {
    /// The middlebox of `s`.
    #[must_use]
    pub fn new(s: &Scenario) -> Self {
        Self {
            conns: s
                .conns
                .iter()
                .map(|c| ConnEdge {
                    subject_port: c.subject_port,
                    peer_port: c.peer_port,
                    mss: c.extra.mss,
                    urgent: c.extra.urgent,
                    wrap: c.extra.wrap,
                    renege: c.extra.renege,
                    sack_offered: [false; 2],
                    urgent_max_end: [None; 2],
                    urgent_count: [0; 2],
                    renege_state: RenegeState::default(),
                    log: EdgeLog::default(),
                })
                .collect(),
        }
    }

    /// The logs, per connection.
    #[must_use]
    pub fn logs(self) -> Vec<EdgeLog> {
        self.conns.into_iter().map(|c| c.log).collect()
    }

    /// The log of connection `i`.
    pub fn log_mut(&mut self, i: usize) -> &mut EdgeLog {
        &mut self.conns[i].log
    }

    /// The connection a segment from `sport` to `dport` going `d` is on.
    fn find(&self, d: Direction, sport: u16, dport: u16) -> Option<usize> {
        self.conns.iter().position(|c| {
            if d == Direction::Out {
                (c.subject_port, c.peer_port) == (sport, dport)
            } else {
                (c.peer_port, c.subject_port) == (sport, dport)
            }
        })
    }

    /// A frame a side sends going `d`, at `now`: rewritten in place; gives
    /// whether the middlebox drops it.
    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "each rewrite in its order"
    )]
    pub fn outbound(&mut self, d: Direction, now: i64, frame: &mut [u8]) -> bool {
        let Some((t, payload)) = tcp_at(frame) else {
            return false;
        };
        let sport = u16::from_be_bytes([frame[t], frame[t + 1]]);
        let dport = u16::from_be_bytes([frame[t + 2], frame[t + 3]]);
        let Some(k) = self.find(d, sport, dport) else {
            return false;
        };
        let c = &mut self.conns[k];
        let si = index(d);
        let flags = frame[t + 13];
        let syn = flags & flag::SYN != 0;
        let opts = options(frame, t);
        if syn {
            c.sack_offered[si] = opts.iter().any(|(kind, _)| *kind == 4);
            if let Some((way, mss)) = c.mss
                && way == d
                && let Some((_, at)) = opts
                    .iter()
                    .find(|(kind, at)| *kind == 2 && frame[at + 1] == 4)
            {
                patch(frame, t, t + 16, at + 2, &mss.to_be_bytes());
                c.log.mss_written += 1;
            }
        }
        // The move of the sender's spaces.
        if let Some(w) = c.wrap[si] {
            let seq = get32(frame, t + 4);
            if syn
                && c.log.shift[si].0.is_none()
                && let Some(before) = w.seq_before
            {
                c.log.shift[si].0 = Some(0u32.wrapping_sub(before).wrapping_sub(seq));
            }
            if let Some(off) = c.log.shift[si].0 {
                add32(frame, t, t + 4, off);
            }
            if let Some((_, at)) = opts
                .iter()
                .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
            {
                let tsval = get32(frame, at + 2);
                if c.log.shift[si].1.is_none()
                    && let Some(before) = w.ts_before
                {
                    c.log.shift[si].1 = Some(0u32.wrapping_sub(before).wrapping_sub(tsval));
                }
                if let Some(off) = c.log.shift[si].1 {
                    add32(frame, t, at + 2, off);
                }
            }
        }
        let seq = get32(frame, t + 4);
        let end = seq.wrapping_add(payload as u32);
        // Urgent data.
        if let Some(u) = c.urgent[si]
            && payload > 0
            && !syn
            && c.urgent_max_end[si].is_none_or(|m| after(end, m))
        {
            c.urgent_max_end[si] = Some(end);
            c.urgent_count[si] += 1;
            if (c.urgent_count[si] - 1).is_multiple_of(u32::from(u.every.max(1))) {
                let len = payload.min(65_535) as u16;
                let pointer = match u.pointer {
                    UrgentPointer::End => len,
                    UrgentPointer::Inside(k) => 1 + k % len.max(1),
                    UrgentPointer::Beyond(k) => len.saturating_add(k),
                };
                let flags = frame[t + 13] | flag::URG;
                patch(frame, t, t + 16, t + 13, &[flags]);
                patch(frame, t, t + 16, t + 18, &pointer.to_be_bytes());
                c.log.urgent_marks[si] += 1;
            }
        }
        // The renege.
        if let Some(rg) = c.renege
            && c.sack_offered == [true, true]
        {
            let st = &mut c.renege_state;
            if d == rg.toward && payload > 0 && !syn {
                if st.max_end.is_none_or(|m| after(end, m)) {
                    st.max_end = Some(end);
                    st.count += 1;
                    let nth = u32::from(rg.nth);
                    if st.count == nth || st.count == nth + 1 {
                        if st.count == nth + 1 {
                            st.block = Some((seq, end));
                        }
                        c.log.renege_dropped.push((seq, end));
                        return true;
                    }
                }
            } else if d == other(rg.toward)
                && flags & flag::ACK != 0
                && let Some((a, b)) = st.block
                && !st.done
            {
                let ack = get32(frame, t + 8);
                if after(a, ack) {
                    if let Some((_, at)) = opts.iter().find(|(kind, _)| *kind == 5) {
                        let n = (usize::from(frame[at + 1]) - 2) / 8;
                        for j in 0..n {
                            let left = at + 2 + 8 * j;
                            if get32(frame, left) == b {
                                patch(frame, t, t + 16, left, &a.to_be_bytes());
                                c.log.renege_widened += 1;
                                c.log.renege_first_at.get_or_insert(now);
                                break;
                            }
                        }
                    }
                } else {
                    st.done = true;
                }
            }
        }
        false
    }

    /// A frame delivered going `d` (to the side that sends going the other
    /// way): the side's own spaces moved back.
    pub fn inbound(&self, d: Direction, frame: &mut [u8]) {
        let rx = index(other(d));
        if let Some((t, _)) = tcp_at(frame) {
            let sport = u16::from_be_bytes([frame[t], frame[t + 1]]);
            let dport = u16::from_be_bytes([frame[t + 2], frame[t + 3]]);
            let Some(k) = self.find(d, sport, dport) else {
                return;
            };
            let (seq_off, ts_off) = self.conns[k].log.shift[rx];
            if frame[t + 13] & flag::ACK == 0 {
                return;
            }
            let opts = options(frame, t);
            if let Some(off) = seq_off {
                let back = 0u32.wrapping_sub(off);
                add32(frame, t, t + 8, back);
                if let Some((_, at)) = opts.iter().find(|(kind, _)| *kind == 5) {
                    let n = (usize::from(frame[at + 1]).saturating_sub(2)) / 8;
                    for j in 0..2 * n {
                        add32(frame, t, at + 2 + 4 * j, back);
                    }
                }
            }
            if let Some(off) = ts_off
                && let Some((_, at)) = opts
                    .iter()
                    .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
            {
                add32(frame, t, at + 6, 0u32.wrapping_sub(off));
            }
            return;
        }
        // An ICMP error quoting a segment the side sent.
        let p = frames::ip_of(frame);
        let Some(v) = frames::view(p) else { return };
        let icmp_proto = if v.src.is_ipv4() { 1 } else { 58 };
        if v.protocol != icmp_proto || v.fragment {
            return;
        }
        let icmp = frames::ETH + v.header;
        let quoted = icmp + 8;
        let Some(qv) = frame.get(quoted..).and_then(frames::view) else {
            return;
        };
        if qv.protocol != 6 {
            return;
        }
        let qt = quoted + qv.header;
        if frame.len() < qt + 8 {
            return;
        }
        let sport = u16::from_be_bytes([frame[qt], frame[qt + 1]]);
        let dport = u16::from_be_bytes([frame[qt + 2], frame[qt + 3]]);
        let Some(k) = self.find(other(d), sport, dport) else {
            return;
        };
        if let Some(off) = self.conns[k].log.shift[rx].0 {
            let v = get32(frame, qt + 4).wrapping_sub(off);
            patch(frame, icmp, icmp + 2, qt + 4, &v.to_be_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_patch_keeps_the_checksum_right_at_any_offset() {
        let src = "10.0.0.1".parse().unwrap();
        let dst = "10.0.0.2".parse().unwrap();
        let seg = frames::Seg {
            sport: 1,
            dport: 2,
            seq: 0xffff_fff0,
            ack: 7,
            flags: flag::ACK,
            window: 100,
            payload: vec![1, 2, 3],
            ..frames::Seg::default()
        };
        let mut t = frames::tcp(src, dst, &seg);
        for (at, new) in [(4, vec![9, 8, 7, 6]), (13, vec![0x30]), (19, vec![5, 6])] {
            patch(&mut t, 0, 16, at, &new);
            let mut ok = crate::wire::sum(crate::wire::pseudo(src, dst, 6, t.len()), &t);
            while ok > 0xffff {
                ok = (ok & 0xffff) + (ok >> 16);
            }
            assert_eq!(ok, 0xffff, "after patching at {at}");
        }
    }
}

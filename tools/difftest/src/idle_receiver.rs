//! A connection on which nothing comes for longer than its timestamps can count.
//!
//! The harness sends ten octets, nothing for 25 days, and ten octets more. By its
//! clock of 1 ms the second timestamp is more than 2^31 after the first, so it
//! looks older. RFC 7323 5.5: "If TS.Recent is found to be invalid, then the
//! segment is accepted, regardless of the failure of the timestamp check, and rule
//! R3 updates TS.Recent with the `TSval` from the new segment." So the octets are
//! acknowledged, and the ACK echoes the new timestamp. `snd-idle-25-days-ts` has
//! the host send. The RFC has no MUST here ("We therefore require"), so what is
//! missing after the idle time is a note, and fails only Fictionet, whose own
//! rules ask for it (`InvalidateOk`). Before it, the ACK and its echo have a MUST:
//! the delay of an ACK "MUST be less than 0.5 seconds (MUST-40)" (RFC 9293
//! 3.8.6.3), and "the sender MUST echo a recently received `TSval`" (RFC 7323 3.2).
//! Linux isn't asked: its clock is the real one.

use crate::left_out::left_out;
use crate::probe::{Ctx, Role, SimTarget, Target, cell, frame_of};
use crate::scenarios::peer_host;
use crate::suite::{Cell, Options, Pairing};
use crate::wire::{Tcp, flag};

const NAME: &str = "rcv-idle-25-days-ts";
const ROLE: Role = Role::ConnectTimestamps;
const IDLE_MS: u32 = 25 * 24 * 3600 * 1000;
/// How long an answer may take: an ACK is delayed by less than 500 ms (RFC 9293
/// 3.8.6.3), and the host may have to ask for an Ethernet address again.
const WAIT_MS: u64 = 2000;

struct Talk<'a> {
    target: &'a mut dyn Target,
    c: Ctx,
}

impl Talk<'_> {
    fn answer(&mut self, right: impl Fn(&Tcp) -> bool) -> Option<Tcp> {
        let got = self.target.collect(self.c.ours, WAIT_MS);
        got.into_iter().find(right)
    }

    /// `len` octets at the time `tsval`, which the host must acknowledge with an
    /// echo of it.
    fn octets(&mut self, len: usize, tsval: u32, when: &str) -> Result<(), String> {
        let c = &self.c;
        let mut segment = c.data(len);
        let empty = c.seg_ts(flag::ACK, c.snd_nxt, c.rcv_nxt, tsval, c.their_tsval);
        segment.options = empty.options;
        self.target.send(frame_of(&segment));
        self.c.snd_nxt = self.c.snd_nxt.wrapping_add(len as u32);
        let next = self.c.snd_nxt;
        let ack = self
            .answer(|t| t.ack == next)
            .ok_or_else(|| format!("no ACK of the octets {when}"))?;
        match ack.options.timestamps {
            Some((_, echo)) if echo == tsval => Ok(()),
            other => Err(format!(
                "timestamps {other:?} {when}, not an echo of {tsval}"
            )),
        }
    }
}

/// What the host did not do after the idle time, or what was wrong before it.
fn run(t: &mut Talk<'_>) -> Result<Option<String>, String> {
    const START: u32 = 1000;
    let syn = t.answer(|t| t.has(flag::SYN)).ok_or("no SYN")?;
    t.c.rcv_nxt = syn.seq.wrapping_add(1);
    t.c.their_tsval = syn.options.timestamps.ok_or("no timestamps")?.0;
    let c = &t.c;
    let open = flag::SYN | flag::ACK;
    let open = c.seg_ts(open, c.snd_nxt, c.rcv_nxt, START, c.their_tsval);
    t.target.send(frame_of(&open));
    t.c.snd_nxt = t.c.snd_nxt.wrapping_add(1);
    t.octets(10, START + 1, "before the idle time")?;
    let _ = t.target.frames(IDLE_MS.into());
    let after = t
        .octets(10, START + IDLE_MS, "after 25 idle days")
        .and_then(|()| t.octets(10, START + IDLE_MS + 1, "that follow them"));
    Ok(after.err())
}

/// The case on a stack in this process.
pub fn run_sim(pairing: Pairing, options: &Options) -> Option<Cell> {
    let ports = (24_230, 44_230);
    let only = options.only.as_ref();
    only.is_none_or(|o| NAME.contains(o.as_str())).then(|| {
        let config = peer_host(options.seed + 820);
        let stack = pairing.subject().make(&config, &options.turns);
        let mut target = SimTarget::new(stack, ROLE, ports.0, ports.1);
        let c = Ctx {
            ours: ports.1,
            theirs: ports.0,
            snd_nxt: 1_000_000,
            ..Ctx::default()
        };
        let target: &mut dyn Target = &mut target;
        let got = run(&mut Talk { target, c });
        let events = target.take_events();
        let (wrong, note) = got.map_or_else(|e| (Some(e), None), |note| (None, note));
        let (mut problems, violations) = left_out(pairing, note);
        problems.extend(wrong);
        Cell {
            violations,
            ..cell(NAME, pairing, Vec::new(), problems, events, options)
        }
    })
}

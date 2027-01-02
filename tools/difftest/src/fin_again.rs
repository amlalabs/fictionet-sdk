//! A FIN goes again until a right segment acknowledges it.
//!
//! In one case the harness answers with segments whose checksum is wrong, first
//! for the SYN,ACK and then for the FIN. RFC 9293 3.1: "The TCP checksum is never
//! optional. The sender MUST generate it (MUST-2) and the receiver MUST check it
//! (MUST-3)." So the connection is not open after the first, and the FIN is not
//! acknowledged by the second.
//!
//! In the other two SYNs cross and the program closes before its own is
//! acknowledged. RFC 9293 3.10.4, SYN-RECEIVED: "If no SENDs have been issued and
//! there is no pending data to send, then form a FIN segment and send it, and
//! enter FIN-WAIT-1 state; otherwise, queue for processing after entering
//! ESTABLISHED state." The FIN is lost, and an ACK of the SYN alone comes. RFC
//! 6298 5.3: "When an ACK is received that acknowledges new data, restart the
//! retransmission timer". Linux isn't asked: its guest's program closes only once
//! it is connected.

use crate::probe::{Ctx, LinuxTarget, Role, SimTarget, Target, cell, frame_of, start_linux};
use crate::scenarios::peer_host;
use crate::suite::{Cell, Options, Pairing};
use crate::vm::Vm;
use crate::wire::{Segment, Tcp, flag};

/// How long the harness waits for what must come: the first RTO SHOULD be 1 s
/// (RFC 6298 2.1), and the one after the SYN,ACK's may have doubled.
const WAIT_MS: u64 = 4000;
/// How long it looks for what must not come, less than an RTO.
const QUIET_MS: u64 = 100;
const STEP_MS: u64 = 10;

const ACK: u8 = flag::ACK;

struct Case {
    name: &'static str,
    role: Role,
    run: fn(&mut Talk<'_>) -> Result<(), String>,
}

const CASES: [Case; 2] = [
    Case {
        name: "fin-acked-with-wrong-checksum",
        role: Role::ListenCloseFirst,
        run: damaged,
    },
    Case {
        name: "fin-before-syn-is-acked",
        role: Role::ConnectCloseFirst,
        run: early,
    },
];

/// The harness's end of the connection.
struct Talk<'a> {
    target: &'a mut dyn Target,
    c: Ctx,
}

impl Talk<'_> {
    fn send(&mut self, segment: &Segment) {
        self.target.send(frame_of(segment));
    }

    /// An ACK of `ack`, with a right checksum or a wrong one.
    fn ack(&mut self, ack: u32, bad_checksum: bool) {
        let segment = self.c.seg(ACK, self.c.snd_nxt, ack, 0);
        self.send(&Segment {
            bad_checksum,
            ..segment
        });
    }

    /// The next segment with `flags` in the next `ms`.
    fn next(&mut self, flags: u8, ms: u64) -> Option<Tcp> {
        (0..ms / STEP_MS).find_map(|_| {
            let mut got = self.target.collect(self.c.ours, STEP_MS).into_iter();
            got.find(|t| t.has(flags))
        })
    }

    fn must(&mut self, flags: u8, what: &str) -> Result<Tcp, String> {
        self.next(flags, WAIT_MS)
            .ok_or_else(|| format!("no {what}"))
    }

    fn must_not(&mut self, flags: u8, what: &str) -> Result<(), String> {
        let got = self.next(flags, QUIET_MS);
        got.map_or(Ok(()), |_| Err(what.into()))
    }

    /// The FIN is acknowledged, and does not come again.
    fn end(&mut self, fin: &Tcp) -> Result<(), String> {
        self.ack(fin.seq.wrapping_add(1), false);
        let again = self.next(flag::FIN, WAIT_MS);
        again.map_or(Ok(()), |_| Err("the FIN came after its ACK".into()))
    }
}

fn damaged(t: &mut Talk<'_>) -> Result<(), String> {
    let syn = t.c.seg(flag::SYN, t.c.snd_nxt, 0, 0);
    t.send(&syn);
    t.c.snd_nxt = t.c.snd_nxt.wrapping_add(1);
    let open = t.must(flag::SYN, "SYN,ACK")?;
    let first = open.seq.wrapping_add(1);
    t.ack(first, true);
    t.must_not(flag::FIN, "a wrong checksum opened the connection")?;
    t.ack(first, false);
    let fin = t.must(flag::FIN, "FIN")?;
    t.ack(first.wrapping_add(1), true);
    t.must(flag::FIN, "FIN after an ACK of it with a wrong checksum")?;
    t.end(&fin)
}

fn early(t: &mut Talk<'_>) -> Result<(), String> {
    let first = t.must(flag::SYN, "SYN")?.seq.wrapping_add(1);
    let syn = t.c.seg(flag::SYN, t.c.snd_nxt, 0, 0);
    t.send(&syn);
    t.c.snd_nxt = t.c.snd_nxt.wrapping_add(1);
    let fin = t.must(flag::FIN, "FIN before the SYN's ACK")?;
    if fin.seq != first {
        return Err(format!("the FIN is at {}, not {first}", fin.seq));
    }
    t.ack(first, false);
    t.must(flag::FIN, "FIN again after the SYN's ACK")?;
    t.end(&fin)
}

fn row(
    case: &Case,
    pairing: Pairing,
    target: &mut dyn Target,
    ports: (u16, u16),
    options: &Options,
) -> Cell {
    let c = Ctx {
        ours: ports.1,
        theirs: ports.0,
        snd_nxt: 1_000_000,
        ..Ctx::default()
    };
    let got = (case.run)(&mut Talk { target, c });
    let problems = got.err().into_iter().collect();
    let events = target.take_events();
    cell(case.name, pairing, Vec::new(), problems, events, options)
}

fn wanted(options: &Options) -> impl Iterator<Item = (u16, &'static Case)> + '_ {
    let only = options.only.as_ref();
    let is_wanted = move |c: &Case| only.is_none_or(|o| c.name.contains(o.as_str()));
    (0..).zip(&CASES).filter(move |(_, c)| is_wanted(c))
}

/// The cases on a stack in this process.
pub fn run_sim(pairing: Pairing, options: &Options) -> Vec<Cell> {
    wanted(options)
        .map(|(index, case)| {
            let ports = (24_210 + index, 44_210 + index);
            let config = peer_host(options.seed + 810);
            let stack = pairing.subject().make(&config, &options.turns);
            let mut target = SimTarget::new(stack, case.role, ports.0, ports.1);
            row(case, pairing, &mut target, ports, options)
        })
        .collect()
}

/// The cases on Linux in the guest `vm`.
pub fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    wanted(options)
        .filter(|(_, case)| case.role != Role::ConnectCloseFirst)
        .map(|(index, case)| {
            let ports = (24_220 + index, 44_220 + index);
            vm.flush_frames();
            start_linux(vm, case.role, ports.0, ports.1);
            row(
                case,
                Pairing::Linux,
                &mut LinuxTarget::new(vm),
                ports,
                options,
            )
        })
        .collect()
}

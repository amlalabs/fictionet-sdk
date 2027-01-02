//! A FIN goes again until a right segment acknowledges it.
//!
//! In one case the harness answers with segments whose checksum is wrong, first
//! for the SYN,ACK and then for a FIN that has already come twice. RFC 9293 3.1:
//! "The TCP checksum is never optional. The sender MUST generate it (MUST-2) and
//! the receiver MUST check it (MUST-3)." So the connection is not open after the first, and the FIN is not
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
//!
//! In the last a router refuses the packet with the end of the text and the FIN
//! (RFC 1191 4), and yet an ACK of the text comes: a copy of it took another way.
//! The FIN alone is then outstanding. RFC 6298 5.4: "Retransmit the earliest
//! segment that has not been acknowledged by the TCP receiver." It may carry text:
//! RFC 1191 6.4 lets the host send the packet again at once, before it reads the
//! ACK. So only its place is judged, right after the text.
//!
//! No sentence with MUST asks for a FIN again. So a FIN that stays away is a note,
//! and fails only Fictionet, whose own rules ask for it (`RetransmittedOnExpiry`,
//! `RetransmittedInRun`). So is one that is late: one that goes again (`TcpLate.again`), or
//! the first of an open connection with nothing in flight (`MaySend.fin`). A first FIN
//! that is late while the SYN is not acknowledged, or a FIN after its ACK, is a note on
//! every stack: no rule of Fictionet's forbids it either.

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

use crate::dst::frames::{self, Ip4};
use crate::left_out::{left_out, note};
use crate::probe::{
    Ctx, HARNESS_IP, LinuxTarget, Role, SimTarget, Target, cell, frame_of, start_linux, tcp_to,
};
use crate::scenarios::{SUBJECT_MAC, peer_host};
use crate::suite::{Cell, Options, Pairing};
use crate::vm::Vm;
use crate::wire::{Segment, Tcp, flag};

/// How long the harness waits for what must come: the first RTO SHOULD be 1 s
/// (RFC 6298 2.1), and the one after the SYN,ACK's may have doubled.
const WAIT_MS: u64 = 4000;
/// How long it looks on for a FIN before it says that none comes: twice the
/// least upper bound an RTO may have (RFC 6298 2.5).
const NEVER_MS: u64 = 120_000;
/// How long it looks for what must not come, less than an RTO.
const QUIET_MS: u64 = 100;
const STEP_MS: u64 = 10;

const ACK: u8 = flag::ACK;

/// Why a case ends early.
enum End {
    /// The host did what an RFC forbids with MUST, or didn't open.
    Wrong(String),
    /// It left out or did late what an RFC asks without a MUST, and Fictionet's rules
    /// ask.
    Note(String),
    /// It did what neither an RFC nor Fictionet's rules forbid, but no host needs.
    Seen(String),
}

type Done = Result<(), End>;

struct Case {
    name: &'static str,
    role: Role,
    run: fn(&mut Talk<'_>) -> Done,
}

/// The text of the case with a router.
const OCTETS: u32 = 1000;
/// The path that the router names.
const NARROW: u32 = 600;

const CASES: [Case; 3] = [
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
    Case {
        name: "fin-refused-by-a-router",
        role: Role::ListenSendReopen {
            octets: OCTETS as usize,
        },
        run: refused,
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

    /// The SYN,ACK or the SYN, without which there is no case.
    fn opens(&mut self) -> Result<Tcp, End> {
        let got = self.next(flag::SYN, WAIT_MS);
        got.ok_or_else(|| End::Wrong("no SYN".into()))
    }

    /// The FIN; `late` is what it is when it takes longer than it should.
    fn fin(&mut self, when: &str, late: fn(String) -> End) -> Result<Tcp, End> {
        if let Some(fin) = self.next(flag::FIN, WAIT_MS) {
            return Ok(fin);
        }
        Err(match self.next(flag::FIN, NEVER_MS) {
            Some(_) => late(format!("the FIN {when} took more than {WAIT_MS} ms")),
            None => End::Note(format!("no FIN {when}: the connection never closes")),
        })
    }

    /// The FIN is acknowledged, and does not come again.
    fn end(&mut self, fin: &Tcp) -> Done {
        self.ack(fin.seq.wrapping_add(fin.len()), false);
        let again = self.next(flag::FIN, WAIT_MS);
        again.map_or(Ok(()), |_| {
            Err(End::Seen("the FIN came after its ACK".into()))
        })
    }
}

/// The FIN takes the number `at`, after the SYN or the text in its segment.
fn is_at(fin: &Tcp, at: u32) -> Done {
    let place = fin.seq.wrapping_add(fin.len()).wrapping_sub(1);
    if place == at {
        return Ok(());
    }
    Err(End::Wrong(format!("the FIN is at {place}, not {at}")))
}

fn damaged(t: &mut Talk<'_>) -> Done {
    let syn = t.c.seg(flag::SYN, t.c.snd_nxt, 0, 0);
    t.send(&syn);
    t.c.snd_nxt = t.c.snd_nxt.wrapping_add(1);
    let open = t.opens()?;
    let first = open.seq.wrapping_add(1);
    t.ack(first, true);
    if t.next(flag::FIN, QUIET_MS).is_some() {
        return Err(End::Wrong("a wrong checksum opened the connection".into()));
    }
    t.ack(first, false);
    t.fin("once it is open", End::Note)?;
    let fin = t.fin("again", End::Note)?;
    t.ack(first.wrapping_add(1), true);
    // The host may also have given up, which no answer of its own would tell.
    t.next(flag::FIN, NEVER_MS).ok_or_else(|| {
        End::Note("no FIN after an ACK of it with a wrong checksum: taken, or given up".into())
    })?;
    t.end(&fin)
}

fn early(t: &mut Talk<'_>) -> Done {
    let first = t.opens()?.seq.wrapping_add(1);
    let syn = t.c.seg(flag::SYN, t.c.snd_nxt, 0, 0);
    t.send(&syn);
    t.c.snd_nxt = t.c.snd_nxt.wrapping_add(1);
    let fin = t.fin("before the SYN's ACK", End::Seen)?;
    is_at(&fin, first)?;
    t.ack(first, false);
    is_at(&t.fin("again after the SYN's ACK", End::Note)?, first)?;
    t.end(&fin)
}

/// The router's word that `packet` was too long for the next link.
fn too_long(packet: &[u8]) -> Vec<u8> {
    let (src, dst) = (HARNESS_IP.into(), GUEST_V4.into());
    let message = frames::icmp(src, dst, (3, 4), NARROW, &packet[..28]);
    let packet = frames::ip_packet(src, dst, 1, &message, Ip4::default());
    frames::ethernet(SUBJECT_MAC, GUEST_MAC, &packet)
}

fn refused(t: &mut Talk<'_>) -> Done {
    let mut syn = t.c.seg(flag::SYN, t.c.snd_nxt, 0, 0);
    // An MSS of 1460, so the text and the FIN go in one packet.
    syn.options = vec![2, 4, 0x05, 0xb4];
    t.send(&syn);
    t.c.snd_nxt = t.c.snd_nxt.wrapping_add(1);
    let first = t.opens()?.seq.wrapping_add(1);
    t.ack(first, false);
    let ours = t.c.ours;
    let is_fin = |f: &Vec<u8>| tcp_to(f, ours).is_some_and(|s| s.has(flag::FIN));
    let last = (0..WAIT_MS / STEP_MS)
        .find_map(|_| t.target.frames(STEP_MS).into_iter().find(is_fin))
        .ok_or_else(|| End::Note("no FIN after the text: the connection never closes".into()))?;
    let at = first.wrapping_add(OCTETS);
    t.target.send(too_long(frames::ip_of(&last)));
    t.ack(at, false);
    let fin = t.fin("after the router's word", End::Note)?;
    is_at(&fin, at)?;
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
    let (problems, violations) = match got {
        Ok(()) => (Vec::new(), Vec::new()),
        Err(End::Wrong(what)) => (vec![what], Vec::new()),
        Err(End::Note(what)) => left_out(pairing, Some(what)),
        Err(End::Seen(what)) => (Vec::new(), vec![note(what)]),
    };
    let events = target.take_events();
    Cell {
        violations,
        ..cell(case.name, pairing, Vec::new(), problems, events, options)
    }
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

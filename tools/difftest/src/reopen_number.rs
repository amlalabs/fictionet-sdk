//! The sequence number of a connection that is opened again from TIME-WAIT.
//!
//! The program sends [`OCTETS`] octets faster than the clock that initial
//! sequence numbers follow (one in 4 µs, RFC 9293 3.4.1), and closes first. Then
//! the harness opens the same connection again with a number above its last.
//! RFC 9293 3.6.1: the host "MAY accept a new SYN from the remote TCP endpoint
//! to reopen the connection directly from TIME-WAIT state (MAY-2), if it: (1)
//! assigns its initial sequence number for the new connection to be larger than
//! the largest sequence number it used on the previous connection incarnation".

use crate::link::Direction;
use crate::monitor::Violation;
use crate::probe::{Ctx, LinuxTarget, Role, SimTarget, Target, cell, frame_of, start_linux};
use crate::scenarios::peer_host;
use crate::suite::{Cell, Options, Pairing};
use crate::vm::Vm;
use crate::wire::{Tcp, flag};

const NAME: &str = "time-wait-reopen-number";

/// What the program sends: the clock counts as many in 240 ms, and the harness
/// takes them in a few.
const OCTETS: usize = 60_000;

const ROLE: Role = Role::ListenSendReopen { octets: OCTETS };

/// Steps of 1 ms: how long an answer may take, on Linux in real time.
const PATIENCE: u32 = 500;

const fn is_after(a: u32, b: u32) -> bool {
    a != b && a.wrapping_sub(b) < 1 << 31
}

/// Sends a SYN and waits for its SYN,ACK.
fn open(target: &mut dyn Target, c: &Ctx) -> Option<Tcp> {
    target.send(frame_of(&c.seg(flag::SYN, c.snd_nxt, 0, 0)));
    (0..PATIENCE).find_map(|_| {
        let mut got = target.collect(c.ours, 1).into_iter();
        got.find(|t| t.has(flag::SYN | flag::ACK))
    })
}

/// Takes the stream, and ends it the same way. The sequence number of the
/// program's FIN, the largest it used.
fn take_stream(target: &mut dyn Target, c: &mut Ctx) -> Option<u32> {
    let last = c.rcv_nxt.wrapping_add(OCTETS as u32);
    target.send(frame_of(&c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)));
    for _ in 0..PATIENCE {
        for t in target.collect(c.ours, 1) {
            if t.seq == c.rcv_nxt {
                c.rcv_nxt = t.seq.wrapping_add(t.len());
                target.send(frame_of(&c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)));
            }
        }
        if c.rcv_nxt == last.wrapping_add(1) {
            target.send(frame_of(&c.seg(
                flag::ACK | flag::FIN,
                c.snd_nxt,
                c.rcv_nxt,
                0,
            )));
            c.snd_nxt = c.snd_nxt.wrapping_add(1);
            target.collect(c.ours, 1);
            return Some(last);
        }
    }
    None
}

/// Runs the case: what the host did, or what it did wrong.
fn run(target: &mut dyn Target, c: &mut Ctx) -> Result<String, String> {
    let first = open(target, c).ok_or("no SYN,ACK")?;
    c.rcv_nxt = first.seq.wrapping_add(1);
    c.snd_nxt = c.snd_nxt.wrapping_add(1);
    let last = take_stream(target, c).ok_or("the stream did not end")?;
    c.snd_nxt = c.snd_nxt.wrapping_add(50_000);
    let Some(again) = open(target, c) else {
        return Ok("does not open it again from TIME-WAIT".into());
    };
    let said = format!(
        "the new number is {} after the last one used",
        again.seq.wrapping_sub(last).cast_signed()
    );
    if is_after(again.seq, last) {
        Ok(said)
    } else {
        Err(format!("RFC 9293 3.6.1 (1): {said}"))
    }
}

fn row(pairing: Pairing, target: &mut dyn Target, ports: (u16, u16), options: &Options) -> Cell {
    let mut c = Ctx {
        ours: ports.1,
        theirs: ports.0,
        snd_nxt: 1_000_000,
        ..Ctx::default()
    };
    let got = run(target, &mut c);
    let problems = got.as_ref().err().cloned().into_iter().collect();
    let events = target.take_events();
    let mut cell = cell(NAME, pairing, Vec::new(), problems, events, options);
    cell.violations = got
        .into_iter()
        .map(|said| Violation::new("measured", Direction::Out, 0, said))
        .collect();
    cell
}

fn is_wanted(options: &Options) -> bool {
    options
        .only
        .as_ref()
        .is_none_or(|o| NAME.contains(o.as_str()))
}

/// The case on a stack in this process.
pub fn run_sim(pairing: Pairing, options: &Options) -> Option<Cell> {
    let ports = (24_200, 44_200);
    is_wanted(options).then(|| {
        let config = peer_host(options.seed + 800);
        let stack = pairing.subject().make(&config, &options.turns);
        let mut target = SimTarget::new(stack, ROLE, ports.0, ports.1);
        row(pairing, &mut target, ports, options)
    })
}

/// The case on Linux in the guest `vm`.
pub fn run_linux(options: &Options, vm: &mut Vm) -> Option<Cell> {
    let ports = (24_201, 44_201);
    is_wanted(options).then(|| {
        vm.flush_frames();
        start_linux(vm, ROLE, ports.0, ports.1);
        row(Pairing::Linux, &mut LinuxTarget::new(vm), ports, options)
    })
}

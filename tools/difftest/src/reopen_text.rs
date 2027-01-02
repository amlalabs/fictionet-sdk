//! Text on a connection and on the one that reopens it from TIME-WAIT.
//!
//! The harness sends ten octets, the program closes first, and the harness opens
//! the same connection again. There it first sends the ten octets once more, as a
//! late copy of the old segment, and then twenty of its own. RFC 9293
//! 3.10.7.4, first check: "If an incoming segment is not acceptable, an
//! acknowledgment should be sent in reply". A late copy without an answer is
//! therefore a note. Each program reads what was sent on its own connection, all that its host
//! acknowledged and nothing else. Linux isn't asked: the guest doesn't say what
//! its programs read.

use crate::link::Direction;
use crate::monitor::Violation;
use crate::probe::{Ctx, Role, SimTarget, Target, cell, frame_of};
use crate::probe_text::Stream;
use crate::scenarios::peer_host;
use crate::suite::{Cell, Options, Pairing};
use crate::wire::{Segment, Tcp, flag};

const NAME: &str = "time-wait-reopen-text";
const WAIT_MS: u64 = 600;

/// The harness's end of one connection.
struct Talk<'a> {
    target: &'a mut SimTarget,
    c: Ctx,
    stream: Stream,
}

impl Talk<'_> {
    /// Sends `segment`, and gives the first answer that is `right`.
    fn ask(&mut self, segment: &Segment, right: impl Fn(&Tcp) -> bool) -> Option<Tcp> {
        self.stream.sent(segment);
        self.target.send(frame_of(segment));
        let got = self.target.collect(self.c.ours, WAIT_MS);
        self.stream.heard(&got);
        got.into_iter().find(right)
    }

    /// Opens the connection at SND.NXT, if the host does.
    fn open(&mut self) -> Option<()> {
        self.stream = Stream::new(self.c.snd_nxt);
        let syn = self.c.seg(flag::SYN, self.c.snd_nxt, 0, 0);
        let opens = self.ask(&syn, |t| t.has(flag::SYN | flag::ACK))?;
        self.c.snd_nxt = self.c.snd_nxt.wrapping_add(1);
        self.c.rcv_nxt = opens.seq.wrapping_add(1);
        Some(())
    }

    /// Sends `len` octets in order. The host's FIN, if it comes.
    fn text(&mut self, len: u32) -> Option<Tcp> {
        let data = self.c.data(len as usize);
        self.c.snd_nxt = self.c.snd_nxt.wrapping_add(len);
        self.ask(&data, |t| t.has(flag::FIN))
    }
}

/// What is wrong, and what a "should" asks and the host did not do.
type Found = (Vec<String>, Vec<Violation>);

fn run(target: &mut SimTarget, c: Ctx) -> Result<Found, String> {
    let stream = Stream::new(c.snd_nxt);
    let mut t = Talk { target, c, stream };
    t.open().ok_or("no SYN,ACK")?;
    let old = t.c.data(10);
    let fin = t.text(10).ok_or("no FIN")?;
    t.c.rcv_nxt = fin.seq.wrapping_add(fin.len());
    let end = flag::ACK | flag::FIN;
    let end = t.c.seg(end, t.c.snd_nxt, t.c.rcv_nxt, 0);
    let last = t.c.snd_nxt.wrapping_add(1);
    t.ask(&end, |a| a.ack == last).ok_or("no ACK of the FIN")?;
    let [first, _] = t.target.texts();
    let mut problems: Vec<_> = t.stream.problem(&first).into_iter().collect();

    t.c.snd_nxt = last.wrapping_add(50_000);
    // A host MAY open it again (RFC 9293 3.6.1, MAY-2).
    if t.open().is_none() {
        return Ok((problems, Vec::new()));
    }
    let ack = t.c.seg(flag::ACK, t.c.snd_nxt, t.c.rcv_nxt, 0);
    t.ask(&ack, |_| false);
    let (late, next) = (t.c.seg(flag::ACK, old.seq, t.c.rcv_nxt, 10), t.c.snd_nxt);
    let mut notes = Vec::new();
    if t.ask(&late, |a| a.ack == next).is_none() {
        let what = "no ACK in answer to a late segment (RFC 9293 3.10.7.4 should)";
        notes.push(Violation::new(
            "late-segment",
            Direction::Out,
            0,
            what.into(),
        ));
    }
    t.text(20);
    let [_, second] = t.target.texts();
    problems.extend(t.stream.problem(&second));
    if second.len() != 20 {
        problems.push(format!(
            "the second program read {} of 20 octets",
            second.len()
        ));
    }
    Ok((problems, notes))
}

/// The case on a stack in this process.
pub fn run_sim(pairing: Pairing, options: &Options) -> Option<Cell> {
    let ports = (24_240, 44_240);
    let only = options.only.as_ref();
    only.is_none_or(|o| NAME.contains(o.as_str())).then(|| {
        let config = peer_host(options.seed + 830);
        let stack = pairing.subject().make(&config, &options.turns);
        let role = Role::ListenCloseFirstReopen;
        let mut target = SimTarget::new(stack, role, ports.0, ports.1);
        let c = Ctx {
            ours: ports.1,
            theirs: ports.0,
            snd_nxt: 1_000_000,
            ..Ctx::default()
        };
        let (problems, violations) = run(&mut target, c).unwrap_or_else(|e| (vec![e], Vec::new()));
        let events = target.take_events();
        Cell {
            violations,
            ..cell(NAME, pairing, Vec::new(), problems, events, options)
        }
    })
}

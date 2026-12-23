//! Every segment sent, a reset apart, acknowledges at least each RCV.NXT an ACK
//! was owed at (RFC 9293 section 3.10.7.4, MUST-58), under random calls. ACKs are
//! owed for segments refused by their timestamp, for text received before, for a
//! SYN or a RST in the window (RFC 5961) and for an ACK of text not sent, while
//! RCV.NXT moves on; the segment that goes next is of any kind. In SYN-SENT there
//! is no RCV.NXT and no ACK is owed. RCV.NXT is counted here from the segments
//! that arrive.
//!
//! Text is taken up to the window the segments sent offered (RFC 9293 section
//! 3.10.7.4: "Segments with higher beginning sequence numbers", what is past the
//! window is cut). One case is counted apart and judged by nothing here: in
//! crossed OPENs our SYN had a window field too, and what comes before our
//! SYN,ACK is not taken. Whether it should be is open.

use super::call_answers::Tally;
use crate::common::two_hosts::{World, address};
use crate::common::{
    A_TO_B, F_ACK, F_FIN, F_RST, F_SYN, ack_of, fix, flags_of, header_len, seq_of, text_at,
    text_len, word,
};
use fictionet_core::Address;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState,
};

const PORT: u16 = 80;

fn stamp_at(seg: &[u8]) -> usize {
    let mut i = 20;
    while i < header_len(seg) {
        match seg[i] {
            1 => i += 1,
            8 => return i + 2,
            _ => i += seg[i + 1] as usize,
        }
    }
    panic!("a segment without Timestamps")
}

/// The end of the window `s` offers. The buffers are small: no scaling.
fn offer(s: &[u8]) -> u32 {
    ack_of(s).wrapping_add(u32::from(u16::from_be_bytes([s[14], s[15]])))
}

fn named(w: &mut World, h: usize, call: TcpHostCall) -> TcpName {
    let TcpHostAnswer::Named(name) = w.call(h, call) else {
        panic!("an OPEN")
    };
    for setting in [
        TcpSetting::Timestamps(true),
        TcpSetting::KeepAliveMs(3_000),
        TcpSetting::KeepAliveIntvlMs(1_000),
        TcpSetting::Nagle(false),
    ] {
        assert_eq!(
            w.call(h, TcpHostCall::Set { name, setting }),
            TcpHostAnswer::Taken
        );
    }
    name
}

fn open(w: &mut World, h: usize, local_port: u16, remote_port: u16) -> TcpName {
    let call = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(h)),
        local_port,
        remote_address: Address::v4(address(1 - h)),
        remote_port,
    };
    named(w, h, call)
}

/// The connection of the host 1 as it opened.
struct Opened {
    name: TcpName,
    /// The SYN of the peer.
    syn: Vec<u8>,
    /// A segment of the peer, with Timestamps.
    like: Vec<u8>,
    /// The end of the window offered.
    edge: u32,
    /// What went in SYN-SENT after our SYN.
    sent_first: Vec<Vec<u8>>,
}

fn active_open(w: &mut World) -> Opened {
    let mut sent_first = Vec::new();
    let call = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 1000,
        bound: TcpBound::Any,
    };
    let _ = named(w, 0, call);
    let name = open(w, 1, PORT, 1000);
    let ours = w.send_one(1).expect("a SYN");
    let _ = w.arrive(0, &ours);
    let syn = w.send_one(0).expect("the SYN,ACK of the peer");
    let next = seq_of(&syn).wrapping_add(1);
    for _ in 0..w.below(4) {
        match w.below(3) {
            0 => {
                let mut wrong = text_at(&A_TO_B, &syn, next, &[]);
                wrong[8..12].copy_from_slice(&ack_of(&syn).wrapping_add(9).to_be_bytes());
                wrong[13] = F_ACK;
                fix(&A_TO_B, &mut wrong);
                let _ = w.arrive(1, &wrong);
            }
            1 => w.now += 1_100,
            _ => {}
        }
        assert_eq!(w.seen(1).states[0], Some(TcpState::SynSent));
        sent_first.extend(w.send_one(1));
    }
    let _ = w.arrive(1, &syn);
    let mut like = text_at(&A_TO_B, &syn, next, &[]);
    like[13] = F_ACK;
    let window = u32::from(u16::from_be_bytes([ours[14], ours[15]]));
    Opened {
        name,
        syn,
        like,
        edge: next.wrapping_add(window),
        sent_first,
    }
}

fn crossed_opens(w: &mut World) -> Opened {
    let _ = open(w, 0, 1000, PORT);
    let name = open(w, 1, PORT, 1000);
    let syns = [w.send_one(0).expect("a SYN"), w.send_one(1).expect("a SYN")];
    let _ = w.arrive(1, &syns[0]);
    let _ = w.arrive(0, &syns[1]);
    let both = w.send_one(0).expect("the SYN,ACK of the peer");
    assert_eq!(flags_of(&both), F_SYN | F_ACK);
    let mut like = text_at(&A_TO_B, &both, seq_of(&both).wrapping_add(1), &[]);
    like[13] = F_ACK;
    Opened {
        name,
        syn: syns[0].clone(),
        like,
        edge: seq_of(&syns[0]).wrapping_add(1),
        sent_first: Vec::new(),
    }
}

fn listener(w: &mut World) -> Opened {
    let call = TcpHostCall::OpenPassive {
        row: 0,
        local_port: PORT,
        bound: TcpBound::Any,
    };
    let name = named(w, 1, call);
    let _ = open(w, 0, 1000, PORT);
    let syn = w.send_one(0).expect("the SYN");
    let _ = w.arrive(1, &syn);
    let both = w.send_one(1).expect("the SYN,ACK");
    let _ = w.arrive(0, &both);
    Opened {
        name,
        syn,
        like: w.send_one(0).expect("the ACK"),
        edge: offer(&both),
        sent_first: Vec::new(),
    }
}

/// The connection of the host 1. The host 0 only opens it; after that the
/// segments of the peer are made here.
struct Run {
    w: World,
    name: TcpName,
    how: &'static str,
    /// A segment of the peer, with Timestamps.
    like: Vec<u8>,
    /// Older than TS.Recent.
    old: u32,
    next: u32,
    /// What the peer acknowledges, and the end of all that was sent.
    una: u32,
    sent_to: u32,
    window: u16,
    /// RCV.NXT at each refused segment since the last segment sent.
    owed: Vec<u32>,
    peer_done: bool,
    /// The end of the window the segments sent offered. In crossed OPENs our
    /// SYN,ACK is the first that offers one from RCV.NXT.
    edge: u32,
    /// Crossed OPENs, and our SYN,ACK did not go yet.
    before_syn_ack: bool,
    n: Tally,
    /// What was done, for a run that breaks the rule.
    did: Vec<String>,
}

impl Run {
    fn new(seed: u32) -> Self {
        let mut w = World::new(seed);
        let how = ["crossed OPENs", "a listener", "an active OPEN"][seed as usize % 3];
        let Opened {
            name,
            syn,
            like: first,
            edge,
            sent_first,
        } = match how {
            "an active OPEN" => active_open(&mut w),
            "crossed OPENs" => crossed_opens(&mut w),
            _ => listener(&mut w),
        };
        let active = how == "an active OPEN";
        let state = [TcpState::SynReceived, TcpState::Established][usize::from(active)];
        assert_eq!(w.seen(1).states[0], Some(state));
        let mut n = Tally::new();
        for s in sent_first {
            let what = if flags_of(&s) & F_RST != 0 {
                "a reset in SYN-SENT"
            } else {
                assert_eq!(flags_of(&s), F_SYN, "no ACK in SYN-SENT");
                "SYN again, none owed"
            };
            *n.entry(what.to_owned()).or_default() += 1;
        }
        Self {
            name,
            how,
            old: word(&syn, stamp_at(&syn)).wrapping_sub(1),
            next: seq_of(&syn).wrapping_add(1),
            una: ack_of(&first),
            sent_to: ack_of(&first),
            window: 4_000,
            like: first,
            owed: Vec::new(),
            peer_done: false,
            edge,
            before_syn_ack: how == "crossed OPENs",
            n,
            did: Vec::new(),
            w,
        }
    }

    fn state(&self) -> Option<TcpState> {
        self.w.seen(1).states[0]
    }

    fn peer(&mut self, text: &[u8], flags: u8, value: Option<u32>) {
        self.peer_at(self.next, self.una, text, flags, value);
    }

    fn peer_at(&mut self, seq: u32, ack: u32, text: &[u8], flags: u8, value: Option<u32>) {
        let mut s = text_at(&A_TO_B, &self.like, seq, text);
        if let Some(value) = value {
            let at = stamp_at(&s);
            s[at..at + 4].copy_from_slice(&value.to_be_bytes());
        }
        s[8..12].copy_from_slice(&ack.to_be_bytes());
        s[14..16].copy_from_slice(&self.window.to_be_bytes());
        s[13] = flags;
        fix(&A_TO_B, &mut s);
        let _ = self.w.arrive(1, &s);
        self.did.push(format!(
            "{} took {flags:#x} {} octets at {}, ACK {}, window {}, old {}: {:?}",
            self.w.now,
            text.len(),
            seq,
            ack,
            self.window,
            value.is_some(),
            self.state()
        ));
    }

    /// A segment that is answered by an ACK of RCV.NXT and moves nothing.
    fn answered(&mut self, what: &str, seq: u32, ack: u32, text: &[u8], flags: u8) {
        self.peer_at(seq, ack, text, flags, None);
        if self.state().is_some() {
            self.count(what);
            self.owed.push(self.next);
        }
    }

    fn sent(&mut self, s: &[u8], state: TcpState) {
        let (seq, len, flags) = (seq_of(s), text_len(s) as u32, flags_of(s));
        let controls = u32::from(flags & F_SYN != 0) + u32::from(flags & F_FIN != 0);
        let end = seq.wrapping_add(len + controls);
        let again = len + controls > 0 && end.wrapping_sub(self.sent_to) as i32 <= 0;
        self.did.push(format!(
            "{} sent {flags:#x} {len} octets at {seq}, ACK {}",
            self.w.now,
            ack_of(s)
        ));
        if flags & F_RST != 0 {
            self.count("a reset");
            return;
        }
        assert_eq!(flags & F_ACK, F_ACK);
        for n in &self.owed {
            assert!(
                ack_of(s).wrapping_sub(*n) as i32 >= 0,
                "an ACK owed at {n}, but {} in {state:?}",
                ack_of(s)
            );
        }
        assert_eq!(
            ack_of(s),
            self.next,
            "RCV.NXT in {state:?}: {:#?}",
            self.did
        );
        let kind = if flags & F_SYN != 0 {
            "SYN,ACK"
        } else if flags & F_FIN != 0 {
            "FIN"
        } else if len > 0 && self.window == 0 {
            "text in a closed window"
        } else if len > 0 {
            "text"
        } else if seq == self.una.wrapping_sub(1) {
            "keep-alive"
        } else {
            "ACK"
        };
        let again = if again { " again" } else { "" };
        self.owed.dedup();
        let owed = match self.owed.len() {
            0 => "none owed",
            1 => "owed at one RCV.NXT",
            _ => "owed at several RCV.NXT",
        };
        self.count(&format!("{kind}{again}, {owed}"));
        if !self.owed.is_empty() {
            self.count(&format!("{owed}, answered in {state:?}, {}", self.how));
        }
        self.owed.clear();
        self.before_syn_ack = false;
        if offer(s).wrapping_sub(self.edge) as i32 > 0 {
            self.edge = offer(s);
        }
        if end.wrapping_sub(self.sent_to) as i32 > 0 {
            self.sent_to = end;
        }
    }

    fn count(&mut self, what: &str) {
        *self.n.entry(what.to_owned()).or_default() += 1;
    }

    fn takes_text(&mut self) {
        let text = vec![9; 1 + self.w.below(40) as usize];
        self.peer(&text, F_ACK, None);
        if self.state().is_none() {
            return;
        }
        let (first, _) = self.w.receive(1, self.name, text.len());
        if self.before_syn_ack {
            assert!(text.starts_with(&first), "in order");
            if first.len() < text.len() {
                self.count("text before our SYN,ACK in crossed OPENs, not taken");
            }
            self.next = self.next.wrapping_add(first.len() as u32);
            return;
        }
        let room = self.edge.wrapping_sub(self.next) as usize;
        let text = &text[..text.len().min(room)];
        assert_eq!(
            first, text,
            "in order and in the window, {}: {:#?}",
            self.how, self.did
        );
        self.next = self.next.wrapping_add(text.len() as u32);
    }

    fn takes_fin(&mut self) {
        self.peer(&[], F_FIN | F_ACK, None);
        let taken = if self.before_syn_ack {
            self.state() == Some(TcpState::CloseWait)
        } else {
            self.edge != self.next
        };
        if taken {
            self.next = self.next.wrapping_add(1);
            self.peer_done = true;
        } else if self.before_syn_ack {
            self.count("a FIN before our SYN,ACK in crossed OPENs, not taken");
        } else {
            self.count("a FIN of the peer with no window");
        }
    }

    fn step(&mut self) {
        match self.w.below(28) {
            0..=6 => {
                self.peer(&[7], F_ACK, Some(self.old));
                if self.state().is_some() {
                    self.owed.push(self.next);
                }
            }
            7..=10 if !self.peer_done => self.takes_text(),
            11 if !self.peer_done && self.w.below(12) == 0 => self.takes_fin(),
            12 | 13 => {
                self.una = self.sent_to;
                self.window = if self.w.below(3) == 0 { 0 } else { 4_000 };
                self.peer(&[], F_ACK, None);
            }
            14 | 15 => {
                let _ = self.w.send(1, self.name, &[5; 30], false);
            }
            16 if self.w.below(12) == 0 => {
                let _ = self.w.call(1, TcpHostCall::Close { name: self.name });
                self.did.push(format!("{} CLOSE", self.w.now));
            }
            17..=19 => {
                let more = [1, 40, 250, 1_000, 3_500, 10_000][self.w.below(6) as usize];
                self.w.now += more;
            }
            20 | 21 => {
                self.answered(
                    "text received before",
                    self.next.wrapping_sub(5),
                    self.una,
                    &[7; 5],
                    F_ACK,
                );
            }
            // In SYN-RECEIVED these end the connection or are answered by a reset.
            22 if self.state() != Some(TcpState::SynReceived) && self.edge != self.next => {
                match self.w.below(3) {
                    0 => self.answered("a SYN in the window", self.next, self.una, &[], F_SYN),
                    1 => {
                        let at = self.next.wrapping_add(1);
                        self.answered("a RST in the window", at, self.una, &[], F_RST);
                    }
                    _ => {
                        let ack = self.sent_to.wrapping_add(9);
                        self.answered("an ACK of text not sent", self.next, ack, &[], F_ACK);
                    }
                }
            }
            _ => {
                let state = self.state();
                if let Some(s) = self.w.send_one(1) {
                    self.sent(&s, state.expect("a connection"));
                }
            }
        }
    }
}

const ARMS: [&str; 27] = [
    "SYN again, none owed",
    "a reset in SYN-SENT",
    "text received before",
    "a SYN in the window",
    "a RST in the window",
    "an ACK of text not sent",
    "owed at one RCV.NXT, answered in Established, an active OPEN",
    "owed at several RCV.NXT, answered in Established, an active OPEN",
    "ACK, owed at several RCV.NXT",
    "text, owed at several RCV.NXT",
    "text again, owed at several RCV.NXT",
    "text in a closed window, owed at several RCV.NXT",
    "text in a closed window again, owed at several RCV.NXT",
    "FIN, owed at several RCV.NXT",
    "FIN again, owed at several RCV.NXT",
    "SYN,ACK again, owed at one RCV.NXT",
    "keep-alive, none owed",
    "owed at one RCV.NXT, answered in SynReceived, a listener",
    "owed at one RCV.NXT, answered in SynReceived, crossed OPENs",
    "owed at one RCV.NXT, answered in LastAck, a listener",
    "owed at several RCV.NXT, answered in Established, crossed OPENs",
    "owed at several RCV.NXT, answered in CloseWait, a listener",
    "owed at several RCV.NXT, answered in FinWait1, a listener",
    "owed at several RCV.NXT, answered in FinWait2, a listener",
    "owed at several RCV.NXT, answered in Closing, a listener",
    "owed at several RCV.NXT, answered in TimeWait, a listener",
    "owed at several RCV.NXT, answered in TimeWait, crossed OPENs",
];

#[test]
fn no_segment_acknowledges_less_than_an_owed_ack() {
    let mut tally = Tally::new();
    for seed in 1..=6_000 {
        let mut run = Run::new(seed);
        for _ in 0..300 {
            run.step();
            if run.state().is_none() {
                break;
            }
        }
        for (what, count) in run.n {
            *tally.entry(what).or_default() += count;
        }
    }
    for (what, count) in &tally {
        println!("{count:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

//! Crafted segments.
//!
//! Crafted segments, as packetdrill sends them: the harness plays the
//! remote end with segments it writes by hand, and records what the
//! stack answers to each. Every step carries the answer RFC 9293 (with
//! RFC 5961) requires, quoted by section; the same steps run against
//! Fictionet, smoltcp and Linux, so each answer is judged by the RFC and
//! set beside Linux's.

use std::net::{IpAddr, SocketAddr};
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

use crate::dst::frames::{ethernet, icmp_error};
use crate::link::Direction;
use crate::monitor::Event;
use crate::probe_text::{self, Stream};
use crate::scenarios::{SUBJECT_MAC, SUBJECT_V6, peer_host};
use crate::stack::{Stack, TcpOptions, TcpState};
use crate::suite::{Cell, Options, Pairing};
use crate::vm::Vm;
use crate::wire::{self, Packet, Segment, Tcp, Transport, flag};

pub(crate) const HARNESS_IP: [u8; 4] = [10, 0, 0, 1];
const OUR_ISN: u32 = 1_000_000;

/// What a probe step knows of the connection.
#[derive(Debug, Clone, Copy, Default)]
pub struct Ctx {
    /// The harness's port.
    pub ours: u16,
    /// The stack's port.
    pub theirs: u16,
    /// The harness's next sequence number.
    pub snd_nxt: u32,
    /// The stack's ISN, once seen.
    pub their_isn: u32,
    /// The stack's next sequence number, as far as the harness took it.
    pub rcv_nxt: u32,
    /// The stack's latest `TSval`, once seen.
    pub their_tsval: u32,
}

fn ts_option(tsval: u32, tsecr: u32) -> Vec<u8> {
    let mut o = Vec::with_capacity(12);
    o.extend_from_slice(&[1, 1, 8, 10]);
    o.extend_from_slice(&tsval.to_be_bytes());
    o.extend_from_slice(&tsecr.to_be_bytes());
    o
}

impl Ctx {
    pub(crate) fn seg(&self, flags: u8, seq: u32, ack: u32, payload: usize) -> Segment {
        let text = seq.wrapping_add(u32::from(flags & flag::SYN != 0));
        Segment {
            sport: self.ours,
            dport: self.theirs,
            seq,
            ack,
            flags,
            window: 65535,
            options: Vec::new(),
            payload: probe_text::octets(text, payload),
            bad_checksum: false,
        }
    }

    pub(crate) fn seg_ts(&self, flags: u8, seq: u32, ack: u32, tsval: u32, tsecr: u32) -> Segment {
        let mut s = self.seg(flags, seq, ack, 0);
        s.options = ts_option(tsval, tsecr);
        s
    }

    /// In-order data from the harness, acknowledging all the stack sent.
    pub(crate) fn data(&self, len: usize) -> Segment {
        self.seg(flag::ACK | flag::PSH, self.snd_nxt, self.rcv_nxt, len)
    }
}

type Make = fn(&Ctx) -> Segment;
type Judge = fn(&Ctx, &[Tcp]) -> Result<(), String>;
type After = fn(&mut Ctx, &[Tcp]);

/// One stimulus and the answer the RFC requires.
pub struct Step {
    /// What it does.
    pub label: &'static str,
    /// The segment sent (`None`: send nothing, only listen).
    pub make: Option<Make>,
    /// The answer's judge.
    pub judge: Judge,
    /// What the step teaches the context.
    pub after: After,
}

/// How the stack under probe is set up.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// Listening on its port, reading what arrives.
    Listen,
    /// Listening, but reading nothing (its window closes).
    ListenHold,
    /// Listening, and closing first once connected.
    ListenCloseFirst,
    /// Listening with timestamps, closing first once connected while keeping
    /// a listener open on the port.
    ListenCloseFirstReopen,
    /// Listening, sending this much and closing once connected while keeping a
    /// listener open on the port.
    ListenSendReopen {
        /// How much.
        octets: usize,
    },
    /// Nothing on its port.
    Closed,
    /// Connecting to the harness.
    Connect,
    /// Connecting to the harness, and closing once a SYN of the harness came.
    ConnectCloseFirst,
    /// Connecting to the harness with timestamps.
    ConnectTimestamps,
    /// Nothing on its TCP port, and a UDP socket on it that sends each
    /// datagram back.
    UdpEcho {
        /// Over IPv6.
        v6: bool,
    },
}

/// A probe: a role and its steps.
pub struct Probe {
    /// The name.
    pub name: &'static str,
    /// The stack's role.
    pub role: Role,
    /// The steps.
    pub steps: Vec<Step>,
}

fn show(answer: &[Tcp], ctx: &Ctx) -> String {
    if answer.is_empty() {
        return "nothing".into();
    }
    answer
        .iter()
        .map(|t| {
            let mut f = String::new();
            for (bit, c) in [
                (flag::SYN, 'S'),
                (flag::FIN, 'F'),
                (flag::RST, 'R'),
                (flag::ACK, '.'),
            ] {
                if t.has(bit) {
                    f.push(c);
                }
            }
            let ts = t
                .options
                .timestamps
                .map_or(String::new(), |(val, ecr)| format!(" ts={val}/{ecr}"));
            format!(
                "[{f}] seq=isn{:+} ack=isn{:+} win={} len={}{ts}",
                t.seq.wrapping_sub(ctx.their_isn) as i32,
                t.ack.wrapping_sub(OUR_ISN) as i32,
                t.window,
                t.payload.len()
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn nothing(_: &Ctx, a: &[Tcp]) -> Result<(), String> {
    if a.is_empty() {
        Ok(())
    } else {
        Err("must send nothing".into())
    }
}

/// Segments other than SYN retransmissions (a stack in SYN-SENT may
/// repeat its SYN at any time).
fn besides_syn(a: &[Tcp]) -> Vec<&Tcp> {
    a.iter()
        .filter(|t| !t.has(flag::SYN) || t.has(flag::ACK))
        .collect()
}

pub(crate) fn rst_at(a: &[Tcp], seq: u32, ack: Option<u32>) -> Result<(), String> {
    let a = besides_syn(a);
    let ok = a.len() == 1
        && a[0].has(flag::RST)
        && a[0].seq == seq
        && match ack {
            Some(v) => a[0].has(flag::ACK) && a[0].ack == v,
            None => !a[0].has(flag::ACK),
        };
    if ok {
        Ok(())
    } else {
        Err(format!(
            "must send one reset <SEQ={seq}>{}",
            ack.map_or(String::new(), |v| format!("<ACK={v}><CTL=RST,ACK>"))
        ))
    }
}

pub(crate) fn nothing_but_syn(_: &Ctx, a: &[Tcp]) -> Result<(), String> {
    if besides_syn(a).is_empty() {
        Ok(())
    } else {
        Err("must send nothing (a SYN retransmission aside)".into())
    }
}

pub(crate) fn acks(a: &[Tcp], value: u32) -> Result<(), String> {
    let ok = !a.is_empty()
        && a.iter()
            .all(|t| t.has(flag::ACK) && !t.has(flag::RST) && !t.has(flag::SYN))
        && a.iter().any(|t| t.ack == value);
    if ok {
        Ok(())
    } else {
        Err(format!(
            "must acknowledge with ACK={value} and nothing else"
        ))
    }
}

fn acks_rcv(c: &Ctx, a: &[Tcp]) -> Result<(), String> {
    acks(a, c.snd_nxt)
}

fn syn_ack(c: &Ctx, a: &[Tcp]) -> Result<(), String> {
    let ok = a.len() == 1
        && a[0].has(flag::SYN)
        && a[0].has(flag::ACK)
        && a[0].ack == c.snd_nxt.wrapping_add(1);
    if ok {
        Ok(())
    } else {
        Err("must answer one SYN,ACK acknowledging the SYN".into())
    }
}

fn syn_ack_ts(c: &Ctx, a: &[Tcp], expected_tsecr: u32) -> Result<(), String> {
    syn_ack(c, a)?;
    if a[0]
        .options
        .timestamps
        .is_some_and(|(_, ecr)| ecr == expected_tsecr)
    {
        Ok(())
    } else {
        Err(format!(
            "must echo TSecr={expected_tsecr} in the SYN,ACK timestamp option"
        ))
    }
}

fn learn_ts(c: &mut Ctx, a: &[Tcp]) {
    if let Some((val, _)) = a.iter().find_map(|t| t.options.timestamps) {
        c.their_tsval = val;
    }
}

fn learn_syn(c: &mut Ctx, a: &[Tcp]) {
    if let Some(t) = a.iter().find(|t| t.has(flag::SYN)) {
        c.their_isn = t.seq;
        c.rcv_nxt = t.seq.wrapping_add(1);
    }
    learn_ts(c, a);
    c.snd_nxt = c.snd_nxt.wrapping_add(1);
}

pub(crate) const fn keep(_: &mut Ctx, _: &[Tcp]) {}

const fn sent_data(c: &mut Ctx, _: &[Tcp]) {
    c.snd_nxt = c.snd_nxt.wrapping_add(10);
}

fn learn_fin(c: &mut Ctx, a: &[Tcp]) {
    if let Some(t) = a.iter().find(|t| t.has(flag::FIN)) {
        c.rcv_nxt = t.seq.wrapping_add(t.len());
    }
    learn_ts(c, a);
}

fn handshake() -> Vec<Step> {
    vec![
        Step {
            label: "SYN",
            make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
            judge: syn_ack,
            after: learn_syn,
        },
        Step {
            label: "ACK of the SYN,ACK",
            make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
            judge: nothing,
            after: keep,
        },
    ]
}

fn alive() -> Step {
    Step {
        label: "then 10 octets in order (still open: acknowledged)",
        make: Some(|c| c.data(10)),
        judge: |c, a| acks(a, c.snd_nxt.wrapping_add(10)),
        after: sent_data,
    }
}

pub(crate) fn established(name: &'static str, mut steps: Vec<Step>) -> Probe {
    let mut all = handshake();
    all.append(&mut steps);
    Probe {
        name,
        role: Role::Listen,
        steps: all,
    }
}

#[allow(
    clippy::too_many_lines,
    reason = "a table: one entry per probe, each step with the RFC text it checks"
)]
fn synchronized_probes() -> Vec<Probe> {
    vec![
        established("data-in-order", vec![alive()]),
        established(
            "rst-out-of-window",
            vec![
                // RFC 9293 3.10.7.4 first: "If an incoming segment is not acceptable ... (unless the RST bit is set, if so drop the segment and return)".
                Step {
                    label: "RST far right of the window",
                    make: Some(|c| c.seg(flag::RST, c.snd_nxt.wrapping_add(10_000_000), 0, 0)),
                    judge: nothing,
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "rst-in-window-inexact",
            vec![
                // RFC 9293 3.10.7.4 second (RFC 5961 3.2): in the window but not RCV.NXT: "TCP MUST send an acknowledgment (challenge ACK)".
                Step {
                    label: "RST at RCV.NXT+100",
                    make: Some(|c| c.seg(flag::RST, c.snd_nxt.wrapping_add(100), 0, 0)),
                    judge: acks_rcv,
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "rst-exact",
            vec![
                // RFC 9293 3.10.7.4 second: RST at RCV.NXT resets the connection; a later segment meets no TCB (3.10.7.1: <SEQ=SEG.ACK><CTL=RST>).
                Step {
                    label: "RST at RCV.NXT",
                    make: Some(|c| c.seg(flag::RST, c.snd_nxt, 0, 0)),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "then data: the connection is gone",
                    make: Some(|c| c.data(10)),
                    judge: |c, a| rst_at(a, c.rcv_nxt, None),
                    after: keep,
                },
            ],
        ),
        established(
            "syn-in-established",
            vec![
                // RFC 9293 3.10.7.4 fourth (RFC 5961 4.2): "If the SYN bit is set, irrespective of the sequence number, TCP endpoints MUST send a challenge ACK".
                Step {
                    label: "SYN in the window",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt.wrapping_add(5), 0, 0)),
                    judge: acks_rcv,
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "data-right-of-window",
            vec![
                // RFC 9293 3.10.7.4 first: "If an incoming segment is not acceptable, an acknowledgment should be sent in reply".
                Step {
                    label: "data 10^7 right of RCV.NXT",
                    make: Some(|c| {
                        let mut s = c.data(10);
                        s.seq = c.snd_nxt.wrapping_add(10_000_000);
                        s
                    }),
                    judge: acks_rcv,
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "old-duplicate",
            vec![
                alive(),
                Step {
                    label: "the same 10 octets again",
                    make: Some(|c| {
                        let mut s = c.data(10);
                        s.seq = c.snd_nxt.wrapping_sub(10);
                        s
                    }),
                    judge: acks_rcv,
                    after: keep,
                },
            ],
        ),
        established(
            "ack-of-unsent",
            vec![
                // RFC 9293 3.10.7.4 fifth: "If the ACK acks something not yet sent (SEG.ACK > SND.NXT), then send an ACK, drop the segment, and return."
                Step {
                    label: "10 octets with SEG.ACK = SND.NXT+1000",
                    make: Some(|c| {
                        let mut s = c.data(10);
                        s.ack = c.rcv_nxt.wrapping_add(1000);
                        s
                    }),
                    judge: acks_rcv,
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "ack-too-old",
            vec![
                // RFC 9293 3.10.7.4 fifth (RFC 5961 5.2): SEG.ACK < SND.UNA - MAX.SND.WND: "MUST be discarded and an ACK sent back".
                Step {
                    label: "10 octets with SEG.ACK 2^30 behind",
                    make: Some(|c| {
                        let mut s = c.data(10);
                        s.ack = c.rcv_nxt.wrapping_sub(1 << 30);
                        s
                    }),
                    judge: acks_rcv,
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "no-ack-bit",
            vec![
                // RFC 9293 3.10.7.4 fifth: "if the ACK bit is off, drop the segment and return".
                Step {
                    label: "10 octets without ACK",
                    make: Some(|c| c.seg(flag::PSH, c.snd_nxt, 0, 10)),
                    judge: |c, a| {
                        if a.iter().any(|t| t.ack != c.snd_nxt) {
                            Err("must not take the data".into())
                        } else {
                            Ok(())
                        }
                    },
                    after: keep,
                },
                alive(),
            ],
        ),
        established(
            "bad-checksum",
            vec![
                // RFC 9293 3.1 / MUST-2: a segment with a bad checksum is discarded.
                Step {
                    label: "10 octets, checksum wrong",
                    make: Some(|c| {
                        let mut s = c.data(10);
                        s.bad_checksum = true;
                        s
                    }),
                    judge: nothing,
                    after: keep,
                },
                alive(),
            ],
        ),
    ]
}

#[allow(
    clippy::too_many_lines,
    reason = "a table: one entry per probe, each step with the RFC text it checks"
)]
fn open_close_probes() -> Vec<Probe> {
    vec![
        Probe {
            name: "syn-to-closed-port",
            role: Role::Closed,
            steps: vec![
                // RFC 9293 3.10.7.1: "<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>".
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: |c, a| rst_at(a, 0, Some(c.snd_nxt.wrapping_add(1))),
                    after: keep,
                },
            ],
        },
        Probe {
            name: "ack-to-closed-port",
            role: Role::Closed,
            steps: vec![
                // RFC 9293 3.10.7.1: "If the ACK bit is on, <SEQ=SEG.ACK><CTL=RST>".
                Step {
                    label: "ACK",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, 777_777, 0)),
                    judge: |_, a| rst_at(a, 777_777, None),
                    after: keep,
                },
            ],
        },
        Probe {
            name: "rst-to-closed-port",
            role: Role::Closed,
            steps: vec![
                // RFC 9293 3.10.7.1: "An incoming segment containing a RST is discarded."
                Step {
                    label: "RST",
                    make: Some(|c| c.seg(flag::RST, c.snd_nxt, 0, 0)),
                    judge: nothing,
                    after: keep,
                },
            ],
        },
        Probe {
            name: "ack-to-listen",
            role: Role::Listen,
            steps: vec![
                // RFC 9293 3.10.7.2 second: "Any acknowledgment is bad if it arrives on a connection still in the LISTEN state ... <SEQ=SEG.ACK><CTL=RST>".
                Step {
                    label: "ACK",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, 555_555, 0)),
                    judge: |_, a| rst_at(a, 555_555, None),
                    after: keep,
                },
                Step {
                    label: "then SYN (still listening)",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
            ],
        },
        Probe {
            name: "rst-to-listen",
            role: Role::Listen,
            steps: vec![
                // RFC 9293 3.10.7.2 first: "An incoming RST segment could not be valid ... An incoming RST should be ignored."
                Step {
                    label: "RST",
                    make: Some(|c| c.seg(flag::RST, c.snd_nxt, 0, 0)),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "then SYN (still listening)",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
            ],
        },
        Probe {
            name: "synrcvd-bad-ack",
            role: Role::Listen,
            steps: vec![
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
                // RFC 9293 3.10.7.4 fifth + RFC 5961 5.2: an ACK outside
                // [SND.UNA - MAX.SND.WND, SND.NXT] gets a bare challenge ACK;
                // an ACK inside that range that does not advance SND.UNA
                // (SEG.ACK = ISS) gets <SEQ=SEG.ACK><CTL=RST>.
                Step {
                    label: "ACK = ISS+1000 (RFC 5961 challenge ACK)",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt.wrapping_add(999), 0)),
                    judge: |c, a| acks(a, c.snd_nxt),
                    after: keep,
                },
                Step {
                    label: "ACK = ISS (in-range bad ACK -> RST)",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt.wrapping_sub(1), 0)),
                    judge: |c, a| rst_at(a, c.rcv_nxt.wrapping_sub(1), None),
                    after: keep,
                },
            ],
        },
        Probe {
            name: "synrcvd-rst",
            role: Role::Listen,
            steps: vec![
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
                // RFC 9293 3.10.7.4 second, SYN-RECEIVED: a passive OPEN returns to LISTEN on a valid RST.
                Step {
                    label: "RST at RCV.NXT",
                    make: Some(|c| c.seg(flag::RST, c.snd_nxt, 0, 0)),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "then SYN from a new ISN (back in LISTEN)",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt.wrapping_add(50_000), 0, 0)),
                    judge: |c, a| {
                        let mut d = *c;
                        d.snd_nxt = d.snd_nxt.wrapping_add(50_000);
                        syn_ack(&d, a)
                    },
                    after: keep,
                },
            ],
        },
        Probe {
            name: "time-wait-fin-again",
            role: Role::ListenCloseFirst,
            steps: vec![
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
                Step {
                    label: "ACK; the stack closes first: its FIN",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: |_, a| {
                        if a.iter().any(|t| t.has(flag::FIN)) {
                            Ok(())
                        } else {
                            Err("must send its FIN after CLOSE".into())
                        }
                    },
                    after: learn_fin,
                },
                Step {
                    label: "ACK of its FIN with our FIN",
                    make: Some(|c| c.seg(flag::ACK | flag::FIN, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: |c, a| acks(a, c.snd_nxt.wrapping_add(1)),
                    after: |c, _| c.snd_nxt = c.snd_nxt.wrapping_add(1),
                },
                // RFC 9293 3.10.7.4 TIME-WAIT: "The only thing that can arrive in this state is a retransmission of the remote FIN. Acknowledge it".
                Step {
                    label: "our FIN again",
                    make: Some(|c| {
                        c.seg(
                            flag::ACK | flag::FIN,
                            c.snd_nxt.wrapping_sub(1),
                            c.rcv_nxt,
                            0,
                        )
                    }),
                    judge: acks_rcv,
                    after: keep,
                },
            ],
        },
        Probe {
            name: "time-wait-rst-tsval",
            role: Role::ListenCloseFirstReopen,
            steps: vec![
                Step {
                    label: "SYN with TSval=1000",
                    make: Some(|c| c.seg_ts(flag::SYN, c.snd_nxt, 0, 1000, 0)),
                    judge: |c, a| syn_ack_ts(c, a, 1000),
                    after: learn_syn,
                },
                Step {
                    label: "ACK; the stack closes first: its FIN",
                    make: Some(|c| c.seg_ts(flag::ACK, c.snd_nxt, c.rcv_nxt, 1000, c.their_tsval)),
                    judge: |_, a| {
                        if a.iter().any(|t| t.has(flag::FIN)) {
                            Ok(())
                        } else {
                            Err("must send its FIN after CLOSE".into())
                        }
                    },
                    after: learn_fin,
                },
                Step {
                    label: "ACK of its FIN with our FIN",
                    make: Some(|c| {
                        c.seg_ts(
                            flag::ACK | flag::FIN,
                            c.snd_nxt,
                            c.rcv_nxt,
                            1000,
                            c.their_tsval,
                        )
                    }),
                    judge: |c, a| acks(a, c.snd_nxt.wrapping_add(1)),
                    after: |c, a| {
                        c.snd_nxt = c.snd_nxt.wrapping_add(1);
                        learn_ts(c, a);
                    },
                },
                // RFC 7323 4.3 and RFC 6191: an exact-sequence RST in TIME-WAIT
                // must not advance TS.Recent so that a subsequent valid SYN
                // with a monotonic TSval is rejected.
                Step {
                    label: "RST,ACK at RCV.NXT with forward TSval",
                    make: Some(|c| {
                        c.seg_ts(
                            flag::RST | flag::ACK,
                            c.snd_nxt,
                            c.rcv_nxt,
                            1_001_000,
                            c.their_tsval,
                        )
                    }),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "new SYN with higher ISN and TSval=1010 (reopens)",
                    make: Some(|c| c.seg_ts(flag::SYN, c.snd_nxt.wrapping_add(50_000), 0, 1010, 0)),
                    judge: |c, a| {
                        let mut d = *c;
                        d.snd_nxt = d.snd_nxt.wrapping_add(50_000);
                        syn_ack_ts(&d, a, 1010)
                    },
                    after: keep,
                },
            ],
        },
        Probe {
            name: "zero-window-probe",
            role: Role::ListenHold,
            steps: vec![
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
                Step {
                    label: "ACK",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "fill its window (64 KiB in 1000-octet segments)",
                    make: None,
                    judge: |_, _| Ok(()),
                    after: keep,
                },
                // RFC 9293 3.8.6.1: a zero window must still be answered: "it must still send an acknowledgment showing its next expected sequence number and current window (zero)"; 3.10.7.4 first: an unacceptable segment gets an ACK.
                Step {
                    label: "a 1-octet probe at RCV.NXT",
                    make: Some(|c| c.data(1)),
                    judge: |c, a| {
                        if a.iter().any(|t| {
                            t.has(flag::ACK)
                                && !t.has(flag::RST)
                                && (t.ack == c.snd_nxt || t.ack == c.snd_nxt.wrapping_add(1))
                        }) {
                            Ok(())
                        } else {
                            Err("must acknowledge a zero-window probe".into())
                        }
                    },
                    after: keep,
                },
            ],
        },
        Probe {
            name: "zero-window-ack-unacceptable",
            role: Role::ListenHold,
            steps: vec![
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
                Step {
                    label: "ACK",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "fill its window (64 KiB in 1000-octet segments)",
                    make: None,
                    judge: |_, _| Ok(()),
                    after: keep,
                },
                // RFC 9293 3.10.7.4 first: with RCV.WND zero a segment of no length is acceptable only at SEG.SEQ = RCV.NXT; "If the RCV.WND is zero, no segments will be acceptable, but special allowance should be made to accept valid ACKs, URGs, and RSTs", and "If an incoming segment is not acceptable, an acknowledgment should be sent in reply": the allowance takes its ACK, and it is still answered.
                Step {
                    label: "a pure ACK at RCV.NXT+1 into the zero window",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt.wrapping_add(1), c.rcv_nxt, 0)),
                    judge: acks_rcv,
                    after: keep,
                },
            ],
        },
        // A connection of its own: these answers are 500 ms apart
        // (RFC 5961 section 7; Linux tcp_invalid_ratelimit).
        Probe {
            name: "zero-window-ack-far-unacceptable",
            role: Role::ListenHold,
            steps: vec![
                Step {
                    label: "SYN",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: syn_ack,
                    after: learn_syn,
                },
                Step {
                    label: "ACK",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: nothing,
                    after: keep,
                },
                Step {
                    label: "fill its window (64 KiB in 1000-octet segments)",
                    make: None,
                    judge: |_, _| Ok(()),
                    after: keep,
                },
                Step {
                    label: "a pure ACK at RCV.NXT+1000 into the zero window",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt.wrapping_add(1000), c.rcv_nxt, 0)),
                    judge: acks_rcv,
                    after: keep,
                },
            ],
        },
    ]
}

#[allow(
    clippy::too_many_lines,
    reason = "a table: one entry per probe, each step with the RFC text it checks"
)]
fn active_probes() -> Vec<Probe> {
    vec![
        Probe {
            name: "synsent-bad-ack",
            role: Role::Connect,
            steps: vec![
                Step {
                    label: "(its SYN)",
                    make: None,
                    judge: |_, a| {
                        if a.iter().any(|t| t.has(flag::SYN)) {
                            Ok(())
                        } else {
                            Err("must send a SYN".into())
                        }
                    },
                    after: |c, a| {
                        if let Some(t) = a.iter().find(|t| t.has(flag::SYN)) {
                            c.their_isn = t.seq;
                            c.rcv_nxt = t.seq.wrapping_add(1);
                        }
                    },
                },
                // RFC 9293 3.10.7.3 first: "If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless the RST bit is set, if so drop the segment and return) <SEQ=SEG.ACK><CTL=RST>".
                Step {
                    label: "SYN,ACK with ACK = ISS+1000",
                    make: Some(|c| {
                        c.seg(
                            flag::SYN | flag::ACK,
                            c.snd_nxt,
                            c.rcv_nxt.wrapping_add(999),
                            0,
                        )
                    }),
                    judge: |c, a| rst_at(a, c.rcv_nxt.wrapping_add(999), None),
                    after: keep,
                },
                Step {
                    label: "then the right SYN,ACK",
                    make: Some(|c| c.seg(flag::SYN | flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: |c, a| acks(a, c.snd_nxt.wrapping_add(1)),
                    after: keep,
                },
            ],
        },
        Probe {
            name: "synsent-rst-bad-ack",
            role: Role::Connect,
            steps: vec![
                Step {
                    label: "(its SYN)",
                    make: None,
                    judge: |_, _| Ok(()),
                    after: |c, a| {
                        if let Some(t) = a.iter().find(|t| t.has(flag::SYN)) {
                            c.their_isn = t.seq;
                            c.rcv_nxt = t.seq.wrapping_add(1);
                        }
                    },
                },
                // RFC 9293 3.10.7.3 second: a RST whose ACK is not acceptable is dropped ("If the RST bit is set ... drop the segment").
                Step {
                    label: "RST,ACK with ACK = ISS+1000",
                    make: Some(|c| c.seg(flag::RST | flag::ACK, 0, c.rcv_nxt.wrapping_add(999), 0)),
                    judge: nothing_but_syn,
                    after: keep,
                },
                Step {
                    label: "then the right SYN,ACK (still in SYN-SENT)",
                    make: Some(|c| c.seg(flag::SYN | flag::ACK, c.snd_nxt, c.rcv_nxt, 0)),
                    judge: |c, a| acks(a, c.snd_nxt.wrapping_add(1)),
                    after: keep,
                },
            ],
        },
        Probe {
            name: "simultaneous-open",
            role: Role::Connect,
            steps: vec![
                Step {
                    label: "(its SYN)",
                    make: None,
                    judge: |_, _| Ok(()),
                    after: |c, a| {
                        if let Some(t) = a.iter().find(|t| t.has(flag::SYN)) {
                            c.their_isn = t.seq;
                            c.rcv_nxt = t.seq.wrapping_add(1);
                        }
                    },
                },
                // RFC 9293 3.10.7.3 fourth: SYN without ACK in SYN-SENT: "enter SYN-RECEIVED, form a SYN,ACK segment <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>".
                Step {
                    label: "a SYN of our own",
                    make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 0)),
                    judge: |c, a| {
                        if a.iter().any(|t| {
                            t.has(flag::SYN)
                                && t.has(flag::ACK)
                                && t.seq == c.their_isn
                                && t.ack == c.snd_nxt.wrapping_add(1)
                        }) {
                            Ok(())
                        } else {
                            Err("must answer <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>".into())
                        }
                    },
                    after: keep,
                },
            ],
        },
    ]
}

/// Every probe.
#[must_use]
pub fn all() -> Vec<Probe> {
    let mut all = synchronized_probes();
    all.extend(open_close_probes());
    all.extend(active_probes());
    all.extend(crate::handshake_probes::all());
    all
}

/// The stack being probed.
pub(crate) trait Target {
    fn send(&mut self, frame: Vec<u8>);
    /// The frames it sends in `window_ms`; what it asks for the harness's
    /// Ethernet address is answered.
    fn frames(&mut self, window_ms: u64) -> Vec<Vec<u8>>;
    /// Its application sends a datagram to `to`, if it can.
    fn say(&mut self, to: SocketAddr) {
        let _ = to;
    }
    /// The TCP segments it sends to the harness in `window_ms`.
    fn collect(&mut self, port: u16, window_ms: u64) -> Vec<Tcp> {
        let frames = self.frames(window_ms);
        frames.iter().filter_map(|f| tcp_to(f, port)).collect()
    }
    /// What its program read on the probe's one connection, if the target can
    /// tell.
    fn read_so_far(&mut self) -> Option<&[u8]> {
        None
    }
    /// The frames it sent and was sent so far.
    fn take_events(&mut self) -> Vec<Event>;
}

pub(crate) fn tcp_to(frame: &[u8], port: u16) -> Option<Tcp> {
    let Packet::Ip(ip) = wire::parse(frame)?.packet else {
        return None;
    };
    match ip.transport {
        Transport::Tcp(t) if t.dport == port => Some(t),
        _ => None,
    }
}

pub(crate) fn arp_request_for_harness(frame: &[u8]) -> bool {
    matches!(
        wire::parse(frame).map(|f| f.packet),
        Some(Packet::Arp { op: 1, target, .. }) if target == IpAddr::from(HARNESS_IP)
    )
}

pub(crate) fn arp_reply() -> Vec<u8> {
    wire::build_arp_reply(SUBJECT_MAC, HARNESS_IP, GUEST_MAC, GUEST_V4)
}

/// The answer to `frame` when it asks for the harness's Ethernet address.
pub(crate) fn resolved(frame: &[u8]) -> Option<Vec<u8>> {
    if arp_request_for_harness(frame) {
        return Some(arp_reply());
    }
    let Packet::Ip(ip) = wire::parse(frame)?.packet else {
        return None;
    };
    let Transport::Icmp {
        kind: 135, body, ..
    } = ip.transport
    else {
        return None;
    };
    let IpAddr::V6(own) = SUBJECT_V6 else {
        return None;
    };
    (body.get(4..20)? == own.octets()).then(|| {
        // Solicited, Override (RFC 4861 4.4), with its address option.
        let mut body = own.octets().to_vec();
        body.extend_from_slice(&[2, 1]);
        body.extend_from_slice(&SUBJECT_MAC);
        let mut packet = icmp_error(SUBJECT_V6, ip.src, (136, 0), 0x6000_0000, &body);
        packet[7] = 255;
        ethernet(SUBJECT_MAC, GUEST_MAC, &packet)
    })
}

pub(crate) struct SimTarget {
    stack: Box<dyn Stack>,
    socket: Option<usize>,
    /// The one that listens on once the program has closed `socket`.
    next: Option<usize>,
    port: u16,
    role: Role,
    now: i64,
    closed: bool,
    /// What its program read.
    text: Vec<u8>,
    events: Vec<Event>,
}

impl SimTarget {
    pub(crate) fn new(stack: Box<dyn Stack>, role: Role, port: u16, harness_port: u16) -> Self {
        let mut t = Self {
            stack,
            socket: None,
            next: None,
            port,
            role,
            now: 0,
            closed: false,
            text: Vec::new(),
            events: Vec::new(),
        };
        // Its address settles first (IPv6's duplicate test runs at start).
        let mut out = Vec::new();
        t.stack.poll(0, &mut out);
        // As Linux, which knows the harness from the scenarios before, it
        // starts knowing the harness's Ethernet address (RFC 826: a reply
        // aimed at it is merged into its table).
        t.stack.receive(arp_reply());
        t.stack.poll(0, &mut out);
        let options = role.tcp_options();
        match role {
            Role::Closed => {}
            Role::UdpEcho { .. } => t.socket = Some(t.stack.udp_socket(port)),
            Role::Listen
            | Role::ListenHold
            | Role::ListenCloseFirst
            | Role::ListenCloseFirstReopen
            | Role::ListenSendReopen { .. } => {
                let s = t.stack.tcp_socket(&options);
                let _ = t.stack.tcp_listen(s, port);
                t.socket = Some(s);
            }
            Role::Connect | Role::ConnectCloseFirst | Role::ConnectTimestamps => {
                let s = t.stack.tcp_socket(&options);
                let remote = SocketAddr::new(IpAddr::from(HARNESS_IP), harness_port);
                let _ = t.stack.tcp_connect(s, remote, port);
                t.socket = Some(s);
            }
        }
        t
    }

    /// RECEIVE, for a program that holds what comes ([`Role::ListenHold`]).
    pub(crate) fn read(&mut self, buffer: &mut [u8]) -> crate::stack::Received {
        self.socket.map_or(crate::stack::Received::Invalid, |s| {
            self.stack.tcp_recv(s, buffer)
        })
    }

    fn read_all(&mut self, socket: usize) {
        let more = self.drain(socket);
        self.text.extend(more);
    }

    fn drain(&mut self, socket: usize) -> Vec<u8> {
        let (mut text, mut buffer) = (Vec::new(), [0u8; 4096]);
        while let crate::stack::Received::Data(n) = self.stack.tcp_recv(socket, &mut buffer) {
            text.extend_from_slice(&buffer[..n]);
        }
        text
    }

    /// What was read on the connection, and what waits on the one after it, which
    /// this takes.
    pub(crate) fn texts(&mut self) -> [Vec<u8>; 2] {
        let next = self.next.map_or_else(Vec::new, |s| self.drain(s));
        [self.text.clone(), next]
    }

    fn app(&mut self) {
        let Some(s) = self.socket else { return };
        if matches!(self.role, Role::UdpEcho { .. }) {
            while let Some((data, from)) = self.stack.udp_recv(s) {
                let _ = self.stack.udp_send(s, &data, from);
            }
            return;
        }
        if self.role != Role::ListenHold {
            self.read_all(s);
        }
        let (octets, reopens) = match self.role {
            Role::ListenCloseFirst | Role::ConnectCloseFirst => (0, false),
            Role::ListenCloseFirstReopen => (0, true),
            Role::ListenSendReopen { octets } => (octets, true),
            _ => return,
        };
        let close_in = match self.role {
            Role::ConnectCloseFirst => TcpState::SynReceived,
            _ => TcpState::Established,
        };
        if !self.closed && self.stack.tcp_state(s) == close_in {
            self.closed = true;
            // The send buffer holds it all; the case misses what does not go.
            let _ = self.stack.tcp_send(s, &vec![0; octets]);
            self.stack.tcp_close(s);
            if reopens {
                let options = self.role.tcp_options();
                let next = self.stack.tcp_socket(&options);
                let _ = self.stack.tcp_listen(next, self.port);
                self.next = Some(next);
            }
        }
    }
}

impl Target for SimTarget {
    fn send(&mut self, frame: Vec<u8>) {
        self.events.push(Event {
            time_us: self.now,
            direction: Direction::In,
            sent: true,
            frame: frame.clone(),
            dropped: false,
        });
        self.stack.receive(frame);
    }

    fn frames(&mut self, window_ms: u64) -> Vec<Vec<u8>> {
        let end = self.now + (window_ms as i64) * 1000;
        let mut got = Vec::new();
        while self.now < end {
            let mut out = Vec::new();
            self.stack.poll(self.now, &mut out);
            self.app();
            self.stack.poll(self.now, &mut out);
            let mut fed = false;
            for frame in out {
                self.events.push(Event {
                    time_us: self.now,
                    direction: Direction::Out,
                    sent: true,
                    frame: frame.clone(),
                    dropped: false,
                });
                if let Some(answer) = resolved(&frame) {
                    self.stack.receive(answer);
                    fed = true;
                }
                got.push(frame);
            }
            // After an answer it was fed, at once; else when it asks.
            let next = if fed {
                self.now
            } else {
                self.stack.poll_at(self.now).unwrap_or(end).min(end)
            };
            self.now = next.max(self.now + 100);
        }
        got
    }

    fn say(&mut self, to: SocketAddr) {
        if let Some(socket) = self.socket {
            // One that is refused does not go, and the case misses it.
            let _ = self.stack.udp_send(socket, b"to", to);
        }
    }

    fn read_so_far(&mut self) -> Option<&[u8]> {
        // Another connection follows on the same port.
        if matches!(
            self.role,
            Role::ListenCloseFirstReopen | Role::ListenSendReopen { .. }
        ) {
            return None;
        }
        self.read_all(self.socket?);
        Some(&self.text)
    }

    fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }
}

pub(crate) struct LinuxTarget<'a> {
    vm: &'a mut Vm,
    start: Instant,
    events: Vec<Event>,
}

impl<'a> LinuxTarget<'a> {
    pub(crate) fn new(vm: &'a mut Vm) -> Self {
        Self {
            vm,
            start: Instant::now(),
            events: Vec::new(),
        }
    }

    /// What the guest answered at the end of command `id`, once.
    pub(crate) fn done(&mut self, id: u64) -> Option<String> {
        self.vm.done(id)
    }

    fn now(&self) -> i64 {
        self.start.elapsed().as_micros() as i64
    }
}

impl Target for LinuxTarget<'_> {
    fn send(&mut self, frame: Vec<u8>) {
        let now = self.now();
        self.events.push(Event {
            time_us: now,
            direction: Direction::In,
            sent: true,
            frame: frame.clone(),
            dropped: false,
        });
        self.vm.send_frame(&frame);
    }

    fn frames(&mut self, window_ms: u64) -> Vec<Vec<u8>> {
        let deadline = Instant::now() + Duration::from_millis(window_ms);
        let mut got = Vec::new();
        while let Some(left) = deadline.checked_duration_since(Instant::now()) {
            let Some(frame) = self.vm.recv_frame(left) else {
                continue;
            };
            let now = self.now();
            self.events.push(Event {
                time_us: now,
                direction: Direction::Out,
                sent: true,
                frame: frame.clone(),
                dropped: false,
            });
            if let Some(answer) = resolved(&frame) {
                self.vm.send_frame(&answer);
            }
            got.push(frame);
        }
        got
    }

    fn say(&mut self, to: SocketAddr) {
        let (ip, port) = (to.ip(), to.port());
        // `eth0` comes after `lo`.
        (self.vm).command(&format!("udp send addr={ip} scope=2 port={port} size=2"));
    }

    fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }
}

pub(crate) fn frame_of(segment: &Segment) -> Vec<u8> {
    wire::build_tcp4((SUBJECT_MAC, GUEST_MAC), HARNESS_IP, GUEST_V4, segment)
}

/// Runs `probe` against `target`; gives each step's line and the problems.
fn run_probe(
    probe: &Probe,
    target: &mut dyn Target,
    ctx: &mut Ctx,
    window_ms: u64,
) -> (Vec<String>, Vec<String>) {
    let mut lines = Vec::new();
    let mut problems = Vec::new();
    let mut stream = Stream::new(ctx.snd_nxt);
    for step in &probe.steps {
        if let Some(make) = step.make {
            let segment = make(ctx);
            stream.sent(&segment);
            target.send(frame_of(&segment));
        } else if step.label.starts_with("fill") {
            fill_window(target, ctx, &mut stream, window_ms);
        }
        let answer = target.collect(ctx.ours, window_ms);
        stream.heard(&answer);
        let verdict = (step.judge)(ctx, &answer);
        lines.push(format!(
            "{}: {}{}",
            step.label,
            show(&answer, ctx),
            verdict
                .as_ref()
                .err()
                .map_or(String::new(), |e| format!("  <- {e}"))
        ));
        if let Err(e) = verdict {
            problems.push(format!(
                "{}: answered {}; {e}",
                step.label,
                show(&answer, ctx)
            ));
        }
        (step.after)(ctx, &answer);
    }
    problems.extend(target.read_so_far().and_then(|read| stream.problem(read)));
    (lines, problems)
}

/// Sends in-order data until the stack offers a zero window.
fn fill_window(target: &mut dyn Target, ctx: &mut Ctx, stream: &mut Stream, window_ms: u64) {
    for _ in 0..80 {
        let segment = ctx.data(1000);
        stream.sent(&segment);
        target.send(frame_of(&segment));
        ctx.snd_nxt = ctx.snd_nxt.wrapping_add(1000);
        let answer = target.collect(ctx.ours, window_ms / 4);
        stream.heard(&answer);
        if let Some(t) = answer.last() {
            ctx.snd_nxt = t.ack;
            if t.window == 0 {
                return;
            }
        }
    }
}

pub(crate) fn cell(
    name: &'static str,
    pairing: Pairing,
    lines: Vec<String>,
    problems: Vec<String>,
    events: Vec<Event>,
    options: &Options,
) -> Cell {
    let outcome = crate::run::Outcome {
        events,
        ..crate::run::Outcome::default()
    };
    if !problems.is_empty() {
        crate::suite::write_pcap(
            &options.out,
            &format!("probe-{name}-{}", pairing.heading().replace('>', "-")),
            &outcome,
        );
    }
    Cell {
        scenario: name.into(),
        pairing,
        problems,
        violations: Vec::new(),
        peer_violations: Vec::new(),
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: 0,
        trace: lines,
        states: String::new(),
    }
}

fn wanted(options: &Options) -> Vec<(usize, Probe)> {
    all()
        .into_iter()
        .enumerate()
        .filter(|(_, p)| {
            options
                .only
                .as_ref()
                .is_none_or(|o| p.name.contains(o.as_str()))
        })
        .collect()
}

impl Role {
    /// The options of the socket the target opens: a small receive buffer
    /// for a listener that holds what it receives.
    fn tcp_options(self) -> TcpOptions {
        let rx_bytes = if self == Self::ListenHold {
            4096
        } else {
            65535
        };
        TcpOptions {
            rx_bytes,
            timestamps: matches!(self, Self::ListenCloseFirstReopen | Self::ConnectTimestamps),
            ..TcpOptions::default()
        }
    }
}

fn run_sim(pairing: Pairing, options: &Options) -> Vec<Cell> {
    let mut cells = Vec::new();
    for (index, probe) in wanted(options) {
        let port = 25_000 + index as u16;
        let harness = 45_000 + index as u16;
        let mut config = peer_host(options.seed + 300 + index as u64);
        config.tcp = probe.role.tcp_options();
        let stack: Box<dyn Stack> = pairing
            .subject()
            .make(&config, &options.turns.of(probe.name.into()));
        let mut target = SimTarget::new(stack, probe.role, port, harness);
        let mut ctx = Ctx {
            ours: harness,
            theirs: port,
            snd_nxt: OUR_ISN,
            ..Ctx::default()
        };
        let (lines, problems) = run_probe(&probe, &mut target, &mut ctx, 300);
        cells.push(cell(
            probe.name,
            pairing,
            lines,
            problems,
            target.take_events(),
            options,
        ));
    }
    cells
}

fn linux_command(role: Role, port: u16, harness: u16) -> Option<String> {
    match role {
        // The guest's program closes only once it is connected.
        Role::Closed | Role::ConnectCloseFirst => None,
        Role::UdpEcho { v6 } => Some(format!("udp echo port={port} count=2 v6={}", u8::from(v6))),
        Role::Listen => Some(format!(
            "tcp listen port={port} v6=1 mode=sink timeout_ms=4000"
        )),
        Role::ListenHold => Some(format!(
            "tcp listen port={port} v6=1 mode=hold hold_ms=4000 rcvbuf=2048 timeout_ms=4000"
        )),
        Role::ListenCloseFirst => Some(format!(
            "tcp listen port={port} v6=1 mode=shut timeout_ms=4000"
        )),
        Role::ListenCloseFirstReopen => Some(format!(
            "tcp listen port={port} v6=1 mode=shut linger_ms=2000 timeout_ms=4000"
        )),
        Role::ListenSendReopen { octets } => Some(format!(
            "tcp listen port={port} v6=1 mode=source bytes={octets} linger_ms=2000 timeout_ms=4000"
        )),
        Role::Connect | Role::ConnectTimestamps => Some(format!(
            "tcp connect addr=10.0.0.1 port={harness} sport={port} mode=sink timeout_ms=3000"
        )),
    }
}

/// Starts `role` in the guest, and waits until it is ready.
pub(crate) fn start_linux(vm: &mut Vm, role: Role, port: u16, harness: u16) {
    if let Some(command) = linux_command(role, port, harness) {
        let id = vm.command(&command);
        let start = Instant::now();
        let connects = matches!(role, Role::Connect | Role::ConnectTimestamps);
        while !connects && !vm.ready(id) && start.elapsed() < Duration::from_secs(3) {
            std::thread::sleep(Duration::from_millis(1));
        }
    }
}

fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    // Linux limits ACKs to out-of-window segments to one per 500 ms
    // (tcp_invalid_ratelimit): off, so each probe step gets its answer.
    let _ = vm.run(
        "sysctl key=net/ipv4/tcp_invalid_ratelimit value=0",
        Duration::from_secs(2),
    );
    let setup = vm.setup.clone();
    let mut cells = Vec::new();
    for (index, probe) in wanted(options) {
        let timestamps = probe.role.tcp_options().timestamps;
        let _ = vm.run(
            &format!(
                "sysctl key=net/ipv4/tcp_timestamps value={}",
                u8::from(timestamps)
            ),
            Duration::from_secs(2),
        );
        if !setup.is_empty() {
            let _ = setup.apply(vm, timestamps);
        }
        let port = 26_000 + index as u16;
        let harness = 46_000 + index as u16;
        vm.flush_frames();
        start_linux(vm, probe.role, port, harness);
        let mut target = LinuxTarget::new(vm);
        let mut ctx = Ctx {
            ours: harness,
            theirs: port,
            snd_nxt: OUR_ISN,
            ..Ctx::default()
        };
        let (lines, problems) = run_probe(&probe, &mut target, &mut ctx, 150);
        let events = target.take_events();
        cells.push(cell(
            probe.name,
            Pairing::Linux,
            lines,
            problems,
            events,
            options,
        ));
    }
    cells
}

/// Runs every probe against Fictionet and smoltcp in-process, and against
/// Linux in a guest when `options.linux` is set. Linux's cells are in the
/// `ours>linux` column, as the reference answer.
#[must_use]
pub fn run_all(options: &Options) -> Vec<Cell> {
    let mut cells = Vec::new();
    if options.sim {
        for pairing in Pairing::each_subject() {
            cells.extend(run_sim(pairing, options));
            cells.extend(crate::fin_edge::run_sim(pairing, options));
            cells.extend(crate::fin_again::run_sim(pairing, options));
            cells.extend(crate::reopen_number::run_sim(pairing, options));
            cells.extend(crate::reopen_text::run_sim(pairing, options));
            cells.extend(crate::idle_receiver::run_sim(pairing, options));
        }
    }
    if let Some(config) = &options.linux {
        let mut config = config.clone();
        config.dir = config.dir.join("p");
        match Vm::boot(&config) {
            Ok(mut vm) => {
                cells.extend(run_linux(options, &mut vm));
                cells.extend(crate::fin_edge::run_linux(options, &mut vm));
                cells.extend(crate::fin_again::run_linux(options, &mut vm));
                cells.extend(crate::reopen_number::run_linux(options, &mut vm));
            }
            Err(e) => cells.push(crate::suite::boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    cells
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::suite::Turns;

    fn find_probe(name: &str) -> Probe {
        all()
            .into_iter()
            .find(|p| p.name == name)
            .expect("probe exists")
    }

    #[test]
    fn time_wait_rst_tsval_passes_on_fictionet() {
        let probe = find_probe("time-wait-rst-tsval");
        let port = 25_100;
        let harness = 45_100;
        let mut config = peer_host(400);
        config.tcp = probe.role.tcp_options();
        let stack = Pairing::OursSmol.subject().make(&config, &Turns::default());
        let mut target = SimTarget::new(stack, probe.role, port, harness);
        let mut ctx = Ctx {
            ours: harness,
            theirs: port,
            snd_nxt: OUR_ISN,
            ..Ctx::default()
        };
        let (lines, problems) = run_probe(&probe, &mut target, &mut ctx, 300);
        assert!(
            problems.is_empty(),
            "problems: {problems:?}\ntrace: {lines:?}"
        );
        assert_eq!(lines.len(), 5);
        assert!(lines[0].contains("/1000"), "handshake line: {}", lines[0]);
        assert!(
            lines[4].contains("[S.]") && lines[4].contains("/1010"),
            "reopen line: {}",
            lines[4]
        );
    }

    /// A synthetic target that poisons `TS.Recent` from an exact-sequence RST
    /// in TIME-WAIT and then rejects the reopen SYN with a challenge ACK
    /// echoing the poisoned timestamp.
    struct PoisonedTimeWaitTarget {
        isn: u32,
        snd_nxt: u32,
        rcv_nxt: u32,
        ts_recent: u32,
        in_time_wait: bool,
        replies: Vec<Vec<u8>>,
    }

    impl PoisonedTimeWaitTarget {
        fn reply(&mut self, sport: u16, dport: u16, flags: u8, seq: u32, ack: u32) {
            let seg = Segment {
                sport,
                dport,
                seq,
                ack,
                flags,
                window: 65535,
                options: ts_option(500, self.ts_recent),
                payload: Vec::new(),
                bad_checksum: false,
            };
            self.replies.push(wire::build_tcp4(
                (GUEST_MAC, SUBJECT_MAC),
                GUEST_V4,
                HARNESS_IP,
                &seg,
            ));
        }
    }

    impl Target for PoisonedTimeWaitTarget {
        fn send(&mut self, frame: Vec<u8>) {
            let Some(Packet::Ip(ip)) = wire::parse(&frame).map(|f| f.packet) else {
                return;
            };
            let Transport::Tcp(t) = ip.transport else {
                return;
            };
            if self.in_time_wait {
                if t.has(flag::RST) && t.seq == self.rcv_nxt {
                    if let Some((tsval, _)) = t.options.timestamps {
                        self.ts_recent = tsval;
                    }
                    return;
                }
                if t.has(flag::SYN) {
                    let stale = t
                        .options
                        .timestamps
                        .is_some_and(|(val, _)| (val.wrapping_sub(self.ts_recent) as i32) < 0);
                    if stale {
                        self.reply(t.dport, t.sport, flag::ACK, self.snd_nxt, self.rcv_nxt);
                    }
                }
                return;
            }
            if t.has(flag::SYN) {
                self.rcv_nxt = t.seq.wrapping_add(1);
                if let Some((tsval, _)) = t.options.timestamps {
                    self.ts_recent = tsval;
                }
                self.reply(
                    t.dport,
                    t.sport,
                    flag::SYN | flag::ACK,
                    self.isn,
                    self.rcv_nxt,
                );
                self.snd_nxt = self.isn.wrapping_add(1);
            } else if t.has(flag::FIN) {
                self.rcv_nxt = t.seq.wrapping_add(1);
                self.in_time_wait = true;
                self.reply(t.dport, t.sport, flag::ACK, self.snd_nxt, self.rcv_nxt);
            } else if t.has(flag::ACK) {
                let seq = self.snd_nxt;
                self.snd_nxt = self.snd_nxt.wrapping_add(1);
                self.reply(t.dport, t.sport, flag::FIN | flag::ACK, seq, self.rcv_nxt);
            }
        }

        fn frames(&mut self, _: u64) -> Vec<Vec<u8>> {
            std::mem::take(&mut self.replies)
        }

        fn take_events(&mut self) -> Vec<Event> {
            Vec::new()
        }
    }

    #[test]
    fn time_wait_rst_tsval_rejects_poisoned_tsecr() {
        let probe = find_probe("time-wait-rst-tsval");
        let mut target = PoisonedTimeWaitTarget {
            isn: 500_000,
            snd_nxt: 500_000,
            rcv_nxt: 0,
            ts_recent: 0,
            in_time_wait: false,
            replies: Vec::new(),
        };
        let mut ctx = Ctx {
            ours: 45_101,
            theirs: 25_101,
            snd_nxt: OUR_ISN,
            ..Ctx::default()
        };
        let (lines, problems) = run_probe(&probe, &mut target, &mut ctx, 10);
        assert_eq!(problems.len(), 1, "expected reopen failure: {problems:?}");
        assert!(
            lines[4].contains("/1001000"),
            "expected poisoned TSecr in trace: {}",
            lines[4]
        );
    }
}

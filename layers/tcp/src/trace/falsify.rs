//! The runtime checks of the statements still open before their proofs
//! (2026-11-30), on replayed traces: see `tests/falsify_remaining.rs`.
//! With `FALSIFY_OUT` set, every host's trace is checked here as the host
//! is dropped instead of being written to a file.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_lines,
    clippy::too_many_arguments
)]

use core::fmt::Write as _;
use std::borrow::ToOwned;
use std::collections::BTreeMap;
use std::format;
use std::path::{Path, PathBuf};
use std::string::String;
use std::sync::{Mutex, OnceLock};
use std::vec::Vec;

use fictionet_proto_tcp::segment::{self, Network};

use super::replay::{Observer, Row, View, replay_observed};
use crate::conn::Idle;
use crate::{
    FAR, Fin, Incarnation, KeepAlive, MSL_MS, Recovery, Run, Sack, Scaling, Stamps, State, lift_seq,
};

const F_FIN: u8 = 0x01;
const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;
const F_URG: u8 = 0x20;
const LIMIT: u64 = 1 << 62;

// ---------------------------------------------------------------------
// Segments.

#[derive(Clone, Debug, Default)]
struct Seg {
    sport: u16,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    hlen: usize,
    text: usize,
    mss: bool,
    mss_value: u16,
    ws: bool,
    sackp: bool,
    sack: usize,
    sack_blocks: Vec<(u32, u32)>,
    ts: Option<(u32, u32)>,
    raw: Vec<u8>,
}

impl Seg {
    fn has(&self, f: u8) -> bool {
        self.flags & f != 0
    }
    fn seg_len(&self) -> u64 {
        self.text as u64 + u64::from(self.has(F_SYN)) + u64::from(self.has(F_FIN))
    }
}

fn parse(b: &[u8]) -> Option<Seg> {
    if b.len() < 20 {
        return None;
    }
    let w16 = |i: usize| u16::from_be_bytes([b[i], b[i + 1]]);
    let w32 = |i: usize| u32::from_be_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]);
    let hlen = usize::from(b[12] >> 4) * 4;
    if hlen < 20 || hlen > b.len() {
        return None;
    }
    let mut s = Seg {
        sport: w16(0),
        dport: w16(2),
        seq: w32(4),
        ack: w32(8),
        flags: b[13],
        window: w16(14),
        hlen,
        text: b.len() - hlen,
        raw: b.to_vec(),
        ..Seg::default()
    };
    let mut i = 20;
    while i < hlen {
        let kind = b[i];
        if kind == 0 {
            break;
        }
        if kind == 1 {
            i += 1;
            continue;
        }
        if i + 1 >= hlen {
            break;
        }
        let len = usize::from(b[i + 1]);
        if len < 2 || i + len > hlen {
            break;
        }
        match kind {
            2 if len == 4 => {
                s.mss = true;
                s.mss_value = w16(i + 2);
            }
            2 => s.mss = true,
            3 => s.ws = true,
            4 => s.sackp = true,
            5 => {
                s.sack = (len - 2) / 8;
                for k in 0..s.sack {
                    s.sack_blocks.push((w32(i + 2 + 8 * k), w32(i + 6 + 8 * k)));
                }
            }
            8 if len == 10 => s.ts = Some((w32(i + 2), w32(i + 6))),
            _ => {}
        }
        i += len;
    }
    Some(s)
}

fn octets(w: &str) -> Option<Vec<u8>> {
    let h = w.strip_prefix('x')?;
    (0..h.len() / 2)
        .map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).ok())
        .collect()
}

// ---------------------------------------------------------------------
// Row snapshots.

#[derive(Clone)]
struct Snap {
    inc: Incarnation,
    generation: u64,
    recv_len: usize,
    keep_alive_ms: u64,
    offer_ts: bool,
    early: Vec<Run>,
    smoothed: Option<u64>,
    rto: u128,
    /// `window_offered` (unscaled RCV.WND the next segment offers).
    offer: u64,
    /// Octets in the send buffer.
    send_len: usize,
    /// CUBIC in force (else Reno).
    cubic: bool,
    /// The send ring's first place (pass 3: octets appended).
    send_start: usize,
    /// R2 for data (`settings.r2_ms`), reports on.
    r2_ms: u64,
    reports_on: bool,
}

fn snap(r: &Row) -> Snap {
    Snap {
        inc: r.incarnation,
        generation: r.generation,
        recv_len: r.recv_buffer.len,
        keep_alive_ms: r.settings.keep_alive_ms,
        offer_ts: r.settings.offer_timestamps,
        early: r.early.rows[..r.early.len].to_vec(),
        smoothed: r.incarnation.rtt.smoothed_rtt(),
        rto: r.incarnation.rtt.rto(),
        offer: r.window_offered(),
        send_len: r.send_buffer.len,
        cubic: !matches!(r.settings.algorithm, crate::Algorithm::Reno),
        send_start: r.send_buffer.start,
        r2_ms: r.settings.r2_ms,
        reports_on: matches!(r.settings.reports, crate::ReportSwitch::On),
    }
}

fn four(s: State) -> bool {
    !matches!(s, State::Closed | State::Listen)
}

fn synchronized(s: State) -> bool {
    !matches!(
        s,
        State::Closed | State::Listen | State::SynSent | State::SynReceived
    )
}

// ---------------------------------------------------------------------
// The per-incarnation model of the spec log.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvKind {
    Sent,
    Rcvd,
    Rtt,
    Loss,
    Expired,
    Icmp,
    /// `.lowerDeferred t seq syn`: `start` the position, `syn` the flag.
    Deferred,
    /// `.report t .excessiveRetransmission`.
    Report,
}

#[derive(Clone, Copy, Debug)]
struct Ev {
    kind: EvKind,
    t: u64,
    /// Sends: the lifted positions occupied, `start..end`.
    start: u64,
    end: u64,
    /// Sends: a stream send (not a reset, not a keep-alive).
    stream: bool,
    /// Sends: it retransmits an outstanding position.
    retransmits: bool,
    /// SND.UNA and SND.MAX after the entry.
    una: u64,
    max: u64,
    /// Arrivals: processed, with ACK, SND.UNA moved, zero window regime.
    processed: bool,
    ack: bool,
    moved: bool,
    zero: bool,
    /// Sends / deferrals: the SYN flag.
    syn: bool,
    /// `zeroWindowRegime` after the entry (SYN acknowledged, SND.WND = 0).
    za: bool,
}

impl Ev {
    fn new(kind: EvKind, t: u64, una: u64, max: u64) -> Self {
        Self {
            kind,
            t,
            start: 0,
            end: 0,
            stream: false,
            retransmits: false,
            una,
            max,
            processed: false,
            ack: false,
            moved: false,
            zero: false,
            syn: false,
            za: false,
        }
    }
    fn occupies(&self, y: u64) -> bool {
        self.start <= y && y < self.end
    }
}

/// `TcpProtoSpec.Reply`, an owed reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Owed {
    Ack(u64),
    AckData,
    SynAck,
    Rst,
}

impl Owed {
    const fn is_ack(self) -> bool {
        matches!(self, Self::Ack(_) | Self::AckData)
    }
}

#[derive(Default, Clone)]
struct Model {
    /// `owedReplies`, oldest first.
    owed: Vec<Owed>,
    /// `tsState`: TS.Recent, valid, Last.ACK.sent; `ts_unknown` when the
    /// model cannot follow it (a crossing initialised it).
    ts: Option<(u32, bool, u32)>,
    ts_unknown: bool,
    /// The last arrival that owed a reply, for the reports.
    last_demand: String,
    /// hstream_obl.congRec_new_tim: an expiry with data outstanding owes a
    /// congestion state with cwnd <= SMSS (and, on the first timer resend,
    /// ssthresh <= lossThresholdFor flight) before the next data send.
    tim_obl: Option<(u64, bool, String)>,
    /// hstream_obl.congRec_new_ack: an ACK of new data ending recovery
    /// owes cwnd <= the ssthresh before it, before the next data send.
    ack_obl: Option<(u64, String)>,
    /// The last arrival with text: lifted start, end, whether it moved
    /// RCV.NXT, and whether it was held above RCV.NXT.
    last_rx: Option<(u64, u64, bool, Option<(u64, u64)>)>,
    /// When TS.Recent was last recorded (RFC 7323 5.5's 24-day rule).
    ts_rec_at: u64,
    evs: Vec<Ev>,
    /// RCV.NXT after each arrival that needed an ACK and no ACK since.
    pend_ack: Vec<u64>,
    /// `sentAcks`: windows (ACK, octets) of the ACKs sent.
    sent_acks: Vec<(u64, u64)>,
    /// `ackAllowance`.
    allow: (u64, bool),
    reads: u64,
    /// Reads total when the last ACK-bearing non-SYN non-RST segment went.
    reads_at_ack: Option<u64>,
    tw_anchor: Option<u64>,
    last_proc_rx: Option<u64>,
    last_ka: Option<u64>,
    /// `dupAcks`.
    dup: u64,
    last_win: Option<u16>,
    peer_syn: bool,
    peer_syn_ts: Option<bool>,
    peer_syn_sackp: bool,
    peer_mss: Option<u64>,
    /// Times the layer below deferred this row's segment.
    deferrals: Vec<u64>,
    our_initial_syn: bool,
    our_syn_ts: bool,
    synack_sent: bool,
    offer_at_syn: Option<bool>,
    first_synack_stamps: Option<Stamps>,
    /// Indices of once-sent stream sends with no Karn event after them.
    karn_pending: Vec<usize>,
    /// The adopted peer window (SEG.SEQ, SEG.ACK, window in octets).
    wnd: Option<(u32, u64, u64)>,
    /// The peer's FIN position, once taken.
    peer_fin: Option<u64>,
    /// Pass 3 (the hstream_obl fields not yet checked).
    p3: P3,
}

/// A recovery round (`recoveryRoundBound`): sends of the episode `marker`
/// from a send at `t` until an arrival acknowledges one of `starts` or,
/// with SACK, one round trip `rt` has passed.
#[derive(Clone, Debug)]
struct Round {
    t: u64,
    rt: u64,
    starts: Vec<u64>,
    count: u64,
    budget: u64,
    marker: u64,
    at: String,
}

/// The pass 3 model of one incarnation.
#[derive(Default, Clone)]
struct P3 {
    /// An arrival carried SACK blocks (`rxs` any SACK).
    sack_rx: bool,
    /// timResend_new: the last expiry with a position outstanding after SACK
    /// was seen: SND.NXT then, the positions stream sends took since.
    rto_resend: Option<(u64, Vec<(u64, u64)>, String)>,
    /// R1/R2: SND.UNA the timeouts count for, the count, negative advice
    /// logged since the last send of it, the R1 report queued in the stall.
    stall_una: Option<u64>,
    timeouts: u64,
    advice: bool,
    r1_report: bool,
    /// ECT set on a sent segment (`ectEver`).
    ect_ever: bool,
    /// `lastReductionOffset` as SND.MAX at the reduction.
    last_red: Option<u64>,
    /// eceTim_new: new data held until an expiry at or past this time.
    ece_hold: Option<(u64, String)>,
    /// ecnResp_new: cwnd and ssthresh bounds owed before the next data send.
    ecn_obl: Option<(u64, u64, bool, String)>,
    /// cwndRed_new_*: a reduction since the last new non-probe data send.
    red: Option<(&'static str, String)>,
    /// congRec_new_pmtu: (cwnd, ssthresh, mss) when the path shrank SMSS.
    pmtu_obl: Option<((u64, u64, u64), String)>,
    /// open_refused: a refused active OPEN, an accepted one.
    refused_open: bool,
    opened_active: bool,
    /// The loss episode (`lossEpisode`): recover, segments; its marker.
    episode: Option<(u64, u64)>,
    marker: u64,
    rounds: Vec<Round>,
    /// lossRec7_ok windows: (end time, count, budget, where).
    rec7: Vec<(u64, u64, u64, String)>,
    min_rtt: Option<u64>,
    /// sendData_new: the octets the application sent, from stream offset
    /// `base`; `known` false when the model cannot follow them.
    stream: Vec<u8>,
    known: bool,
    created: bool,
}

impl Model {
    /// `stalledSince a tr y`.
    fn stalled_since(&self, y: u64) -> Option<u64> {
        let mut acc: Option<u64> = None;
        for e in &self.evs {
            let out = e.una <= y && y < e.max;
            match e.kind {
                EvKind::Sent => {
                    if e.stream && e.occupies(y) && acc.is_none() {
                        acc = Some(e.t);
                    }
                }
                EvKind::Rcvd => {
                    if !out {
                        acc = None;
                    } else if e.moved || (e.ack && e.processed && e.zero) {
                        acc = Some(e.t);
                    }
                }
                _ => {
                    if !out {
                        acc = None;
                    }
                }
            }
        }
        acc
    }
    fn karn_event(&mut self) {
        self.karn_pending.clear();
    }
    /// SND.UNA, SND.MAX and `zeroWindowRegime` after `take l`.
    fn st(&self, l: usize) -> (u64, u64, bool) {
        if l == 0 {
            (0, 0, false)
        } else {
            let e = &self.evs[l - 1];
            (e.una, e.max, e.za)
        }
    }
    /// `deferredRtoOrigin (take l)` for every `l`.
    fn origins(&self) -> Vec<Option<Org>> {
        let mut v = Vec::with_capacity(self.evs.len() + 1);
        let mut prev: Option<Org> = None;
        v.push(prev);
        for (i, e) in self.evs.iter().enumerate() {
            let (bu, bm, bz) = self.st(i);
            let before = (bu < bm).then_some(bu);
            let after = (e.una < e.max).then_some(e.una);
            match e.kind {
                EvKind::Deferred => {
                    if prev.is_none() && before.is_none() {
                        prev = Some(Org {
                            t: e.t,
                            seq: e.start,
                            syn: e.syn,
                            probe: bz.then_some(e.t),
                        });
                    }
                }
                EvKind::Rcvd => {
                    if before.is_some() && after != before {
                        prev = None;
                    } else if e.ack && e.processed && (bz || e.za) {
                        if before.is_some() {
                            prev = None;
                        } else {
                            prev = prev.map(|o| Org {
                                t: e.t,
                                probe: None,
                                ..o
                            });
                        }
                    }
                }
                _ => {}
            }
            v.push(prev);
        }
        v
    }
    /// `stalledSince (take l) y` and `probeTransmissions (take l) y` for every `l`.
    fn stalls(&self, y: u64) -> (Vec<Option<u64>>, Vec<(u64, Option<u64>)>) {
        let mut sv = Vec::with_capacity(self.evs.len() + 1);
        let mut pv = Vec::with_capacity(self.evs.len() + 1);
        let mut acc: Option<u64> = None;
        let mut pr: (u64, Option<u64>) = (0, None);
        sv.push(acc);
        pv.push(pr);
        for (i, e) in self.evs.iter().enumerate() {
            let (bu, _, bz) = self.st(i);
            let out = e.una <= y && y < e.max;
            match e.kind {
                EvKind::Sent => {
                    if e.stream && e.occupies(y) {
                        acc = acc.or(Some(e.t));
                    }
                    if bz && !e.syn && e.stream && e.occupies(y) {
                        pr = (pr.0 + 1, pr.1.or(Some(e.t)));
                    }
                }
                EvKind::Rcvd => {
                    let zn = e.ack && e.processed && (bz || e.za);
                    if !out {
                        acc = None;
                    } else if bu != e.una || zn {
                        acc = Some(e.t);
                    }
                    if !out || zn {
                        pr = (0, None);
                    }
                }
                _ => {
                    if !out {
                        acc = None;
                        pr = (0, None);
                    }
                }
            }
            sv.push(acc);
            pv.push(pr);
        }
        (sv, pv)
    }
}

#[derive(Clone, Copy, Debug)]
struct Org {
    t: u64,
    seq: u64,
    syn: bool,
    probe: Option<u64>,
}

// ---------------------------------------------------------------------
// Results.

#[derive(Default)]
struct Stat {
    premise: u64,
    fail: u64,
    first: Vec<String>,
}

/// What the checks found.
#[derive(Default)]
pub struct Report {
    stats: BTreeMap<String, Stat>,
    traces: u64,
    lines: u64,
    replayed: u64,
    differs: Vec<String>,
}

impl Report {
    fn hit(&mut self, k: &str) {
        self.stats.entry(k.to_owned()).or_default().premise += 1;
    }
    fn fail(&mut self, k: &str, what: String) {
        let s = self.stats.entry(k.to_owned()).or_default();
        s.fail += 1;
        if s.first.len() < 5 {
            s.first.push(what);
        }
    }
    fn check(&mut self, k: &str, ok: bool, what: impl FnOnce() -> String) {
        self.hit(k);
        if !ok {
            let w = what();
            self.fail(k, w);
        }
    }
    /// The report as text.
    #[must_use]
    pub fn text(&self) -> String {
        let mut o = String::new();
        let _ = writeln!(
            o,
            "traces {} lines {} replayed {}",
            self.traces, self.lines, self.replayed
        );
        for (k, s) in &self.stats {
            let _ = writeln!(o, "{k}\tpremise {}\tfail {}", s.premise, s.fail);
            for f in &s.first {
                let _ = writeln!(o, "    {f}");
            }
        }
        let _ = writeln!(o, "replay stopped early in {} traces", self.differs.len());
        for d in self.differs.iter().take(20) {
            let _ = writeln!(o, "    {d}");
        }
        o
    }
}

// ---------------------------------------------------------------------
// The observer.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Emit,
    Arrive,
    Other,
}

struct Checker<'r> {
    report: &'r mut Report,
    name: String,
    pre: Vec<Option<Snap>>,
    pre_prepared: Option<usize>,
    pre_plan: (u8, u64, u64),
    models: Vec<Option<Model>>,
    /// Per connection ends: the TSval offset and the ISN offset seen.
    ts_off: BTreeMap<String, u32>,
    isn_off: BTreeMap<String, u32>,
}

fn words_time(line: &str) -> Option<u64> {
    let mut w = line.split(' ');
    let k = w.next()?;
    match k {
        "P" | "PG" | "T" | "TG" | "K" | "L" | "emit" | "C" | "prepare" | "unsent" | "refused"
        | "deferred" | "toolarge" | "choose" | "report" => w.next()?.parse().ok(),
        _ => None,
    }
}

fn net_at(words: &[&str], at: usize) -> Option<Network> {
    match *words.get(at)? {
        "N4" => Some(Network::V4 {
            source: words.get(at + 1)?.parse().ok()?,
            destination: words.get(at + 2)?.parse().ok()?,
        }),
        "N6" => {
            let a: [u8; 16] = octets(words.get(at + 1)?)?.try_into().ok()?;
            let b: [u8; 16] = octets(words.get(at + 2)?)?.try_into().ok()?;
            Some(Network::V6 {
                source: u128::from_be_bytes(a),
                destination: u128::from_be_bytes(b),
            })
        }
        _ => None,
    }
}

/// The segment of a line, whether it is an emit (`true`) or arrival, and
/// its network when the line says it.
fn segment_of(line: &str) -> Option<(bool, Vec<u8>, Option<Network>)> {
    let words: Vec<&str> = line.split(' ').collect();
    match words[0] {
        "P" => {
            let last = *words.last()?;
            if last == "none" {
                return None;
            }
            Some((true, octets(last)?, None))
        }
        "PG" => {
            let last = *words.last()?;
            if last == "none" {
                return None;
            }
            Some((true, octets(last)?, None))
        }
        "emit" => Some((true, octets(words.last()?)?, None)),
        "T" => Some((
            false,
            octets(words.last()?)?,
            Some(Network::V4 {
                source: words.get(3)?.parse().ok()?,
                destination: words.get(4)?.parse().ok()?,
            }),
        )),
        "TG" => {
            let eq = words.iter().position(|w| *w == "=")?;
            Some((false, octets(words[eq - 1])?, net_at(&words, 4)))
        }
        _ => None,
    }
}

fn is_icmp(line: &str) -> bool {
    line.starts_with("R ") || line.contains(" icmp_error")
}

impl Checker<'_> {
    fn place_of(&self, view: &View<'_>, s: &Seg, emit: bool) -> Option<usize> {
        let (local, remote) = if emit {
            (s.sport, s.dport)
        } else {
            (s.dport, s.sport)
        };
        let mut found = None;
        for (i, r) in view.rows.iter().enumerate() {
            let Some(r) = r else { continue };
            let e = &r.incarnation.ends;
            if e.local_port == local && e.remote_port == remote && four(r.incarnation.state) {
                if found.is_some() {
                    return None;
                }
                found = Some(i);
            }
        }
        found
    }
}

impl Observer for Checker<'_> {
    fn before(&mut self, _number: usize, _line: &str, view: &View<'_>) {
        self.pre = view.rows.iter().map(|r| r.map(snap)).collect();
        self.pre_prepared = view.prepared;
        self.pre_plan = view.plan;
    }

    #[allow(clippy::too_many_lines)]
    fn after(&mut self, number: usize, line: &str, _again: &str, view: &View<'_>) {
        let now = words_time(line).unwrap_or(view.clock);
        let post: Vec<Option<Snap>> = view.rows.iter().map(|r| r.map(snap)).collect();
        if self.models.len() < post.len() {
            self.models.resize_with(post.len(), || None);
        }
        let segment = segment_of(line).and_then(|(emit, b, net)| {
            if !emit {
                // An arrival the decoder drops never reaches a row.
                let net = net?;
                if segment::decode_received(&net, &b).is_err() {
                    self.report.hit("arrival: dropped by the decoder");
                    return None;
                }
            }
            parse(&b).map(|s| (emit, s))
        });
        let mut target: Option<(usize, Kind, Seg)> = None;
        if let Some((emit, s)) = segment {
            let place = if line.starts_with("emit") {
                self.pre_prepared
            } else {
                self.place_of(view, &s, emit)
            };
            if let Some(p) = place {
                target = Some((p, if emit { Kind::Emit } else { Kind::Arrive }, s));
            }
        }
        let icmp = is_icmp(line);
        if dump() {
            std::eprintln!(
                "{} {number}: {}",
                self.name,
                line.chars().take(160).collect::<String>()
            );
            for (i, r) in post.iter().enumerate() {
                if let Some(r) = r {
                    let c = &r.inc;
                    std::eprintln!(
                        "   [{i}] {:?} iss {} una {} nxt {} max {} wnd {} cwnd {} ssthresh {} dup {} rec {:?} recover {} rcv {} edge {} fin {} early_fin {} karn {}@{} {} una_since {} rt {} persist {} retx {} now {} stamps {:?} rto {} ka_at {} probes {} ecn {:?} agreed_ecn {:?} sack {:?} reports_r1 {} adv {}",
                        c.state,
                        c.send.iss,
                        c.send.una,
                        c.send.next,
                        c.send.max,
                        c.send.window,
                        c.congestion.cwnd,
                        c.congestion.ssthresh,
                        c.congestion.duplicate_acks,
                        c.congestion.recovery,
                        c.congestion.recover,
                        c.recv.next,
                        c.recv.edge,
                        c.recv.fin,
                        c.recv_cold.early_fin,
                        c.karn.seq,
                        c.karn.sent_at,
                        c.karn.active,
                        c.retrans.una_since,
                        c.timers.retransmit,
                        c.timers.persist,
                        c.retrans.retransmissions,
                        view.clock,
                        c.agreed.stamps,
                        c.rtt.rto(),
                        c.keep_alive_at,
                        c.probes_unanswered,
                        c.ecn,
                        c.agreed.ecn,
                        c.agreed.sack,
                        view.rows[i].is_some_and(|r| r.reports.r1),
                        c.retrans.negative_advice_owed
                    );
                }
            }
        }
        let at = format!("{} line {number}", self.name);
        for i in 0..post.len() {
            let Some(q) = post[i].clone() else {
                self.models[i] = None;
                continue;
            };
            let p = self.pre.get(i).cloned().flatten();
            let Some(mut p) = p else {
                self.models[i] = None;
                continue;
            };
            // A new incarnation: a new OPEN, or out of CLOSED / LISTEN /
            // TIME-WAIT into a connection.
            let idle = |s: State| matches!(s, State::Closed | State::Listen | State::TimeWait);
            let fresh = p.generation != q.generation
                || (idle(p.inc.state) && !idle(q.inc.state))
                || q.inc.state == State::Closed;
            if fresh || self.models[i].is_none() {
                self.models[i] = if four(q.inc.state) {
                    Some(Model::default())
                } else {
                    None
                };
            }
            if p.inc.state == State::SynReceived && q.inc.state == State::TimeWait {
                // TIME-WAIT restored after a reopen: the old incarnation, whose
                // log this run does not keep.
                self.models[i] = None;
                continue;
            }
            let Some(mut m) = self.models[i].take() else {
                continue;
            };
            if !m.p3.created {
                m.p3.created = true;
                // The octets the row holds to send when its model starts:
                // the stream from offset 0 while nothing has been acknowledged.
                if let Some(row) = view.rows[i] {
                    let si = &q.inc.send;
                    m.p3.known = si.una <= si.iss + 1 || si.max == si.iss;
                    m.p3.stream = ring_octets(row, 0, row.send_buffer.len);
                }
            }
            let mut expired = false;
            let step_start = m.evs.len();
            let (kind, seg) = match &target {
                Some((t, k, s)) if *t == i => (*k, Some(s.clone())),
                _ => (Kind::Other, None),
            };
            // Reads: the receive buffer emptied by a call.
            if kind != Kind::Arrive && q.recv_len < p.recv_len {
                m.reads += (p.recv_len - q.recv_len) as u64;
            }
            // A retransmission timer expiry in this step.
            let pt = &p.inc.timers;
            if pt.retransmit != FAR
                && pt.retransmit <= now
                && (q.inc.timers.retransmit != pt.retransmit
                    || q.inc.retrans.retransmissions != p.inc.retrans.retransmissions)
            {
                m.evs.push(Ev::new(
                    EvKind::Expired,
                    now,
                    q.inc.send.una,
                    p.inc.send.max,
                ));
                let pi = &p.inc;
                if synchronized(pi.state) && pi.send.una > pi.send.iss && pi.send.una < pi.send.max
                {
                    let flight = pi.send.max - pi.send.una;
                    let mss = pi.congestion.mss;
                    let th = if p.cubic {
                        (7 * flight / 10).max(2 * mss)
                    } else {
                        (flight / 2).max(2 * mss)
                    };
                    m.tim_obl = Some((
                        th,
                        pi.retrans.retransmissions == 0,
                        format!(
                            "{} line {number}: expiry, flight {flight} cwnd {} ssthresh {} snd.wnd {} persist {} fin {:?} state {:?}",
                            self.name,
                            pi.congestion.cwnd,
                            pi.congestion.ssthresh,
                            pi.send.window,
                            pi.timers.persist,
                            pi.send.fin,
                            pi.state
                        ),
                    ));
                }
                m.dup = 0;
                m.karn_event();
                expired = true;
                self.p3_expiry(&mut m, &p, &q, now, &at);
            }
            if icmp {
                m.evs
                    .push(Ev::new(EvKind::Icmp, now, q.inc.send.una, q.inc.send.max));
            }
            if q.inc.retrans.r1_advised && !p.inc.retrans.r1_advised && q.reports_on {
                m.evs
                    .push(Ev::new(EvKind::Report, now, q.inc.send.una, q.inc.send.max));
            }
            if line.starts_with("deferred ") && self.pre_prepared == Some(i) {
                m.deferrals.push(now);
            }
            // The spec logs `.lowerDeferred` only when the deferral arms the
            // first hand-off (`arm_deferred_first`), not for an empty ACK.
            if line.starts_with("deferred ")
                && self.pre_prepared == Some(i)
                && q.inc.retrans.first_handoff == crate::FirstHandoff::Deferred
                && p.inc.retrans.first_handoff != crate::FirstHandoff::Deferred
            {
                let (flags, seq, _) = self.pre_plan;
                let mut e = Ev::new(EvKind::Deferred, now, q.inc.send.una, q.inc.send.max);
                e.start = seq;
                e.syn = flags & F_SYN != 0;
                m.evs.push(e);
            }
            {
                // On an arrival step the events before the arrival (a timer
                // expiring at the arrival's clock) see the window before it.
                let za = q.inc.send.window == 0 && q.inc.send.una > q.inc.send.iss;
                let za_pre = p.inc.send.window == 0 && p.inc.send.una > p.inc.send.iss;
                let arrival = matches!(kind, Kind::Arrive);
                let mut seen_rx = false;
                for e in &mut m.evs[step_start..] {
                    seen_rx |= e.kind == EvKind::Rcvd;
                    if arrival && !seen_rx {
                        // SND.UNA and SND.MAX before the arrival too.
                        e.za = za_pre;
                        e.una = p.inc.send.una;
                        e.max = p.inc.send.max;
                    } else {
                        e.za = za;
                    }
                }
            }
            if line.starts_with("unsent ") && self.pre_prepared == Some(i) {
                // IP's SEND failed: logged as sent and lost on the way.
                let (flags, seq, text) = self.pre_plan;
                if flags & F_RST == 0 {
                    log_send(&mut m, &p.inc, &q.inc, flags, seq, text, now, None);
                    self.report.hit("unsent: logged as a send");
                }
            }
            match (kind, seg) {
                (Kind::Emit, Some(s)) => {
                    // The prepare step seats the ISS of a row that has sent
                    // nothing yet; the statements' pre-emit row is the seated one.
                    if p.inc.send.max == p.inc.send.iss && q.inc.send.iss != p.inc.send.iss {
                        p.inc.send.iss = q.inc.send.iss;
                        p.inc.send.una = q.inc.send.iss;
                        p.inc.send.next = q.inc.send.iss;
                        p.inc.send.max = q.inc.send.iss;
                        p.inc.congestion.recover = q.inc.congestion.recover;
                    }
                    if !s.has(F_RST) {
                        self.p3_emit(&mut m, &p, &q, &s, now, &at);
                        self.hsend_rest(&m, &p, &q, &s, now, &at);
                        if s.text > 0 && !keepalive_form(&p.inc, &s) {
                            let qc = &q.inc.congestion;
                            if let Some((th, first, why)) = m.tim_obl.take() {
                                let ok = qc.cwnd <= qc.mss && (!first || qc.ssthresh <= th);
                                self.report.check(
                                    "RowEmitMinimalStep.hstream_obl congRec_new_tim",
                                    ok,
                                    || format!("{at}: data send; cwnd {} mss {} ssthresh {} (bound {th}, first {first}); {why}", qc.cwnd, qc.mss, qc.ssthresh),
                                );
                            }
                            if let Some((pcs, why)) = m.ack_obl.take() {
                                self.report.check(
                                    "RowEmitMinimalStep.hstream_obl congRec_new_ack",
                                    qc.cwnd <= pcs,
                                    || format!("{at}: data send; cwnd {} > ssthresh before {pcs}; {why}", qc.cwnd),
                                );
                            }
                        }
                    }
                    self.emit(&mut m, &p, &q, &s, now, &at, line.starts_with("emit"));
                }
                (Kind::Arrive, Some(s)) => self.arrive(&mut m, &p, &q, &s, now, &at),
                _ => {}
            }
            self.p3_step(
                &mut m,
                &p,
                &q,
                i,
                kind,
                line,
                now,
                &at,
                view.rows[i],
                expired,
            );
            // Entering TIME-WAIT by any step.
            if q.inc.state == State::TimeWait && p.inc.state != State::TimeWait {
                m.tw_anchor = Some(now);
            }
            {
                // On an arrival step the events before the arrival (a timer
                // expiring at the arrival's clock) see the window before it.
                let za = q.inc.send.window == 0 && q.inc.send.una > q.inc.send.iss;
                let za_pre = p.inc.send.window == 0 && p.inc.send.una > p.inc.send.iss;
                let arrival = matches!(kind, Kind::Arrive);
                let mut seen_rx = false;
                for e in &mut m.evs[step_start..] {
                    seen_rx |= e.kind == EvKind::Rcvd;
                    if arrival && !seen_rx {
                        // SND.UNA and SND.MAX before the arrival too.
                        e.za = za_pre;
                        e.una = p.inc.send.una;
                        e.max = p.inc.send.max;
                    } else {
                        e.za = za;
                    }
                }
            }
            self.always(&mut m, &q, &at);
            self.models[i] = Some(m);
        }
    }
}

fn keepalive_form(p: &Incarnation, s: &Seg) -> bool {
    let seq = lift_seq(p.send.una, s.seq);
    p.send.una > p.send.iss
        && p.send.una == p.send.max
        && s.has(F_ACK)
        && !s.has(F_SYN)
        && !s.has(F_FIN)
        && !s.has(F_RST)
        && !s.has(F_URG)
        && seq + 1 == p.send.max
        && s.text <= 1
}

impl Checker<'_> {
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn emit(
        &mut self,
        m: &mut Model,
        p: &Snap,
        q: &Snap,
        s: &Seg,
        now: u64,
        at: &str,
        layer: bool,
    ) {
        let r = &mut *self.report;
        let pi = &p.inc;
        let qi = &q.inc;
        let syn = s.has(F_SYN);
        let fin = s.has(F_FIN);
        let rst = s.has(F_RST);
        let ack = s.has(F_ACK);
        let seq = lift_seq(pi.send.una, s.seq);
        let text = s.text as u64;
        let end1 = seq + text + u64::from(syn) + u64::from(fin);
        let ka = keepalive_form(pi, s);
        let bare = ack && !syn && !fin && !rst && text == 0 && !ka;
        let stream = !rst && !ka;
        let what = |c: &str| {
            format!(
                "{at}: {c}; {:?} seq {seq} text {text} flags {:#x} una {} nxt {} max {} iss {} now {now}",
                pi.state, s.flags, pi.send.una, pi.send.next, pi.send.max, pi.send.iss
            )
        };
        if rst {
            // A reset the host queued for an arrival on a live row: the
            // record logged it with the arrival (`CallsEv.connRstOwe`: the
            // `.received` and its `.sent` reset), so it is not logged here.
            r.hit("emit: reset (not a row emit)");
            return;
        }
        r.hit("emit: row segments");
        // send_ceiling
        if pi.send.max < end1 {
            r.check(
                "RowEmitMinimalStep.send_ceiling",
                end1 < LIMIT && end1 - pi.send.una <= 1_073_741_826,
                || what(&format!("end1 {end1}")),
            );
        }
        // unacked_rx_le
        if ack {
            let nxt = pi.recv.next;
            for &qn in &m.pend_ack {
                r.check(
                    "RowEmitMinimalStep.unacked_rx_le",
                    qn <= nxt && nxt - qn < 1 << 31,
                    || what(&format!("q.next {qn} RCV.NXT {nxt}")),
                );
            }
        }
        // hfirst_syn_ack_ts
        if syn && ack && !m.synack_sent && !m.our_initial_syn {
            if let Some(ts) = m.peer_syn_ts {
                let offer = m.offer_at_syn.unwrap_or(false);
                r.check(
                    "RowEmitMinimalStep.hfirst_syn_ack_ts",
                    (qi.agreed.stamps == Stamps::On) == (offer && ts),
                    || {
                        what(&format!(
                            "stamps {:?} offer {offer} peer ts {ts}",
                            qi.agreed.stamps
                        ))
                    },
                );
                m.first_synack_stamps = Some(qi.agreed.stamps);
            }
        }
        // hntw
        if pi.state == State::TimeWait {
            match m.tw_anchor {
                Some(a) => r.check(
                    "RowEmitMinimalStep.hntw",
                    u128::from(now) < u128::from(a) + 2 * u128::from(MSL_MS),
                    || what(&format!("anchor {a}")),
                ),
                None => r.fail("RowEmitMinimalStep.hntw (no anchor modelled)", what("")),
            }
        }
        // hka
        if ka {
            let on = p.keep_alive_ms != FAR;
            let rx_ok = m.last_proc_rx.is_none_or(|t| t + p.keep_alive_ms <= now);
            let rto = pi.rtt.rto() as u64;
            let ka_ok = m.last_ka.is_none_or(|t| t + rto <= now);
            r.check("RowEmitMinimalStep.hka", on && rx_ok && ka_ok, || {
                what(&format!(
                    "on {on} interval {} last rx {:?} last ka {:?} rto {rto}",
                    p.keep_alive_ms, m.last_proc_rx, m.last_ka
                ))
            });
        }
        // hwu and the window-update model
        let shift = if pi.agreed.scaling == Scaling::On {
            u32::from(pi.agreed.receive_shift)
        } else {
            0
        };
        let announced = if syn {
            u64::from(s.window)
        } else {
            u64::from(s.window) << shift
        };
        let ack_l = lift_seq(pi.recv.next, s.ack);
        if bare {
            let wu = announced > 0
                && m.sent_acks.iter().all(|&w| match remaining(ack_l, w) {
                    Some(rem) => rem.0 == ack_l && rem.1 < announced,
                    None => true,
                });
            if wu {
                r.hit("hwu: window update");
            } else {
                // hack_allow: a bare ACK that is not a window update has
                // a positive ACK allowance.
                r.check("RowEmitMinimalStep.hack_allow", m.allow.0 > 0, || {
                    what(&format!(
                        "allowance {:?} owed {:?} ack_owed {} unacked {} ack {ack_l} window {announced} offer {} edge-next {}",
                        m.allow,
                        m.owed,
                        pi.ack_owed,
                        pi.recv.unacknowledged,
                        p.offer,
                        pi.recv.edge.saturating_sub(pi.recv.next)
                    ))
                });
            }
            if wu && m.allow.0 == 0 {
                if let Some(at_ack) = m.reads_at_ack {
                    r.check("RowEmitMinimalStep.hwu", at_ack < m.reads, || {
                        what(&format!("reads {} at last ACK {at_ack}", m.reads))
                    });
                } else {
                    r.hit("RowEmitMinimalStep.hwu (no earlier ACK)");
                }
            }
        }
        // hsend (clauses of SendRules, SegmentSizeOk, DataWindowOk)
        if syn {
            r.check(
                "RowEmitMinimalStep.hsend SYN at ISS",
                seq == pi.send.iss,
                || what("SYN off ISS"),
            );
        } else {
            r.check("RowEmitMinimalStep.hsend ACK on non-SYN", ack, || {
                what("no ACK")
            });
            r.check(
                "RowEmitMinimalStep.hsend SEG.SEQ <= SND.NXT",
                seq <= pi.send.max,
                || what("past SND.MAX"),
            );
            if s.seg_len() == 0 && !ka {
                r.check(
                    "RowEmitMinimalStep.hsend empty at SND.NXT",
                    seq == pi.send.max,
                    || what("empty segment off SND.MAX"),
                );
            }
        }
        r.check(
            "RowEmitMinimalStep.hsend MSS/WS/SACK-permitted only on SYN",
            syn || (!s.mss && !s.ws && !s.sackp),
            || what("SYN option on a non-SYN"),
        );
        if s.sack > 0 {
            r.check(
                "RowEmitMinimalStep.hsend SACK blocks",
                synchronized(pi.state) && ack && !syn && m.peer_syn_sackp,
                || what("SACK blocks"),
            );
        }
        if pi.agreed.stamps == Stamps::On && m.our_syn_ts && m.peer_syn_ts == Some(true) {
            r.check(
                "RowEmitMinimalStep.hsend TS when agreed",
                s.ts.is_some(),
                || what("no TS"),
            );
        }
        {
            let up_ahead = pi.send_cold.urgent_active && seq < pi.send_cold.urgent;
            r.check(
                "RowEmitMinimalStep.hsend URG iff urgent ahead",
                s.has(F_URG) == up_ahead,
                || {
                    what(&format!(
                        "URG {} urgent_active {} up {}",
                        s.has(F_URG),
                        pi.send_cold.urgent_active,
                        pi.send_cold.urgent
                    ))
                },
            );
        }
        if !syn {
            let send_mss = if m.peer_syn {
                m.peer_mss.unwrap_or(536)
            } else {
                536
            };
            let eff = (send_mss + 20).saturating_sub(s.hlen as u64);
            r.check(
                "RowEmitMinimalStep.hsend SegmentSizeOk (send MSS)",
                text <= eff,
                || what(&format!("peer MSS {send_mss} header {}", s.hlen)),
            );
        }
        if text > 0 && !ka {
            // `peerAckWindow`: SND.UNA and the window last adopted.
            if let Some((_, _, w)) = m.wnd {
                for y in [seq, seq + text - 1] {
                    let sent_before = y < pi.send.max;
                    let off = y - pi.send.una;
                    let ok = off < w || (w == 0 && off == 0);
                    if !sent_before {
                        r.check(
                            "RowEmitMinimalStep.hsend DataWindowOk (new data)",
                            ok,
                            || what(&format!("y {y} off {off} adopted window {w}")),
                        );
                    }
                }
            }
        }
        // hstream_obl: cwndBnd_new and retxTim_new (in part)
        if stream && text > 0 && synchronized(pi.state) && pi.send.una > pi.send.iss {
            r.check(
                "RowEmitMinimalStep.hstream_obl cwndBnd data <= smss",
                text <= pi.congestion.mss,
                || what(&format!("mss {}", pi.congestion.mss)),
            );
            let cwnd = pi.congestion.cwnd;
            let rwnd = m.wnd.map_or(0, |w| w.2);
            let limited = (1..=2).contains(&m.dup) && pi.congestion.recovery != Recovery::Fast;
            for y in [seq, seq + text - 1] {
                let off = y - pi.send.una;
                let sent_before = y < pi.send.max;
                let ok = off < cwnd.min(rwnd)
                    || (rwnd == 0 && off == 0)
                    || (sent_before && off < cwnd)
                    || (limited
                        && !sent_before
                        && off < cwnd + 2 * pi.congestion.mss
                        && off < rwnd);
                r.check("RowEmitMinimalStep.hstream_obl cwndBnd_new", ok, || {
                    what(&format!(
                        "y {y} off {off} cwnd {cwnd} rwnd {rwnd} sent_before {sent_before} dup {} recovery {:?}",
                        m.dup, pi.congestion.recovery
                    ))
                });
            }
        }
        let retransmits = stream && seq < pi.send.max && pi.send.una < end1;
        if retransmits && seq >= pi.send.iss + u64::from(!syn) {
            let y = seq.max(pi.send.una);
            let last = m
                .evs
                .iter()
                .rposition(|e| e.kind == EvKind::Sent && e.stream && e.occupies(y));
            let probe = pi.send.window == 0;
            let ok = pi.congestion.recovery == Recovery::Fast
                || probe
                || match last {
                    Some(li) => m.evs[li + 1..]
                        .iter()
                        .any(|e| matches!(e.kind, EvKind::Expired | EvKind::Icmp)),
                    None => true,
                };
            let key = if syn && s.has(F_ACK) && m.our_initial_syn {
                "RowEmitMinimalStep.hstream_obl retxTim_new [SYN,ACK after our SYN: crossed]"
            } else if syn {
                "RowEmitMinimalStep.hstream_obl retxTim_new [SYN]"
            } else {
                "RowEmitMinimalStep.hstream_obl retxTim_new [no SYN]"
            };
            r.check(key, ok, || {
                what(&format!(
                    "retransmission of {y}: recovery {:?} window {}",
                    pi.congestion.recovery, pi.send.window
                ))
            });
        }
        // EmitTouchedResidual.cong_sync: an emit moves no congestion value
        // (the idle restart of a pull's prepare step aside).
        {
            let a = &pi.congestion;
            let b = &qi.congestion;
            let restart = !layer && b.cwnd < a.cwnd;
            let t = &pi.timers;
            let due = [t.retransmit, t.persist, t.ack, t.idle, t.time_wait]
                .iter()
                .any(|&d| d != FAR && d <= now);
            let exact = layer || !due;
            let same = (a.cwnd == b.cwnd || restart)
                && a.ssthresh == b.ssthresh
                && a.mss == b.mss
                && a.duplicate_acks == b.duplicate_acks
                && a.recovery == b.recovery
                && a.recover == b.recover
                && pi.has_rx_ack_window == qi.has_rx_ack_window
                && pi.last_rx_ack_window == qi.last_rx_ack_window;
            if !exact {
                r.hit("EmitTouchedResidual.cong_sync (pull with a timer due: not exact)");
            }
            r.check(
                "EmitTouchedResidual.cong_sync (values kept)",
                same || !exact,
                || {
                    what(&format!(
                        "cwnd {}->{} ssthresh {}->{} dup {}->{} recovery {:?}->{:?} recover {}->{}",
                        a.cwnd,
                        b.cwnd,
                        a.ssthresh,
                        b.ssthresh,
                        a.duplicate_acks,
                        b.duplicate_acks,
                        a.recovery,
                        b.recovery,
                        a.recover,
                        b.recover
                    ))
                },
            );
            let c = &qi.send_cold;
            if b.recovery == Recovery::Fast && c.ep_seg_sent > 0 {
                r.check(
                    "EmitTouchedResidual.cong_sync (ep_last_seq < SND.MAX)",
                    c.ep_last_seq < qi.send.max,
                    || {
                        what(&format!(
                            "ep_last_seq {} max {}",
                            c.ep_last_seq, qi.send.max
                        ))
                    },
                );
            }
        }
        // Log the send.
        log_send(
            m,
            pi,
            qi,
            s.flags,
            seq,
            text,
            now,
            Some((s.ts.is_some(), ack_l, announced)),
        );
        // EmitTouchedResidual.retrans_sync after the emit.
        if four(qi.state) && qi.send.una < qi.send.max {
            let st = m.stalled_since(qi.send.una);
            // The class ruled on 2026-11-30 (CLAUDE 16:22 item 3b): the
            // native stall origin is the first hand-off, before the first
            // wire send of SND.UNA (a deferral, or a prepare the link held).
            let deferred = pi.retrans.first_handoff == crate::FirstHandoff::Deferred
                || m.deferrals.contains(&qi.retrans.una_since)
                || st.is_some_and(|t| qi.retrans.una_since < t);
            r.check(
                if deferred {
                    "EmitTouchedResidual.retrans_sync (stalledSince = una_since) [origin before the first wire send]"
                } else {
                    "EmitTouchedResidual.retrans_sync (stalledSince = una_since) [other]"
                },
                st == Some(qi.retrans.una_since),
                || what(&format!("stalledSince {st:?} una_since {}", qi.retrans.una_since)),
            );
            if qi.idle == Idle::On {
                r.check(
                    if deferred {
                        "EmitTouchedResidual.retrans_sync (idle: outstanding_since = una_since) [origin before the first wire send]"
                    } else {
                        "EmitTouchedResidual.retrans_sync (idle: outstanding_since = una_since) [other]"
                    },
                    qi.outstanding_since == qi.retrans.una_since,
                    || what("outstanding_since"),
                );
            }
        }
        if four(qi.state) && qi.send.una < qi.send.max {
            self.retrans_sync_rest(m, p, q, at);
        }
        self.karn(m, q, at, true);
    }

    /// `retrans_sync` clauses 1, 3, 4 on the spec model (`stalledSince`,
    /// `rtoProbeSince`, the R1 report in a `sameR1Stall`).
    fn retrans_sync_rest(&mut self, m: &Model, p: &Snap, q: &Snap, at: &str) {
        let r = &mut *self.report;
        let qi = &q.inc;
        let y = qi.send.una;
        let n = m.evs.len();
        let org = m.origins();
        let (sv, pv) = m.stalls(y);
        let fresh = p.inc.send.una == p.inc.send.max;
        let tag = if fresh {
            "[fresh stall]"
        } else {
            "[running stall]"
        };
        let had_def = org[n].is_some_and(|o| o.seq == y);
        let tag2 = if had_def { " [deferred origin]" } else { "" };
        r.check(
            &format!("retrans_sync c1 stalledSince = una_since {tag}{tag2}"),
            sv[n] == Some(qi.retrans.una_since),
            || {
                format!(
                    "{at}: stalledSince {:?} una_since {} una {y} max {}",
                    sv[n], qi.retrans.una_since, qi.send.max
                )
            },
        );
        if qi.idle == Idle::On {
            r.check(
                &format!("retrans_sync c2 idle outstanding_since = una_since {tag}{tag2}"),
                qi.outstanding_since == qi.retrans.una_since,
                || {
                    format!(
                        "{at}: outstanding_since {} una_since {}",
                        qi.outstanding_since, qi.retrans.una_since
                    )
                },
            );
        }
        let rto_probe = |l: usize| -> Option<u64> {
            org[l]
                .filter(|o| o.seq == y)
                .and_then(|o| o.probe)
                .or(pv[l].1)
        };
        if qi.send.window == 0 {
            let want = (qi.retrans.probe_since != FAR).then_some(qi.retrans.probe_since);
            r.check(
                &format!("retrans_sync c3 rtoProbeSince = probe_since {tag}{tag2}"),
                rto_probe(n) == want,
                || {
                    format!(
                        "{at}: rtoProbeSince {:?} probe_since {:?} una {y} max {} deferred {:?}",
                        rto_probe(n),
                        want,
                        qi.send.max,
                        org[n]
                    )
                },
            );
        }
        if qi.retrans.r1_advised && q.reports_on {
            let out = |l: usize| {
                let (u, x, _) = m.st(l);
                u <= y && y < x
            };
            let earliest = |l: usize| {
                let (u, x, _) = m.st(l);
                if u < x {
                    Some(u)
                } else {
                    org[l].map(|o| o.seq)
                }
            };
            let ordinary = |l: usize| org[l].filter(|o| o.seq == y).map(|o| o.t).or(sv[l]);
            let zero = |l: usize| m.st(l).2;
            let acks_ok = |k: usize| {
                (k..n).all(|l| {
                    let e = &m.evs[l];
                    !(e.kind == EvKind::Rcvd && e.ack && e.processed) || (!zero(l) && !zero(l + 1))
                })
            };
            // retransmissionTimeouts (take k) y; probesAnswered taken as false.
            let mut to = Vec::with_capacity(n + 1);
            let mut c = 0u64;
            to.push(c);
            for (i, e) in m.evs.iter().enumerate() {
                if earliest(i + 1) != Some(y) {
                    c = 0;
                } else {
                    match e.kind {
                        EvKind::Expired => {
                            let since = if zero(i) { rto_probe(i) } else { ordinary(i) };
                            if since.is_some() {
                                c += 1;
                            }
                        }
                        EvKind::Rcvd => {
                            if e.ack && e.processed && (zero(i) || e.za) {
                                c = 0;
                            }
                        }
                        _ => {}
                    }
                }
                to.push(c);
            }
            let una_n = m.st(n).0;
            let mut found = None;
            let mut why = String::new();
            for k in (0..n).rev() {
                if m.evs[k].kind != EvKind::Report {
                    continue;
                }
                let phys = (k..=n).all(|l| out(l) && m.st(l).0 == una_n);
                let def = org[k].is_some_and(|o| {
                    o.seq == y
                        && (k..=n).all(|l| earliest(l) == Some(y) && ordinary(l) == Some(o.t))
                });
                let acks = acks_ok(k);
                let _ = write!(
                    why,
                    " report@{k}(t {} phys {phys} def {def} acks {acks} timeouts {})",
                    m.evs[k].t, to[k]
                );
                if (phys || def) && acks && to[k] >= 3 {
                    found = Some(k);
                    break;
                }
            }
            let zw = (0..=n).any(zero);
            r.check(
                &format!(
                    "retrans_sync c4 r1_advised -> report in sameR1Stall, reached {tag}{tag2}{}",
                    if zw { " [zero window seen]" } else { "" }
                ),
                found.is_some(),
                || format!("{at}: una {y} max {} n {n}{why}", qi.send.max),
            );
        }
    }

    #[allow(clippy::too_many_lines)]
    fn arrive(&mut self, m: &mut Model, p: &Snap, q: &Snap, s: &Seg, now: u64, at: &str) {
        let peer_syn_before = m.peer_syn;
        let pi = &p.inc;
        let qi = &q.inc;
        let syn = s.has(F_SYN);
        let fin = s.has(F_FIN);
        let rst = s.has(F_RST);
        let ack = s.has(F_ACK);
        let text = s.text as u64;
        let wnd = pi.recv.edge.saturating_sub(pi.recv.next);
        let len = s.seg_len();
        let acceptable = crate::acceptable(pi.recv.next, wnd, s.seq, len);
        // RFC 7323 5.5: TS.Recent idle past 24 days is invalidated before
        // the PAWS test (pass 3: the 3 TSecr disagreements were this).
        let ts_idle = m.ts.is_some() && now.saturating_sub(m.ts_rec_at) > 24 * 24 * 3_600_000;
        let paws = pi.agreed.stamps == Stamps::On
            && s.ts
                .is_some_and(|(v, _)| (v.wrapping_sub(pi.ts_recent) as i32) < 0)
            && !rst
            && !ts_idle;
        // RFC 9293 3.10.7.4: an unacceptable segment is answered and
        // dropped, but with RCV.WND = 0 valid ACKs are still processed; an ACK of something not yet sent is answered and
        // dropped (fifth check).
        // RFC 5961 5.2: an ACK outside SND.UNA - MAX.SND.WND ..= SND.NXT is
        // discarded (a challenge ACK goes back).
        let ack_l = lift_seq(pi.send.una, s.ack);
        let ack_ok =
            ack_l <= pi.send.max && ack_l >= pi.send.una.saturating_sub(pi.send.max_window);
        // (at RCV.NXT, or RCV.NXT + 1 after a peer's one-octet probe).
        let seg_at = lift_seq(pi.recv.next, s.seq);
        let zero_allowance = wnd == 0 && (seg_at == pi.recv.next || seg_at == pi.recv.next + 1);
        // RFC 7323 3.2: with Timestamps agreed a segment without one is dropped.
        let missing_ts = pi.agreed.stamps == Stamps::On && s.ts.is_none() && !rst;
        let processed = if synchronized(pi.state) {
            (acceptable || zero_allowance) && !rst && !syn && ack && !paws && ack_ok && !missing_ts
        } else {
            match pi.state {
                State::Listen => syn && !ack && !rst && qi.state == State::SynReceived,
                State::SynSent => syn && ack && !rst && synchronized(qi.state),
                State::SynReceived => {
                    acceptable && ack && !rst && !syn && qi.state != State::SynReceived
                }
                _ => false,
            }
        };
        // Peer SYN facts.
        if syn && !ack && !m.peer_syn && (processed || qi.state == State::SynReceived) {
            m.peer_syn = true;
            m.peer_syn_ts = Some(s.ts.is_some());
            m.peer_syn_sackp = s.sackp;
            m.peer_mss = s.mss.then_some(u64::from(s.mss_value));
            m.offer_at_syn = Some(p.offer_ts);
        } else if syn && ack && !m.peer_syn && synchronized(qi.state) {
            m.peer_syn = true;
            m.peer_syn_ts = Some(s.ts.is_some());
            m.peer_syn_sackp = s.sackp;
            m.peer_mss = s.mss.then_some(u64::from(s.mss_value));
        }
        // owedStep on the arrival: settleOwed, then the demanded reply.
        {
            let unsent = pi.state == State::SynReceived
                && pi.send.max == pi.send.iss
                && pi.send.una == pi.send.iss;
            let demanded: Option<Owed> = match pi.state {
                State::Listen => (qi.state == State::SynReceived).then_some(Owed::SynAck),
                // A SYN reopening TIME-WAIT: the new incarnation's first
                // arrival (`.reopen` ends the old log), its <SYN,ACK> owed.
                State::TimeWait if qi.state == State::SynReceived => Some(Owed::SynAck),
                State::SynSent => {
                    let ak = lift_seq(pi.send.una, s.ack);
                    if ack && !rst && (ak <= pi.send.iss || ak > pi.send.max) {
                        Some(Owed::Rst)
                    } else if syn && !rst && qi.state == State::SynReceived {
                        Some(Owed::SynAck)
                    } else if syn && ack && !rst && synchronized(qi.state) {
                        (text == 0 && !fin).then_some(Owed::AckData)
                    } else if syn && !rst && four(qi.state) && qi.state == State::SynSent {
                        // A SYN answered with a reset (no room for text).
                        Some(Owed::Rst)
                    } else {
                        None
                    }
                }
                _ => {
                    let n = pi.recv.next;
                    let ak = lift_seq(pi.send.una, s.ack);
                    let low = pi.send.una.saturating_sub(pi.send.max_window);
                    if rst {
                        // A challenge ACK (RFC 5961 3.2), when one went.
                        (qi.ack_owed && !pi.ack_owed).then_some(Owed::Ack(n))
                    } else if missing_ts && !unsent {
                        None
                    } else if paws || (!acceptable && !zero_allowance) {
                        Some(Owed::Ack(n))
                    } else if syn {
                        // RFC 5961 4.2 challenge ACK (rate-limited).
                        qi.ack_owed.then_some(Owed::Ack(n))
                    } else if !ack {
                        None
                    } else if unsent {
                        Some(if s.ack == 0 { Owed::Rst } else { Owed::Ack(n) })
                    } else if ak < low || ak > pi.send.max {
                        Some(Owed::Ack(n))
                    } else if pi.state == State::SynReceived && ak <= pi.send.una {
                        Some(Owed::Rst)
                    } else if zero_allowance && !acceptable {
                        // Processed outside the window (zero window).
                        Some(Owed::Ack(n))
                    } else {
                        None
                    }
                }
            };
            if pi.state == State::SynReceived && synchronized(qi.state) {
                for o in &mut m.owed {
                    if *o == Owed::SynAck {
                        *o = Owed::Ack(pi.recv.next);
                    }
                }
            }
            match demanded {
                // `connRstOwe` logs the reset right after the arrival: it
                // answers the `.rst` the arrival owes (`removeAnsweredRst`).
                Some(Owed::Rst) => self.report.hit("arrival: reset owed and logged sent"),
                Some(d) => {
                    m.last_demand = format!(
                        "{at}: {:?}->{:?} owes {d:?}: flags {:#x} seq-RCV.NXT {} text {} ack-SND.UNA {} acceptable {acceptable} paws {paws} zero {zero_allowance} rcv.wnd {wnd}",
                        pi.state,
                        qi.state,
                        s.flags,
                        lift_seq(pi.recv.next, s.seq) as i128 - pi.recv.next as i128,
                        text,
                        lift_seq(pi.send.una, s.ack) as i128 - pi.send.una as i128
                    );
                    m.owed.push(d);
                }
                None => {}
            }
        }
        // tsState (rxEffect): the peer's SYN initialises it; then, with
        // Timestamps in force, a processed non-SYN ACK records an eligible
        // TSval (pawsRecords).
        {
            let tsv = s.ts.map(|t| t.0);
            if !peer_syn_before {
                let reopen = pi.state == State::TimeWait && qi.state == State::SynReceived;
                if syn && !rst && (processed || reopen || qi.state == State::SynReceived) {
                    m.ts = tsv.map(|v| (v, true, s.seq.wrapping_add(1)));
                    m.ts_rec_at = now;
                }
            } else if m.ts.is_none() {
                if pi.agreed.stamps == Stamps::On && syn && !rst && tsv.is_some() {
                    m.ts_unknown = true;
                }
            } else if let Some((recent, valid, las)) = m.ts {
                // RFC 7323 5.5: TS.Recent idle past 24 days is invalidated
                // (`x.d.invalidate`) before PAWS.
                let valid = valid && now.saturating_sub(m.ts_rec_at) <= 24 * 24 * 3_600_000;
                m.ts = Some((recent, valid, las));
                if pi.agreed.stamps == Stamps::On && processed && !syn && ack && !rst && acceptable
                {
                    if let Some(v) = tsv {
                        let le = |a: u32, b: u32| (b.wrapping_sub(a) as i32) >= 0;
                        if (!valid || le(recent, v)) && le(s.seq, las) {
                            m.ts = Some((v, true, las));
                            m.ts_rec_at = now;
                        }
                    }
                }
            }
        }
        if text > 0 && !rst {
            let start = lift_seq(pi.recv.next, s.seq) + u64::from(syn);
            // The positions this arrival queued above RCV.NXT: held after
            // it, not before (`receivePositions`, the trigger's span).
            let end = start + text;
            let mut lo = u64::MAX;
            let mut hi = 0;
            if qi.recv.next == pi.recv.next {
                for r in &q.early {
                    let (a, b) = (r.start.max(start), r.end.min(end));
                    let mut y = a;
                    while y < b {
                        if let Some(o) = p.early.iter().find(|o| o.start <= y && y < o.end) {
                            y = o.end;
                            continue;
                        }
                        let stop = p
                            .early
                            .iter()
                            .filter(|o| o.start > y)
                            .map(|o| o.start)
                            .min()
                            .unwrap_or(b)
                            .min(b);
                        lo = lo.min(y);
                        hi = hi.max(stop);
                        y = stop;
                    }
                }
            }
            let new = (lo < hi).then_some((lo, hi));
            m.last_rx = Some((start, end, qi.recv.next > pi.recv.next, new));
        } else {
            m.last_rx = None;
        }
        // ackAllowance and sentAcks.
        m.allow = if m.allow.1 {
            (1, false)
        } else {
            (m.allow.0 + 1, false)
        };
        if m.peer_syn && synchronized(pi.state) {
            let n = qi.recv.next;
            m.sent_acks = m
                .sent_acks
                .iter()
                .filter_map(|&x| remaining(n, x))
                .collect();
        }
        // An arrival that moved RCV.NXT needs an ACK.
        if synchronized(pi.state) && qi.recv.next > pi.recv.next {
            m.pend_ack.push(qi.recv.next);
        }
        // dupAcks.
        let moved = qi.send.una > pi.send.una;
        if moved
            && pi.congestion.recovery == Recovery::Fast
            && qi.congestion.recovery != Recovery::Fast
        {
            // Pass 3: count the triggers (an ACK of new data ending recovery).
            let r = &mut *self.report;
            r.hit("hstream_obl congRec_new_ack: trigger (an ACK of new data ends recovery)");
            if m.p3.episode.is_none() {
                r.hit("hstream_obl congRec_new_ack: trigger with no loss episode open (the field's premise)");
            }
            if qi.congestion.cwnd <= pi.congestion.ssthresh {
                r.hit("hstream_obl congRec_new_ack: trigger met in its own step (cwnd <= ssthresh before)");
            }
            m.ack_obl = Some((
                pi.congestion.ssthresh,
                format!(
                    "{at}: recovery ended, cwnd {} -> {}",
                    pi.congestion.cwnd, qi.congestion.cwnd
                ),
            ));
        }
        if moved {
            m.dup = 0;
        } else if processed
            && ack
            && pi.send.una > pi.send.iss
            && pi.send.una != pi.send.max
            && text == 0
            && !syn
            && !fin
            && lift_seq(pi.send.una, s.ack) == pi.send.una
            && m.last_win == Some(s.window)
        {
            m.dup += 1;
        }
        if processed && ack {
            m.last_win = Some(s.window);
        }
        // The peer window adopted (sndStep).
        if processed && ack && pi.send.una >= pi.send.iss {
            let ak = lift_seq(pi.send.una, s.ack);
            let w = u64::from(s.window)
                << if syn || pi.agreed.scaling != Scaling::On {
                    0
                } else {
                    u32::from(pi.agreed.send_shift)
                };
            let newer = match m.wnd {
                None => true,
                Some((wl1, wl2, _)) => {
                    (s.seq.wrapping_sub(wl1) as i32) > 0 || (wl1 == s.seq && wl2 <= ak)
                }
            } || (pi.send.una == pi.send.iss && ak > pi.send.una);
            if pi.send.una <= ak && ak <= pi.send.max && newer {
                m.wnd = Some((s.seq, ak, w));
            }
        }
        // TIME-WAIT restarts.
        if pi.state == State::TimeWait
            && qi.state == State::TimeWait
            && fin
            && !rst
            && !syn
            && !paws
        {
            let fin_at = lift_seq(pi.recv.next, s.seq) + text;
            if acceptable || m.peer_fin == Some(fin_at) {
                m.tw_anchor = Some(now);
            }
        }
        if qi.recv.fin && !pi.recv.fin {
            m.peer_fin = Some(qi.recv.next - 1);
        }
        if processed {
            m.last_proc_rx = Some(now);
            m.last_ka = None;
        }
        let zero = pi.send.window == 0 || qi.send.window == 0;
        let mut e = Ev::new(EvKind::Rcvd, now, qi.send.una, qi.send.max);
        e.processed = processed;
        e.ack = ack;
        e.moved = moved;
        e.zero = zero && pi.send.una > pi.send.iss;
        m.evs.push(e);
        // Reactions: an RTT sample, a loss detection.
        let sampled = q.smoothed != p.smoothed
            || (q.rto != p.rto && moved)
            || (pi.karn.active && !qi.karn.active && qi.send.una >= pi.karn.seq);
        if sampled {
            m.evs
                .push(Ev::new(EvKind::Rtt, now, qi.send.una, qi.send.max));
            m.karn_event();
        }
        let loss = qi.congestion.recovery == Recovery::Fast
            && (pi.congestion.recovery != Recovery::Fast
                || qi.congestion.recover != pi.congestion.recover);
        if loss {
            m.evs
                .push(Ev::new(EvKind::Loss, now, qi.send.una, qi.send.max));
            m.karn_event();
        }
        self.p3_arrive(m, p, q, s, now, at, processed, loss, sampled);
        self.receive_checks(p, q, s, at, processed, acceptable);
    }

    /// The receive side of an arrival on an open row (the `other_fin` and
    /// `other_go` pieces): RCV.NXT moves over the contiguous text, the FIN
    /// taken in order moves the state, the held positions stay at or past
    /// RCV.NXT and below the FIN, a moved RCV.NXT owes an ACK.
    #[allow(clippy::too_many_lines)]
    fn receive_checks(
        &mut self,
        p: &Snap,
        q: &Snap,
        s: &Seg,
        at: &str,
        processed: bool,
        acceptable: bool,
    ) {
        let r = &mut *self.report;
        let pi = &p.inc;
        let qi = &q.inc;
        if !matches!(
            pi.state,
            State::Established | State::FinWait1 | State::FinWait2 | State::CloseWait
        ) || !processed
        {
            return;
        }
        let fin = s.has(F_FIN);
        let urg = s.has(F_URG);
        let text = s.text as u64;
        let pos = lift_seq(pi.recv.next, s.seq);
        let kept = pi.recv_cold.early_fin != FAR && pi.recv_cold.early_fin >= pi.recv.next;
        let wnd = pi.recv.edge.saturating_sub(pi.recv.next);
        // The class of the arrival.
        let mut classes: Vec<String> = Vec::new();
        let st = format!("{:?}", pi.state);
        if fin {
            let fin_at = pos + text;
            if pi.recv.fin {
                classes.push(format!("peerFin: FIN on a row past the peer FIN ({st})"));
            } else if kept {
                classes.push(format!(
                    "peerFin other_fin: FIN on a row keeping a FIN ({st})"
                ));
            } else if wnd == 0 {
                classes.push(format!("peerFin other_fin: zero-window FIN ({st})"));
            } else if qi.recv.fin {
                classes.push(format!(
                    "peerFin other_fin (A): FIN taken in order{} ({st})",
                    if urg { ", URG" } else { "" }
                ));
            } else if fin_at >= pi.recv.edge {
                classes.push(format!(
                    "peerFin other_fin (B): FIN at or past the edge ({st})"
                ));
            } else {
                classes.push(format!("peerFin other_fin (C): FIN held ({st})"));
            }
            if pi.state == State::FinWait1 && pi.send.una == pi.send.iss {
                classes.push("peerFin other_fin: FIN-WAIT-1 at SND.UNA = ISS".to_owned());
            }
        } else if text > 0 && kept {
            let in_order_new = pos <= pi.recv.next && pi.recv.next - pos < text;
            let reaches = qi.recv.fin;
            if !in_order_new || reaches {
                classes.push(format!(
                    "dataQuiet other_go: text on a kept FIN outside TailGeometry ({st}{})",
                    if reaches {
                        ", reaches the FIN"
                    } else if pos > pi.recv.next {
                        ", ahead"
                    } else {
                        ", old"
                    }
                ));
            } else {
                classes.push(format!(
                    "dataQuiet: text on a kept FIN inside TailGeometry ({st})"
                ));
            }
        } else if text > 0 {
            classes.push(format!("receive: text, no kept FIN ({st})"));
        } else {
            classes.push(format!("receive: no text ({st})"));
        }
        let tag = classes.join(" + ");
        let what = |c: &str| {
            format!(
                "{at}: {c}; [{tag}] seq {pos} text {text} fin {fin} urg {urg} acceptable {acceptable}; before {:?} next {} edge {} fin {} early_fin {} runs {:?}; after {:?} next {} fin {} early_fin {} runs {:?} ack_owed {} unacked {} ack timer {}",
                pi.state,
                pi.recv.next,
                pi.recv.edge,
                pi.recv.fin,
                pi.recv_cold.early_fin,
                p.early.iter().map(|r| (r.start, r.end)).collect::<Vec<_>>(),
                qi.state,
                qi.recv.next,
                qi.recv.fin,
                qi.recv_cold.early_fin,
                q.early.iter().map(|r| (r.start, r.end)).collect::<Vec<_>>(),
                qi.ack_owed,
                qi.recv.unacknowledged,
                qi.timers.ack
            )
        };
        for c in &classes {
            r.hit(&format!("class: {c}"));
        }
        // The model RCV.NXT: the old one moved over the held runs and the
        // segment's text inside the window.
        // Text past the earliest FIN offered (kept, or this segment's) is
        // not part of the stream.
        let fin_at = if fin { Some(pos + text) } else { None };
        let kept_at = if kept {
            Some(pi.recv_cold.early_fin)
        } else {
            None
        };
        let stream_end = [fin_at, kept_at]
            .into_iter()
            .flatten()
            .min()
            .unwrap_or(u64::MAX);
        let lo = pos.max(pi.recv.next);
        let hi = (pos + text).min(pi.recv.edge).min(stream_end);
        let mut next = pi.recv.next;
        if !pi.recv.fin {
            let mut runs: Vec<(u64, u64)> = p.early.iter().map(|r| (r.start, r.end)).collect();
            if hi > lo {
                runs.push((lo, hi));
            }
            runs.sort();
            for (a, b) in runs {
                if a <= next && b > next {
                    next = b.min(stream_end);
                }
            }
        }
        // The FIN joins when it is the next position and inside the window.
        let mut taken = pi.recv.fin;
        if !taken {
            for f in [fin_at, kept_at].into_iter().flatten() {
                if f == next
                    && f < pi.recv.edge.max(next + 1)
                    && (f < pi.recv.edge || kept_at == Some(f))
                {
                    taken = true;
                }
            }
        }
        let next_after = if taken && !pi.recv.fin {
            next + 1
        } else {
            next
        };
        for c in &classes {
            r.check(&format!("{c}: RCV.NXT"), qi.recv.next == next_after, || {
                what(&format!("model RCV.NXT {next_after}"))
            });
            r.check(&format!("{c}: FIN taken"), qi.recv.fin == taken, || {
                what(&format!("model FIN taken {taken}"))
            });
            // The state move of a taken FIN.
            if taken && !pi.recv.fin {
                let fin_acked = match qi.send.fin {
                    Fin::Sent(f) => qi.send.una > f,
                    _ => false,
                };
                let ok = match pi.state {
                    State::Established => qi.state == State::CloseWait,
                    State::FinWait1 => {
                        qi.state
                            == if fin_acked {
                                State::TimeWait
                            } else {
                                State::Closing
                            }
                    }
                    State::FinWait2 => qi.state == State::TimeWait,
                    _ => true,
                };
                r.check(&format!("{c}: state move"), ok, || what("state"));
            }
            // ReceiveQueueOk: held positions at or past RCV.NXT, before a FIN.
            let fin_bound = [fin_at, kept_at].into_iter().flatten().min();
            let held_ok = q
                .early
                .iter()
                .all(|run| run.start >= qi.recv.next && fin_bound.is_none_or(|f| run.end <= f + 1));
            if qi.state != State::TimeWait {
                r.check(&format!("{c}: held queue"), held_ok, || what("held runs"));
            }
            // An arrival that moves RCV.NXT owes an ACK (owed_sync, ack_allowance).
            if qi.recv.next > pi.recv.next && qi.state != State::TimeWait {
                r.check(
                    &format!("{c}: ACK owed"),
                    qi.ack_owed || (qi.recv.unacknowledged > 0 && qi.timers.ack != FAR),
                    || what("no ACK owed"),
                );
            }
            if qi.timers.ack != FAR && four(qi.state) && qi.state != State::SynSent {
                r.check(
                    &format!("{c}: ack_timer_unacked"),
                    qi.recv.unacknowledged > 0,
                    || what("ack timer with nothing unacknowledged"),
                );
            }
        }
    }

    /// The clauses that hold after every step.
    fn always(&mut self, m: &mut Model, q: &Snap, at: &str) {
        let qi = &q.inc;
        if !four(qi.state) {
            return;
        }
        if let Some((th, first, _)) = &m.tim_obl {
            let c = &qi.congestion;
            if c.cwnd <= c.mss && (!first || c.ssthresh <= *th) {
                m.tim_obl = None;
            }
        }
        if let Some((pcs, _)) = &m.ack_obl {
            if qi.congestion.cwnd <= *pcs {
                m.ack_obl = None;
            }
        }
        // Pass 29 item 2: an owed .ack n or .ackData reply implies a
        // positive ACK allowance.
        if m.owed.iter().any(|o| o.is_ack()) {
            self.report.check(
                "owed ACK reply -> 0 < ackAllowance (row-emit Pass 29 item 2)",
                m.allow.0 > 0,
                || {
                    format!(
                        "{at}: owed {:?} allowance {:?} {:?} ack_owed {}",
                        m.owed, m.allow, qi.state, qi.ack_owed
                    )
                },
            );
        }
        // ack_allowance_sync, the window disjunct restated on the actual
        // offer (CLAUDE 17:27 item 1): kept < wndScaled(window_offered).
        if qi.state != State::SynSent {
            let r = &mut *self.report;
            r.check(
                "ack_allowance_sync (unacknowledged <= allowance)",
                u64::from(qi.recv.unacknowledged) <= m.allow.0,
                || {
                    format!(
                        "{at}: unacked {} allowance {:?}",
                        qi.recv.unacknowledged, m.allow
                    )
                },
            );
            if m.allow.1 {
                r.check(
                    "ack_allowance_sync (ACK sent since -> unacknowledged = 0)",
                    qi.recv.unacknowledged == 0,
                    || {
                        format!(
                            "{at}: unacked {} allowance {:?}",
                            qi.recv.unacknowledged, m.allow
                        )
                    },
                );
            }
            if qi.ack_owed {
                let shift = u32::from(qi.agreed.receive_shift);
                let scaled = (q.offer >> shift).min(65535) << shift;
                let kept = qi.recv.edge.saturating_sub(qi.recv.next);
                let wnd = kept < scaled;
                let ok = m.allow.0 > 0 || !m.owed.is_empty() || wnd;
                if m.allow.0 == 0 && m.owed.is_empty() {
                    r.hit("ack_allowance_sync (ack_owed, window disjunct needed)");
                }
                r.check(
                    "ack_allowance_sync (ack_owed -> allowance / owed / kept < wndScaled offer)",
                    ok,
                    || {
                        format!(
                            "{at}: {:?} allowance {:?} owed {:?} kept {kept} offer {} scaled {scaled} shift {shift} unacked {}",
                            qi.state, m.allow, m.owed, q.offer, qi.recv.unacknowledged
                        )
                    },
                );
            }
        }
        // RowRecovery limited_sync's DupIdle.
        if qi.send.una == qi.send.max {
            self.report.check(
                "RowRecovery.DupIdle (dupAcks = 0 when SND.UNA = SND.MAX)",
                m.dup == 0,
                || {
                    format!(
                        "{at}: dupAcks {} una = max {} {:?}",
                        m.dup, qi.send.una, qi.state
                    )
                },
            );
        }
        self.karn(m, q, at, false);
    }

    /// `RowRecovery.KarnUnsampled` and `karn_sync`.
    fn karn(&mut self, m: &Model, q: &Snap, at: &str, emit: bool) {
        let qi = &q.inc;
        let r = &mut *self.report;
        if !four(qi.state) {
            return;
        }
        let k = &qi.karn;
        let tag = if emit { " after an emit" } else { "" };
        if qi.agreed.stamps == Stamps::Off {
            for &i in &m.karn_pending {
                let e = &m.evs[i];
                let mut ok = k.active;
                for y in e.start.max(qi.send.una)..e.end.min(qi.send.max) {
                    if y < k.seq && !e.occupies(k.seq.wrapping_sub(1)) {
                        ok = false;
                    }
                }
                r.check(&format!("RowRecovery.KarnUnsampled{tag}"), ok, || {
                    format!(
                        "{at}: send {}..{} at {} pending, karn active {} seq {} sent_at {}; una {} max {} {:?}",
                        e.start, e.end, e.t, k.active, k.seq, k.sent_at, qi.send.una, qi.send.max, qi.state
                    )
                });
                // karn_sync's second clause: no inactive marker over a pending
                // send that still occupies an outstanding position.
                if !k.active {
                    let occupied = (e.start.max(qi.send.una)..e.end.min(qi.send.max))
                        .next()
                        .is_some();
                    r.check(&format!("EmitTouchedResidual.karn_sync (inactive){tag}"), !occupied, || {
                        format!("{at}: send {}..{} at {} pending with the marker off; una {} max {}", e.start, e.end, e.t, qi.send.una, qi.send.max)
                    });
                }
            }
        }
        if k.active {
            let found = m.evs.iter().any(|e| {
                e.kind == EvKind::Sent
                    && e.stream
                    && e.t == k.sent_at
                    && e.occupies(k.seq.wrapping_sub(1))
            });
            r.check(
                &format!("EmitTouchedResidual.karn_sync (active){tag}"),
                qi.send.una < k.seq && k.seq <= qi.send.max && found,
                || {
                    format!(
                        "{at}: marker seq {} sent_at {} found {found}; una {} max {}",
                        k.seq, k.sent_at, qi.send.una, qi.send.max
                    )
                },
            );
        }
        let _ = KeepAlive::No;
        let _ = Sack::Off;
    }
}

/// Logs a send of `flags`, `seq`, `text` by the row `pi` (after: `qi`);
/// `wire`: whether it carries Timestamps, its lifted ACK and the window it
/// announces, when the segment is known.
#[allow(clippy::too_many_arguments)]
fn log_send(
    m: &mut Model,
    pi: &Incarnation,
    qi: &Incarnation,
    flags: u8,
    seq: u64,
    text: u64,
    now: u64,
    wire: Option<(bool, u64, u64)>,
) {
    let has = |f: u8| flags & f != 0;
    let syn = has(F_SYN);
    let fin = has(F_FIN);
    let rst = has(F_RST);
    let ack = has(F_ACK);
    let end1 = seq + text + u64::from(syn) + u64::from(fin);
    let s = Seg {
        flags,
        seq: crate::wire(seq),
        text: text as usize,
        ..Seg::default()
    };
    let ka = keepalive_form(pi, &s);
    let bare = ack && !syn && !fin && !rst && text == 0 && !ka;
    let stream = !rst && !ka;
    let retransmits = stream && seq < pi.send.max && pi.send.una < end1;
    // owedStep on a sent segment (not a reset): it discharges the first
    // owed reply and every queued one that reply coalesces.
    if !rst && !m.owed.is_empty() {
        let h = m.owed.remove(0);
        let sack = wire.map_or(pi.recv.next, |w| w.1);
        m.owed.retain(|q| {
            let co = match h {
                Owed::Ack(_) | Owed::AckData => q.is_ack(),
                Owed::SynAck => match *q {
                    Owed::Ack(n) => syn && ack && !fin && n <= sack,
                    _ => false,
                },
                Owed::Rst => false,
            };
            !co
        });
    }
    let mut e = Ev::new(EvKind::Sent, now, qi.send.una, qi.send.max.max(end1));
    e.start = seq;
    e.end = end1;
    e.stream = stream;
    e.retransmits = retransmits;
    e.syn = syn;
    e.za = qi.send.window == 0 && qi.send.una > qi.send.iss;
    m.evs.push(e);
    let idx = m.evs.len() - 1;
    if stream && end1 > seq {
        if retransmits {
            m.karn_event();
        } else {
            m.karn_pending.push(idx);
        }
    }
    if syn && !ack {
        m.our_initial_syn = true;
    }
    if syn && ack {
        m.synack_sent = true;
    }
    if ka {
        m.last_ka = Some(now);
    }
    if let Some((ts, ack_l, announced)) = wire {
        if syn {
            m.our_syn_ts |= ts;
        }
        if ack {
            m.pend_ack.retain(|&qn| qn > ack_l);
            m.sent_acks = m
                .sent_acks
                .iter()
                .filter_map(|&x| remaining(ack_l, x))
                .collect();
            m.sent_acks.push((ack_l, announced));
        }
    }
    if bare {
        m.allow = (m.allow.0.saturating_sub(1), true);
    } else if ack && !syn && !ka {
        m.allow = (0, true);
    }
    if ack && !syn {
        m.reads_at_ack = Some(m.reads);
    }
    // tsAfterSend: an ACK advances Last.ACK.sent.
    if ack && !rst {
        let a = wire.map_or(crate::wire(pi.recv.next), |w| crate::wire(w.1));
        if let Some(t) = m.ts.as_mut() {
            t.2 = a;
        }
    }
}

/// `remainingWindow n w`.
fn remaining(n: u64, w: (u64, u64)) -> Option<(u64, u64)> {
    if w.0 <= n {
        let used = n - w.0;
        if used < w.1 {
            Some((n, w.1 - used))
        } else {
            None
        }
    } else {
        Some(w)
    }
}

/// Checks every `.trace` file under `dir`.
pub fn check_dir(dir: &Path, report: &mut Report) {
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .expect("FALSIFY_TRACES")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            check_dir(&path, report);
            continue;
        }
        if path.extension().is_none_or(|e| e != "trace") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        check_text(&name, &text, report);
    }
}

/// Replays one trace and checks it.
pub fn check_text(name: &str, text: &str, report: &mut Report) {
    report.traces += 1;
    let mut c = Checker {
        report: &mut *report,
        name: name.to_owned(),
        pre: Vec::new(),
        pre_prepared: None,
        pre_plan: (0, 0, 0),
        models: Vec::new(),
        ts_off: BTreeMap::new(),
        isn_off: BTreeMap::new(),
    };
    let got = replay_observed(text, &mut c);
    report.lines += got.lines as u64;
    report.replayed += got.same as u64;
    if let Some((n, rec, again)) = got.differs {
        let short = |s: &str| s.chars().take(120).collect::<String>();
        report.differs.push(format!(
            "{name} line {n}: {} | {}",
            short(&rec),
            short(&again)
        ));
    }
}

impl Report {
    fn merge(&mut self, o: Self) {
        self.traces += o.traces;
        self.lines += o.lines;
        self.replayed += o.replayed;
        for (k, s) in o.stats {
            let t = self.stats.entry(k).or_default();
            t.premise += s.premise;
            t.fail += s.fail;
            for f in s.first {
                if t.first.len() < 5 {
                    t.first.push(f);
                }
            }
        }
        for d in o.differs {
            if self.differs.len() < 200 {
                self.differs.push(d);
            }
        }
    }
}

static REPORT: Mutex<Option<Report>> = Mutex::new(None);

fn dump() -> bool {
    static DUMP: OnceLock<bool> = OnceLock::new();
    *DUMP.get_or_init(|| std::env::var_os("FALSIFY_DUMP").is_some())
}

fn out_path() -> Option<&'static PathBuf> {
    static OUT: OnceLock<Option<PathBuf>> = OnceLock::new();
    OUT.get_or_init(|| std::env::var_os("FALSIFY_OUT").map(PathBuf::from))
        .as_ref()
}

/// Whether a host's trace goes to the checker (`FALSIFY_OUT` names the
/// report) instead of a file.
#[must_use]
pub fn active() -> bool {
    out_path().is_some()
}

/// Checks a host's trace as the host is dropped, adds it to the run's
/// report and writes the report to `FALSIFY_OUT`.
pub fn take(name: &str, text: &str) {
    let mut local = Report::default();
    check_text(name, text, &mut local);
    let mut g = REPORT
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let r = g.get_or_insert_with(Report::default);
    r.merge(local);
    if let Some(out) = out_path() {
        let tmp = out.with_extension("tmp");
        if std::fs::write(&tmp, r.text()).is_ok() {
            let _ = std::fs::rename(&tmp, out);
        }
    }
}

impl Checker<'_> {
    /// The `hsend` clauses the first pass did not check (`SendOk`: Encodes,
    /// the IP size limits, PathMtuSendOk's size, RcvNxtOk, ReplyOk of the
    /// owed head, the Timestamps values, SackOptionOk) and the
    /// `hstream_obl` fields `push_new` and `first_syn_isn`, on a row's
    /// emit (not a reset), before it is logged.
    fn hsend_rest(&mut self, m: &Model, p: &Snap, q: &Snap, s: &Seg, now: u64, at: &str) {
        let pi = &p.inc;
        let qi = &q.inc;
        let syn = s.has(F_SYN);
        let fin = s.has(F_FIN);
        let ack = s.has(F_ACK);
        let seq = lift_seq(pi.send.una, s.seq);
        let text = s.text as u64;
        let ka = keepalive_form(pi, s);
        let what = |c: &str| {
            format!(
                "{at}: {c}; {:?} seq {seq} text {text} flags {:#x} una {} nxt {} max {} iss {} rcv {} ack {} now {now}",
                pi.state,
                s.flags,
                pi.send.una,
                pi.send.next,
                pi.send.max,
                pi.send.iss,
                pi.recv.next,
                s.ack
            )
        };
        let net = pi.ends.network;
        let r = &mut *self.report;
        // Encodes: the octets decode (TcpProtoSpec.decode: lengths, Data
        // Offset, checksum over the pseudo-header, options) to the segment.
        let dec = segment::decode(&net, &s.raw);
        r.check(
            "RowEmitMinimalStep.hsend Encodes (decode: lengths, offset, checksum, options)",
            dec.is_ok(),
            || what(&format!("{:?}", dec.as_ref().err())),
        );
        if let Ok(d) = &dec {
            let f = &d.fields;
            r.check(
                "RowEmitMinimalStep.hsend Encodes (fields read back)",
                f.source_port == s.sport
                    && f.destination_port == s.dport
                    && f.sequence == s.seq
                    && f.acknowledgment == s.ack
                    && f.window == s.window,
                || what("fields"),
            );
        }
        // IP size limits: maxSegmentLen and MMS_S (pathLimit: the path's
        // MTU less the IP header, native path_mss + 20 once reduced).
        let max_len = match net {
            Network::V4 { .. } => 65535 - 20,
            _ => 65535,
        };
        r.check(
            "RowEmitMinimalStep.hsend IP size (bytes <= maxSegmentLen)",
            s.raw.len() <= max_len,
            || what(&format!("bytes {}", s.raw.len())),
        );
        let pm = pi.send_cold.path_mss;
        if pm == FAR {
            r.hit("hsend IP size: no path reduction (pathLimit initial)");
        } else {
            r.check(
                "RowEmitMinimalStep.hsend IP size / PathMtuSendOk (bytes <= pathLimit)",
                s.raw.len() as u64 <= pm + 20,
                || what(&format!("bytes {} path_mss {pm}", s.raw.len())),
            );
        }
        // RcvNxtOk: an ACK field is RCV.NXT once the peer's SYN is known.
        if ack && m.peer_syn {
            r.check(
                "RowEmitMinimalStep.hsend RcvNxtOk (SEG.ACK = RCV.NXT)",
                s.ack == crate::wire(pi.recv.next),
                || what("ACK field"),
            );
        }
        // ReplyOk of the owed head (SendRules' owedReplies clause).
        if let Some(&h) = m.owed.first() {
            let ack_l = lift_seq(pi.recv.next, s.ack);
            let (key, ok) = match h {
                Owed::Ack(n) => (
                    "RowEmitMinimalStep.hsend ReplyOk (.ack n head)",
                    ack && !syn && n <= ack_l && s.ack == crate::wire(pi.recv.next),
                ),
                Owed::AckData => (
                    "RowEmitMinimalStep.hsend ReplyOk (.ackData head)",
                    ack && !syn && seq == pi.send.max && s.ack == crate::wire(pi.recv.next),
                ),
                Owed::SynAck => (
                    "RowEmitMinimalStep.hsend ReplyOk (.synAck head)",
                    syn && ack && !fin,
                ),
                Owed::Rst => ("RowEmitMinimalStep.hsend ReplyOk (.rst head)", false),
            };
            r.check(key, ok, || {
                what(&format!(
                    "owed {:?}; last owing arrival {}",
                    m.owed, m.last_demand
                ))
            });
        }
        // Timestamps values: TSval = the clock plus the connection's offset
        // (cfg.tsValue net ports t), the same offset for the same ends;
        // TSecr = TS.Recent of tsState (none: a crossing SYN,ACK only).
        if let Some((tv, te)) = s.ts {
            let off = tv.wrapping_sub(crate::wire(now));
            r.check(
                "RowEmitMinimalStep.hsend TSval = clock + ts_offset",
                off == pi.send_cold.ts_offset,
                || {
                    what(&format!(
                        "TSval {tv} offset {off} row offset {}",
                        pi.send_cold.ts_offset
                    ))
                },
            );
            let key = format!("{:?} {} {}", net, pi.ends.local_port, pi.ends.remote_port);
            match self.ts_off.get(&key) {
                Some(&o) => r.check(
                    "RowEmitMinimalStep.hsend TSval offset fixed per ends (tsValue net ports)",
                    o == off,
                    || what(&format!("offset {off} earlier {o}")),
                ),
                None => {
                    self.ts_off.insert(key, off);
                }
            }
            if ack {
                match m.ts {
                    Some((recent, _, _)) => r.check(
                        "RowEmitMinimalStep.hsend TSecr = TS.Recent (tsState)",
                        te == recent,
                        || {
                            what(&format!(
                                "TSecr {te} TS.Recent {recent} native ts_recent {}",
                                pi.ts_recent
                            ))
                        },
                    ),
                    None if m.ts_unknown || !m.peer_syn => {
                        r.hit("hsend TSecr: tsState not followed (crossing, or no handshake in the trace)");
                    }
                    None => r.check(
                        "RowEmitMinimalStep.hsend TSecr with no tsState (crossing SYN,ACK only)",
                        syn && ack,
                        || what(&format!(
                                "no tsState; peer SYN TS {:?} stamps {:?} ts_recent {} our SYN TS {}",
                                m.peer_syn_ts, pi.agreed.stamps, pi.ts_recent, m.our_syn_ts
                            )),
                    ),
                }
            }
        }
        // SackOptionOk.
        if !s.sack_blocks.is_empty() {
            let mut runs: Vec<(u64, u64)> = p.early.iter().map(|r| (r.start, r.end)).collect();
            runs.sort_unstable();
            let held = |y: u64| runs.iter().any(|&(a, b)| a <= y && y < b);
            let covered = |l: u64, e: u64| {
                let mut at = l;
                for &(a, b) in &runs {
                    if a <= at && at < b {
                        at = b;
                    }
                }
                at >= e
            };
            let ack_l = lift_seq(pi.recv.next, s.ack);
            let mut first_std = false;
            for (k, &(l, e)) in s.sack_blocks.iter().enumerate() {
                let l = lift_seq(pi.recv.next, l);
                let e = lift_seq(pi.recv.next, e);
                let std_ok = l < e && ack_l < l && covered(l, e) && !held(l - 1) && !held(e);
                if k == 0 {
                    first_std = std_ok;
                }
                let ok = std_ok
                    || (k == 0
                        && l < e
                        && m.last_rx.is_some_and(|(a, b, _, _)| a <= l && e <= b)
                        && (e <= ack_l || (ack_l < l && covered(l, e))));
                r.check("RowEmitMinimalStep.hsend SackOptionOk (blocks)", ok, || {
                    what(&format!(
                        "block {k} {l}..{e} ack {ack_l} runs {runs:?} last rx {:?}",
                        m.last_rx
                    ))
                });
            }
            if first_std {
                if let Some((_, _, false, Some((a, b)))) = m.last_rx {
                    let (l, e) = s.sack_blocks[0];
                    let l = lift_seq(pi.recv.next, l);
                    let e = lift_seq(pi.recv.next, e);
                    let lo = a.max(ack_l);
                    if lo < b {
                        r.check(
                            "RowEmitMinimalStep.hsend SackOptionOk (first block holds the trigger)",
                            l <= lo && b <= e,
                            || {
                                what(&format!(
                                    "first {l}..{e} trigger's new positions {a}..{b} ack {ack_l}"
                                ))
                            },
                        );
                    }
                }
            }
        }
        // hstream_obl.push_new: new octets and nothing queued after the send
        // (pushFlags false): PSH.
        if text > 0 && !ka && seq + text > pi.send.max {
            let data_start = qi.send.una.max(qi.send.iss + 1);
            let data_sent = qi.send.max.saturating_sub(data_start) as usize;
            if q.send_len <= data_sent {
                r.check(
                    "RowEmitMinimalStep.hstream_obl push_new (PSH when the queue empties)",
                    s.flags & 0x08 != 0,
                    || what(&format!("buffer {} sent {data_sent}", q.send_len)),
                );
            }
        }
        // hstream_obl.first_syn_isn: the first SYN of an incarnation (no ISS
        // yet) sits at isnClock t + isnOffset net ports.
        if syn && !m.our_initial_syn && !m.synack_sent {
            let off = s.seq.wrapping_sub((now as u32).wrapping_mul(250));
            let key = format!("{:?} {} {}", net, pi.ends.local_port, pi.ends.remote_port);
            match self.isn_off.get(&key) {
                Some(&o) => r.check(
                    "RowEmitMinimalStep.hstream_obl first_syn_isn (ISN = clock + offset of the ends)",
                    o == off,
                    || what(&format!("offset {off} earlier {o} state {:?}", pi.state)),
                ),
                None => {
                    self.isn_off.insert(key, off);
                }
            }
        }
    }
}

/// The end of the data sent (`data_end`: SND.MAX less a FIN sent), at
/// least ISS + 1: `lastReductionOffset`'s `sentNew` as a position.
fn data_end(inc: &Incarnation) -> u64 {
    let end = if matches!(inc.send.fin, Fin::Sent(_)) {
        inc.send.max.saturating_sub(1)
    } else {
        inc.send.max
    };
    end.max(inc.send.iss + 1)
}

// ---------------------------------------------------------------------
// Pass 3: the hstream_obl fields not checked before (timResend_new, r1_ok,
// r2_new, congRec_new_pmtu, eceTim_new, ecnResp_new, cwndRed_new_*,
// open_refused, recovery_round_ok, lossRec7_ok, sendData_new) and the
// IP size clause's initial path limit.

/// `len` octets of the row's send ring from `from` places past its start.
fn ring_octets(row: &Row, from: usize, len: usize) -> Vec<u8> {
    let st: &[u8] = row.send_buffer.storage.as_ref();
    let cap = st.len();
    if cap == 0 {
        return Vec::new();
    }
    (0..len)
        .map(|k| st[(row.send_buffer.start + from + k) % cap])
        .collect()
}

/// Inserts `[a, b)` into the sorted disjoint intervals `cov`, merging.
fn insert_merged(cov: &mut Vec<(u64, u64)>, iv: (u64, u64)) {
    let (mut a, mut b) = iv;
    let mut out = Vec::with_capacity(cov.len() + 1);
    let mut placed = false;
    for &(l, r) in cov.iter() {
        if r < a {
            out.push((l, r));
        } else if b < l {
            if !placed {
                out.push((a, b));
                placed = true;
            }
            out.push((l, r));
        } else {
            a = a.min(l);
            b = b.max(r);
        }
    }
    if !placed {
        out.push((a, b));
    }
    *cov = out;
}

/// Whether `[lo, hi)` is covered by the union of `cov`.
fn covered_by(cov: &[(u64, u64)], lo: u64, hi: u64) -> bool {
    let mut v: Vec<(u64, u64)> = cov.to_vec();
    v.sort_unstable();
    let mut at = lo;
    for (a, b) in v {
        if a <= at && at < b {
            at = b;
        }
        if at >= hi {
            return true;
        }
    }
    at >= hi
}

impl Checker<'_> {
    /// A retransmission timer expiry (the `.timerExpired` entry), before
    /// the step's emit.
    fn p3_expiry(&mut self, m: &mut Model, p: &Snap, q: &Snap, now: u64, at: &str) {
        let pi = &p.inc;
        let w = &mut m.p3;
        // timResend_new: the expiry with a position outstanding, SACK seen.
        w.rto_resend = (pi.send.una < pi.send.max && w.sack_rx).then(|| {
            (
                pi.send.max,
                Vec::new(),
                format!(
                    "{at}: expiry una {} nxt {} {:?}",
                    pi.send.una, pi.send.max, pi.state
                ),
            )
        });
        // R1/R2: the timeouts of SND.UNA in this stall.
        if pi.send.una < pi.send.max {
            if w.stall_una == Some(pi.send.una) {
                w.timeouts += 1;
            } else {
                w.stall_una = Some(pi.send.una);
                w.timeouts = 1;
                w.r1_report = false;
                w.advice = false;
            }
        }
        if q.inc.retrans.negative_advice_owed {
            w.advice = true;
        }
        // The R1 report this expiry raises (before the step's resend): the
        // native raises it once per stall (`r1_advised`), queued pending or
        // not.
        if q.inc.retrans.r1_advised && !pi.retrans.r1_advised && q.reports_on {
            w.r1_report = true;
        }
        // lossEpisode: an expiry ends the episode.
        w.episode = None;
        w.rounds.clear();
        w.last_red = Some(data_end(pi));
        if let Some((d, _)) = &w.ece_hold {
            if now >= *d {
                w.ece_hold = None;
            }
        }
        // cwndRed_new_tim: an expiry on an established connection after ECT.
        if synchronized(pi.state) && pi.send.una > pi.send.iss && w.ect_ever {
            let k = if pi.send.una == pi.send.max {
                "tim-idle"
            } else if pi.send.window == 0 && pi.send.max - pi.send.una == 1 {
                "tim-zw1"
            } else if pi.send.window == 0 {
                "tim-zw"
            } else {
                "tim"
            };
            w.red = Some((
                k,
                format!(
                    "{at}: expiry, una {} max {} snd.wnd {} cwr_owed {}->{}",
                    pi.send.una, pi.send.max, pi.send.window, pi.ecn.cwr_owed, q.inc.ecn.cwr_owed
                ),
            ));
        }
    }

    /// A row's emit (not a reset), before it is logged.
    #[allow(clippy::too_many_lines)]
    fn p3_emit(&mut self, m: &mut Model, p: &Snap, q: &Snap, s: &Seg, now: u64, at: &str) {
        let pi = &p.inc;
        let qi = &q.inc;
        let r = &mut *self.report;
        let syn = s.has(F_SYN);
        let fin = s.has(F_FIN);
        let ack = s.has(F_ACK);
        let seq = lift_seq(pi.send.una, s.seq);
        let text = s.text as u64;
        let end1 = seq + text + u64::from(syn) + u64::from(fin);
        let ka = keepalive_form(pi, s);
        let stream = !ka;
        let first = seq + u64::from(syn);
        let new_data = text > 0 && first + text > pi.send.max && stream;
        let probe = pi.send.window == 0;
        let what = |c: &str| {
            format!(
                "{at}: {c}; {:?} seq {seq} text {text} flags {:#x} una {} nxt {} max {} iss {} wnd {} cwnd {} ssthresh {} mss {} now {now}",
                pi.state,
                s.flags,
                pi.send.una,
                pi.send.next,
                pi.send.max,
                pi.send.iss,
                pi.send.window,
                pi.congestion.cwnd,
                pi.congestion.ssthresh,
                pi.congestion.mss
            )
        };
        // IP size: the initial path limit (1480 IPv4, 1240 IPv6) before any
        // reduction; DF is the constant `send_of_with` sets.
        if pi.send_cold.path_mss == FAR {
            let limit = match pi.ends.network {
                Network::V4 { .. } => 1480,
                _ => 1240,
            };
            r.check(
                "RowEmitMinimalStep.hsend IP size / PathMtuSendOk (bytes <= initial pathLimit 1480 v4 / 1240 v6)",
                s.raw.len() <= limit,
                || what(&format!("bytes {} limit {limit}", s.raw.len())),
            );
            if pi.agreed.stamps == Stamps::On {
                r.hit(
                    "hsend PathMtuSendOk premise (Timestamps in force) at the initial path limit",
                );
            }
        }
        // timResend_new.
        if let Some((nxt0, cov, why)) = &mut m.p3.rto_resend {
            if stream
                && text > 0
                && first >= pi.send.una
                && first < pi.send.max
                && pi.send.una < *nxt0
            {
                let ok = covered_by(cov, pi.send.una, first);
                r.check("RowEmitMinimalStep.hstream_obl timResend_new", ok, || {
                    what(&format!(
                        "first {first} positions since the expiry {cov:?}; {why}"
                    ))
                });
            }
            if stream && end1 > seq {
                insert_merged(cov, (seq, end1));
            }
        }
        // r1_ok and r2_new: a send of SND.UNA outstanding.
        if stream && seq <= pi.send.una && pi.send.una < end1 && pi.send.una < pi.send.max {
            let w = &mut m.p3;
            if w.stall_una == Some(pi.send.una) {
                let zero = pi.send.window == 0;
                if w.timeouts >= 3 {
                    if zero {
                        r.hit(
                            "hstream_obl r1_ok: R1 reached in the zero-window regime (not checked)",
                        );
                    } else {
                        r.check(
                            "RowEmitMinimalStep.hstream_obl r1_ok (negative advice since the last send)",
                            w.advice,
                            || what(&format!("timeouts {}", w.timeouts)),
                        );
                        if p.reports_on {
                            r.check(
                                "RowEmitMinimalStep.hstream_obl r1_ok (excessive-retransmission report in the stall)",
                                w.r1_report,
                                || what(&format!("timeouts {}", w.timeouts)),
                            );
                        }
                    }
                }
                if w.timeouts >= 4 && !zero {
                    let r2 = if pi.send.una == pi.send.iss {
                        pi.retrans.r2_syn_ms
                    } else {
                        p.r2_ms
                    };
                    if r2 < FAR {
                        let origin = m
                            .stalled_since(pi.send.una)
                            .map_or(pi.retrans.una_since, |t| t.min(pi.retrans.una_since));
                        r.check(
                            "RowEmitMinimalStep.hstream_obl r2_new (R2 not reached)",
                            now < origin + r2,
                            || {
                                what(&format!(
                                    "timeouts {} origin {origin} r2 {r2}",
                                    m.p3.timeouts
                                ))
                            },
                        );
                    }
                }
            }
            m.p3.advice = false;
        }
        let w = &mut m.p3;
        // eceTim_new: new octets wait for the expiry.
        if new_data {
            if let Some((d, why)) = &w.ece_hold {
                r.check("RowEmitMinimalStep.hstream_obl eceTim_new", false, || {
                    what(&format!("held until an expiry at or past {d}; {why}"))
                });
            }
        }
        // cwndRed_new_*: the first new non-probe data after a reduction
        // carries CWR (the native sends CWR exactly when cwndReduced was
        // logged and not yet answered).
        if !syn && new_data && !probe {
            if let Some((k, why)) = w.red.take() {
                let key = match k {
                    "tim" => {
                        "RowEmitMinimalStep.hstream_obl cwndRed_new_tim (CWR on the first new data) [expiry with data outstanding, window open]"
                    }
                    "tim-zw1" => {
                        "RowEmitMinimalStep.hstream_obl cwndRed_new_tim (CWR on the first new data) [expiry with SND.WND = 0, the probe octet outstanding]"
                    }
                    "tim-zw" => {
                        "RowEmitMinimalStep.hstream_obl cwndRed_new_tim (CWR on the first new data) [expiry with SND.WND = 0, more than one octet outstanding]"
                    }
                    "tim-idle" => {
                        "RowEmitMinimalStep.hstream_obl cwndRed_new_tim (CWR on the first new data) [expiry with nothing outstanding: a deferred first send]"
                    }
                    "ece" => {
                        "RowEmitMinimalStep.hstream_obl cwndRed_new_ece (CWR on the first new data)"
                    }
                    _ => {
                        "RowEmitMinimalStep.hstream_obl cwndRed_new_cong (CWR on the first new data)"
                    }
                };
                r.check(key, s.flags & 0x80 != 0, || {
                    what(&format!("cwr_owed {}; {why}", pi.ecn.cwr_owed))
                });
            }
        }
        if stream && text > 0 {
            let c = &pi.congestion;
            if let Some((cb, sb, idle, why)) = w.ecn_obl.take() {
                r.check(
                    if idle {
                        "RowEmitMinimalStep.hstream_obl ecnResp_new [ECE with nothing outstanding]"
                    } else {
                        "RowEmitMinimalStep.hstream_obl ecnResp_new [ECE with data outstanding]"
                    },
                    c.cwnd <= cb && c.ssthresh <= sb,
                    || what(&format!("bounds cwnd <= {cb} ssthresh <= {sb}; {why}")),
                );
            }
            if let Some((c0, why)) = w.pmtu_obl.take() {
                r.check(
                    "RowEmitMinimalStep.hstream_obl congRec_new_pmtu",
                    false,
                    || what(&format!("no congestion record since; before {c0:?}; {why}")),
                );
            }
        }
        // sendData_new: new octets are the application's, in order.
        if new_data {
            if w.known {
                let base = pi.send.iss + 1;
                let mut ok = true;
                let mut followed = true;
                let mut bad = String::new();
                for k in 0..text {
                    let y = first + k;
                    if y < pi.send.max || y < base {
                        continue;
                    }
                    let idx = (y - base) as usize;
                    match w.stream.get(idx) {
                        Some(&o) => {
                            let got = s.raw[s.hlen + k as usize];
                            if got != o && ok {
                                ok = false;
                                bad = format!(
                                    "octet {y} (stream {idx}) sent {got:#x} written {o:#x}"
                                );
                            }
                        }
                        None => followed = false,
                    }
                }
                if followed {
                    r.check("RowEmitMinimalStep.hstream_obl sendData_new", ok, || {
                        what(&bad)
                    });
                } else {
                    r.hit("hstream_obl sendData_new: stream not followed past the octets seen written");
                }
            } else {
                r.hit("hstream_obl sendData_new: stream base unknown");
            }
        }
        // recovery_round_ok and lossRec7_ok.
        let seglen = s.seg_len();
        if stream && seglen > 0 {
            if let Some((_, segs)) = w.episode {
                let budget = (segs / 2).max(1);
                for rd in &mut w.rounds {
                    if rd.marker == w.marker {
                        rd.count += 1;
                        rd.starts.push(seq);
                        let (c, b) = (rd.count, rd.budget);
                        let a = &rd.at;
                        r.check(
                            "RowEmitMinimalStep.hstream_obl recovery_round_ok",
                            c <= b,
                            || what(&format!("round from {a}: {c} sends, budget {b}")),
                        );
                    }
                }
                // A round past its budget is reported: nothing more to check.
                w.rounds.retain(|rd| rd.count <= rd.budget);
                w.rounds.push(Round {
                    t: now,
                    rt: p.smoothed.unwrap_or(1000).max(1),
                    starts: Vec::from([seq]),
                    count: 1,
                    budget,
                    marker: w.marker,
                    at: at.to_owned(),
                });
                if w.rounds.len() > 4096 {
                    w.rounds.remove(0);
                }
            }
        }
        w.rec7.retain(|x| now < x.0);
        if stream && seglen > 0 && w.episode.is_some() {
            for x in &mut w.rec7 {
                x.1 += 1;
                let (c, b) = (x.1, x.2);
                let a = &x.3;
                r.check("RowEmitMinimalStep.hstream_obl lossRec7_ok", c <= b, || {
                    what(&format!(
                        "window from {a}: {c} sends within minRtt, budget {b}"
                    ))
                });
            }
            w.rec7.retain(|x| x.1 <= x.2);
        }
        if stream {
            if let (Some((_, segs)), Some(rtt)) = (w.episode, w.min_rtt) {
                w.rec7.push((
                    now + rtt,
                    u64::from(seglen > 0),
                    (segs / 2).max(1),
                    format!("{at} (min rtt {rtt}, segments {segs})"),
                ));
                if w.rec7.len() > 4096 {
                    w.rec7.remove(0);
                }
            }
        }
        // open_refused: an initial SYN after a refused active OPEN.
        if syn && !ack && !m.our_initial_syn {
            r.check(
                "hstream_obl open_refused (general: an initial SYN has an accepted active OPEN)",
                w.opened_active,
                || what("no accepted active OPEN in the incarnation"),
            );
            if w.refused_open {
                r.check(
                    "RowEmitMinimalStep.hstream_obl open_refused",
                    w.opened_active,
                    || what("refused active OPEN, none accepted"),
                );
            }
        }
        // ectEver after this send (tx_tos: fresh data, window open).
        if pi.agreed.ecn == crate::Ecn::On
            && text > 0
            && !syn
            && seq >= pi.send.max
            && pi.send.window > 0
        {
            w.ect_ever = true;
        }
        let _ = qi;
    }

    /// An arrival on the row, after the model's own updates.
    #[allow(clippy::too_many_arguments)]
    fn p3_arrive(
        &mut self,
        m: &mut Model,
        p: &Snap,
        q: &Snap,
        s: &Seg,
        now: u64,
        at: &str,
        processed: bool,
        loss: bool,
        sampled: bool,
    ) {
        let pi = &p.inc;
        let qi = &q.inc;
        let r = &mut *self.report;
        let ack = s.has(F_ACK);
        let segs_out = if !(loss && m.p3.episode.is_none()) {
            0
        } else {
            let mut v: Vec<u64> = m
                .evs
                .iter()
                .filter(|e| {
                    e.kind == EvKind::Sent
                        && e.stream
                        && e.end > e.start
                        && e.start.max(qi.send.una) < e.end.min(qi.send.max)
                })
                .map(|e| e.start)
                .collect();
            v.sort_unstable();
            v.dedup();
            v.len() as u64
        };
        let w = &mut m.p3;
        if s.sack > 0 {
            w.sack_rx = true;
            if processed {
                w.rto_resend = None;
            }
        }
        // The R1/R2 stall: SND.UNA moved, or a processed ACK in the
        // zero-window regime.
        if w.stall_una.is_some_and(|y| y != qi.send.una) || qi.send.una == qi.send.max {
            w.stall_una = None;
            w.timeouts = 0;
            w.r1_report = false;
            w.advice = false;
        }
        if processed
            && ack
            && (pi.send.window == 0 || qi.send.window == 0)
            && pi.send.una > pi.send.iss
        {
            w.timeouts = 0;
        }
        // RTT samples (minRttSample): Timestamps echo, or Karn's marker.
        if sampled {
            let sample = if pi.agreed.stamps == Stamps::On {
                s.ts.map(|(_, e)| {
                    u64::from(crate::wire(now).wrapping_sub(e.wrapping_sub(pi.send_cold.ts_offset)))
                })
            } else if pi.karn.active && now >= pi.karn.sent_at {
                Some(now - pi.karn.sent_at)
            } else {
                None
            };
            if let Some(x) = sample.filter(|&x| x < 1 << 31) {
                w.min_rtt = Some(w.min_rtt.map_or(x, |m0| m0.min(x)));
            }
        }
        // Recovery rounds end at an ACK covering a send of the round, or
        // after one round trip with SACK.
        let sack_on = pi.agreed.sack == Sack::On;
        let ack_l = lift_seq(pi.send.una, s.ack);
        let blocks: Vec<(u64, u64)> = s
            .sack_blocks
            .iter()
            .map(|&(l, e)| (lift_seq(pi.send.una, l), lift_seq(pi.send.una, e)))
            .collect();
        w.rounds.retain(|rd| {
            let covers = processed
                && ack
                && rd.starts.iter().any(|&y| {
                    pi.send.una <= y
                        && y < pi.send.max
                        && (y < qi.send.una
                            || (sack_on
                                && ack_l <= pi.send.max
                                && blocks.iter().any(|&(l, e)| {
                                    pi.send.una < l && e <= pi.send.max && l <= y && y < e
                                })))
                });
            let elapsed = sack_on && rd.t + rd.rt <= now;
            !(covers || elapsed)
        });
        // lossEpisode: an ACK of new data covering recover ends it; a loss
        // detection outside one starts one.
        if let Some((rec, _)) = w.episode {
            if qi.send.una >= rec && qi.send.una > pi.send.una {
                w.episode = None;
                w.rounds.clear();
            }
        }
        if loss && w.episode.is_none() {
            w.episode = Some((qi.send.max, segs_out));
            w.marker += 1;
            w.rounds.clear();
            w.last_red = Some(data_end(qi));
            r.hit("hstream_obl recovery_round_ok / lossRec7_ok: loss episodes opened");
        }
        // ECN-Echo.
        let reduced = w
            .last_red
            .is_some_and(|o| pi.send.una.max(pi.send.iss + 1) < o || data_end(pi) <= o);
        if processed
            && s.flags & 0x40 != 0
            && !s.has(F_SYN)
            && pi.agreed.ecn == crate::Ecn::On
            && !reduced
        {
            let pc = &pi.congestion;
            let flight = pi.send.max.saturating_sub(pi.send.una);
            let why = || {
                format!(
                    "{at}: ECE, cwnd {} ssthresh {} mss {} flight {flight} -> cwnd {} ssthresh {} mss {}",
                    pc.cwnd,
                    pc.ssthresh,
                    pc.mss,
                    qi.congestion.cwnd,
                    qi.congestion.ssthresh,
                    qi.congestion.mss
                )
            };
            if pc.cwnd <= pc.mss {
                r.hit("hstream_obl eceTim_new: trigger (ECE at cwnd <= SMSS)");
                w.ece_hold = Some((now + q.rto as u64, why()));
            }
            if synchronized(pi.state) && pi.send.una > pi.send.iss {
                let smss = qi.congestion.mss;
                let cb = if p.cubic {
                    (7 * flight / 10).max(smss)
                } else {
                    (pc.cwnd / 2).max(smss)
                };
                let sb = if p.cubic {
                    (7 * flight / 10).max(2 * smss)
                } else {
                    (flight / 2).max(2 * smss)
                };
                r.hit("hstream_obl ecnResp_new: trigger (ECE, not reduced this window)");
                w.ecn_obl = Some((cb, sb, flight == 0, why()));
                if pc.cwnd <= pc.mss && w.ect_ever {
                    w.red = Some(("ece", why()));
                }
            }
            w.last_red = Some(data_end(pi));
        }
    }

    /// Every step of a row, after the kind's own handling.
    #[allow(clippy::too_many_arguments)]
    fn p3_step(
        &mut self,
        m: &mut Model,
        p: &Snap,
        q: &Snap,
        i: usize,
        kind: Kind,
        line: &str,
        now: u64,
        at: &str,
        row: Option<&Row>,
        expired: bool,
    ) {
        let pi = &p.inc;
        let qi = &q.inc;
        let r = &mut *self.report;
        let w = &mut m.p3;
        // Active OPENs on this row: accepted or refused.
        let words: Vec<&str> = line.split(' ').collect();
        let answer = words
            .iter()
            .position(|x| *x == "=")
            .and_then(|k| words.get(k + 1).copied());
        let open_row = match words.first().copied() {
            Some("U") if words.get(2) == Some(&"open_active") => words.get(1),
            Some("connect") => words.get(1),
            Some("C") if words.get(4) == Some(&"oa") => words.get(5),
            _ => None,
        };
        if open_row.and_then(|x| x.parse::<usize>().ok()) == Some(i) {
            match answer {
                Some("ok" | "named") => w.opened_active = true,
                Some(_) => {
                    w.refused_open = true;
                    r.hit("hstream_obl open_refused: refused active OPEN on a live row");
                }
                None => {}
            }
        }
        // Octets the application wrote (sendStream).
        if kind == Kind::Other && q.send_len > p.send_len && q.send_start == p.send_start {
            if let Some(row) = row {
                w.stream
                    .extend(ring_octets(row, p.send_len, q.send_len - p.send_len));
            }
        } else if kind == Kind::Other && q.send_len > p.send_len {
            w.known = false;
        }
        if q.inc.retrans.r1_advised && !pi.retrans.r1_advised && q.reports_on {
            w.r1_report = true;
        }
        // cwndRed_new_cong: a congestion record lowering cwnd, not a
        // recovery deflation, after ECT (an expiry's is cwndRed_new_tim; an
        // emit's is the idle restart, `.idleRestart`).
        let (a, b) = (&pi.congestion, &qi.congestion);
        // (Only arrivals and ICMP lower cwnd by a `.congestion` record outside
        // an expiry: a pull or a call lowers it by the idle restart.)
        let cause = kind == Kind::Arrive || is_icmp(line);
        if cause && !expired && b.cwnd < a.cwnd && w.ect_ever {
            let deflation = kind == Kind::Arrive && a.recovery == Recovery::Fast;
            if deflation {
                r.hit(
                    "hstream_obl cwndRed_new_cong: cwnd lowered by a recovery deflation (excluded)",
                );
            } else {
                w.red = Some((
                    "cong",
                    format!(
                        "{at}: cwnd {} -> {} mss {} -> {} recovery {:?} -> {:?} cwr_owed {} -> {}",
                        a.cwnd,
                        b.cwnd,
                        a.mss,
                        b.mss,
                        a.recovery,
                        b.recovery,
                        pi.ecn.cwr_owed,
                        qi.ecn.cwr_owed
                    ),
                ));
            }
        }
        // congRec_new_pmtu: a path reduction below SMSS owes a congestion
        // record before the next data send.
        let (pm0, pm1) = (pi.send_cold.path_mss, qi.send_cold.path_mss);
        if pm1 < pm0 && four(qi.state) {
            let ts = if qi.agreed.stamps == Stamps::On {
                12
            } else {
                0
            };
            let cap = qi.agreed.send_mss.min(pm1).saturating_sub(ts);
            r.hit("hstream_obl congRec_new_pmtu: path reductions");
            if cap < a.mss {
                r.hit("hstream_obl congRec_new_pmtu: trigger (smssCap below SMSS)");
                w.pmtu_obl = Some((
                    (a.cwnd, a.ssthresh, a.mss),
                    format!("{at}: path {pm0} -> {pm1}, cap {cap} < mss {}", a.mss),
                ));
            }
        }
        if let Some((c0, _)) = &w.pmtu_obl {
            if *c0 != (b.cwnd, b.ssthresh, b.mss) {
                w.pmtu_obl = None;
            }
        }
        if let Some((cb, sb, _, _)) = &w.ecn_obl {
            if b.cwnd <= *cb && b.ssthresh <= *sb {
                w.ecn_obl = None;
            }
        }
        let _ = now;
    }
}

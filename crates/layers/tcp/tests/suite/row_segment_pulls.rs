//! Witnesses for the lemmas about one row emit (`RowEmitMinimalStep` fields, the
//! `EmitTouchedResidual` fields and `records_after`, each over one row emit:
//! the pre-emit row, the emitted segment, the post-emit row).
//!
//! Every pull of a row segment in the runs below is checked against every
//! lemma's native content, one labelled assertion group per lemma
//! (`check`). Runs, each under 16 option sets (Timestamps, ECN, SACK,
//! Reno/CUBIC): active and passive open, text both ways, orderly close from
//! either end, simultaneous close (CLOSING), simultaneous open (crossed SYNs),
//! a lost SYN, a lost SYN,ACK, a lost text segment (RTO; SACK repair when on),
//! a lost FIN, a zero window with probes, keep-alives, urgent text, and a
//! TIME-WAIT row taking a new SYN (RFC 6191).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::FireTimers;
use crate::common::Opens;
use crate::common::SendData;

use common::*;
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_layer_tcp::{
    Answered, Bound, Ecn, Ends, FAR, Fin, FirstHandoff, Recovery, Sack, Scaling, Stamps, State,
    Syns, lift_seq,
};
use fictionet_proto_tcp::segment::{self, Network, Permitted};

const LIMIT: u64 = 1 << 62;

/// The pre-emit facts of a row.
struct Pre {
    s: Snap,
    send_bytes: Vec<u8>,
    tsval: u32,
}

fn pre_of_row(h: &Host, row: usize) -> Pre {
    let r = &h.rows[row].send_buffer;
    let cap = r.storage.len();
    Pre {
        s: snap_row(&h.rows[row]),
        send_bytes: (0..r.len).map(|i| r.storage[(r.start + i) % cap]).collect(),
        tsval: h.rows[row].tx_tsval(),
    }
}

fn active_row(h: &Host) -> usize {
    if h.rows.len() > 1 && !matches!(h.rows[1].incarnation.state, State::Closed | State::Listen) {
        1
    } else {
        0
    }
}

/// What a run remembers of one host's emits across segments.
#[derive(Default)]
struct Memo {
    first_syn: Option<(Option<u8>, bool, bool)>,
    last_tsval: Option<u32>,
    emits: usize,
    syn_acks_ts: Option<bool>,
    initial_syn: bool,
    syn_acks_ws: Option<bool>,
    hits: std::collections::BTreeMap<&'static str, usize>,
}

impl Memo {
    fn hit(&mut self, k: &'static str) {
        *self.hits.entry(k).or_default() += 1;
    }
}

fn check(
    pre: &Pre,
    c: &fictionet_layer_tcp::Conn<Vec<u8>, Vec<fictionet_layer_tcp::Run>>,
    net: &Network,
    seg: &[u8],
    now: u64,
    memo: &mut Memo,
    tag: &str,
) {
    let d = segment::decode(net, seg).expect("own segment decodes");
    let flags = d.fields.flags;
    if flags & F_RST != 0 {
        return; // a reset, not a row emit
    }
    memo.emits += 1;
    let post = snap_row(c);
    let q = &post.inc;
    // The prepare step seats the ISS of a row that has sent nothing yet
    // (SND.MAX = ISS) before the emit; the lemmas' pre-emit row is the
    // seated one.
    let mut seated = pre.s.inc;
    if seated.send.max == seated.send.iss && q.send.iss != seated.send.iss {
        seated.send.iss = q.send.iss;
        seated.send.una = q.send.iss;
        seated.send.next = q.send.iss;
        seated.send.max = q.send.iss;
        seated.congestion.recover = q.congestion.recover;
    }
    let p = &seated;
    let syn = flags & F_SYN != 0;
    let fin = flags & F_FIN != 0;
    let ack = flags & F_ACK != 0;
    let text = text_len(seg) as u64;
    let seq = lift_seq(p.send.una, d.fields.sequence);
    let end1 = seq + text + syn as u64 + fin as u64;
    let o = &d.options;
    let l = format!(
        "{tag} {:?} seq+{} text {text} flags {flags:#x}",
        p.state,
        seq.wrapping_sub(p.send.una)
    );

    if syn && !ack {
        memo.hit("syn");
    }
    if syn && ack {
        memo.hit("syn-ack");
        if p.state == State::SynReceived && memo.first_syn.is_some() {
            memo.hit("syn-ack after own syn");
        }
    }
    if fin {
        memo.hit("fin");
    }
    if (text > 0 || fin) && seq < p.send.max {
        memo.hit("resend");
    }
    if text > 0 {
        memo.hit("text");
    }
    // While text or the FIN waits for a closed window, the empty segment
    // before SND.UNA is the window's probe, else a keep-alive.
    let probe = text == 0
        && !syn
        && !fin
        && seq + 1 == p.send.una
        && p.send.window == 0
        && p.send.max == p.send.una
        && (pre.s.send_len > 0 || p.send.fin == Fin::Queued);
    if seq + 1 == p.send.una && !syn && !fin && !probe {
        memo.hit("keep-alive");
    }
    if flags & F_URG != 0 {
        memo.hit("urg");
    }
    if probe {
        memo.hit("zero-window probe");
    }
    if d.options.sack_len > 0 {
        memo.hit("sack blocks");
    }
    if d.options.timestamps.is_some() {
        memo.hit("ts");
    }
    if p.state == State::TimeWait {
        memo.hit("time-wait ack");
    }
    // ---- the ten row-level emit lemmas
    assert!(p.send.una <= seq || seq + 1 == p.send.una, "{l}: seq_ge");
    if p.state == State::SynReceived && p.send.una == p.send.iss && fin {
        assert_eq!(pre.s.send_len, 0, "{l}: sr_fin_buf");
    }
    if let Fin::Sent(at0) = p.send.fin {
        if fin {
            assert_eq!(seq + text, at0, "{l}: fin_resent_at");
        }
        if p.send.una <= at0 {
            assert!(pre.s.send_len < 1 << 31, "{l}: send_buf_lt");
        }
    }
    assert!(
        p.recv_cold.early_fin == FAR || p.recv_cold.early_fin < p.recv.edge,
        "{l}: early_fin_bound"
    );
    if p.send.max < end1 {
        assert!(
            end1 < LIMIT && end1 - p.send.una <= 1_073_741_826,
            "{l}: send_ceiling iss {} una {} max {} seq {seq}",
            p.send.iss,
            p.send.una,
            p.send.max
        );
    }
    if p.state == State::Closing && p.send.una == p.send.iss {
        assert_ne!(p.send.fin, Fin::Queued, "{l}: closing_no_queued");
    }
    if ack {
        let w = d.fields.window as u64;
        let w = if syn { w } else { w << p.agreed.receive_shift };
        assert!(w <= q.recv.edge - p.recv.next, "{l}: win_le");
    }
    if fin {
        let ts = p.send.una.max(p.send.iss + 1);
        assert!(
            p.send.iss < p.send.una || (text == 0 && pre.s.send_len == 0 && ts <= p.send.max),
            "{l}: hfin_cursor"
        );
    }
    if text == 0 && !syn && !fin && p.send.una < p.send.max {
        assert!(
            q.timers.retransmit != FAR || p.timers.retransmit == FAR,
            "{l}: pure_ack_rto"
        );
    }

    // ---- EmitTouchedResidual
    // syn_sent_syns: a SYN from SYN-SENT has no ACK, no URG, no text, an MSS
    // option, SACK-permitted, the TS option iff offered, ECE+CWR iff ECN is
    // offered (RFC 3168 6.1.1).
    if syn && p.state == State::SynSent {
        assert!(
            !ack && flags & F_URG == 0 && text == 0,
            "{l}: syn_sent_syns"
        );
        assert!(o.mss.is_some(), "{l}: syn_sent_syns mss");
        assert_eq!(
            o.timestamps.is_some(),
            c.settings.offer_timestamps,
            "{l}: syn_sent_syns ts"
        );
        let ecn_setup = flags & (F_ECE | F_CWR) == (F_ECE | F_CWR);
        assert_eq!(
            ecn_setup,
            matches!(p.ecn.enabled, Ecn::On),
            "{l}: syn_sent_syns ECN setup"
        );
    }
    // our_syns_ws: our SYNs all carry window scale or none does.
    // crossing_offers: a SYN,ACK of a crossed open (SYN-RECEIVED after our
    // own SYN) has some SYN of ours offering window scale, and, with
    // Timestamps agreed, one offering Timestamps.
    if syn {
        let offer = (
            o.window_scale,
            o.timestamps.is_some(),
            o.sack_permitted == Permitted::Yes,
        );
        match memo.first_syn {
            None => memo.first_syn = Some(offer),
            Some(first) => {
                assert_eq!(offer.0.is_some(), first.0.is_some(), "{l}: our_syns_ws");
                if ack && p.state == State::SynReceived {
                    assert!(
                        first.0.is_some() || offer.0.is_some(),
                        "{l}: crossing_offers ws"
                    );
                    if matches!(p.agreed.stamps, Stamps::On) {
                        assert!(first.1 || offer.1, "{l}: crossing_offers ts");
                    }
                }
            }
        }
    }
    // syn_ack_ws: without crossing SYNs, each SYN,ACK of ours carries window
    // scale exactly when scaling is agreed on the row, and it stays agreed.
    if syn && !ack {
        memo.initial_syn = true;
    }
    if syn && ack && !memo.initial_syn {
        let has = o.window_scale.is_some();
        assert_eq!(
            has,
            matches!(p.agreed.scaling, Scaling::On),
            "{l}: syn_ack_ws"
        );
        memo.syn_acks_ws = Some(has);
    }
    if let (Some(w), false) = (memo.syn_acks_ws, memo.initial_syn) {
        assert_eq!(
            w,
            matches!(p.agreed.scaling, Scaling::On),
            "{l}: syn_ack_ws kept"
        );
        assert_eq!(
            w,
            matches!(q.agreed.scaling, Scaling::On),
            "{l}: syn_ack_ws kept'"
        );
        memo.hit("syn_ack_ws kept");
    }
    if let (Sack::On, Some(first)) = (q.agreed.sack, memo.first_syn) {
        assert!(first.2, "{l}: agreed_sack_sync (our SYN offered SACK)");
    }
    // agreed_sack_sync: SACK blocks only with SACK agreed; SACK-permitted
    // only on SYNs.
    if o.sack_len > 0 {
        assert!(matches!(p.agreed.sack, Sack::On), "{l}: agreed_sack_sync");
    }
    if !syn {
        assert_eq!(o.sack_permitted, Permitted::No, "{l}: agreed_sack_sync");
    }
    // phase_eq, state_sync: an emit keeps the state; the first FIN moves the
    // FIN from queued to sent at its position, CLOSE-WAIT to LAST-ACK and
    // ESTABLISHED / SYN-RECEIVED to FIN-WAIT-1.
    let fin_step = fin
        && p.send.fin == Fin::Queued
        && matches!(
            (p.state, q.state),
            (State::CloseWait, State::LastAck)
                | (State::Established, State::FinWait1)
                | (State::SynReceived, State::FinWait1)
        );
    assert!(
        q.state == p.state || fin_step,
        "{l}: phase_eq/state_sync {:?}",
        q.state
    );
    if fin && p.send.fin == Fin::Queued {
        assert_eq!(
            q.send.fin,
            Fin::Sent(seq + text),
            "{l}: state_sync fin step"
        );
    }
    // snd_sync
    assert!(
        q.send.iss == p.send.iss && q.send.una == p.send.una && q.send.max == p.send.max.max(end1),
        "{l}: snd_sync"
    );
    assert!(
        seq <= p.send.max || p.send.max == p.send.iss,
        "{l}: snd_sync seq <= max"
    );
    // sent_before, written_eq: the text is the send buffer's at its place.
    if text > 0 && p.send.una <= seq {
        let start = p.send.una.max(p.send.iss + 1);
        let off = (seq - start) as usize;
        let body = &seg[header_len(seg)..];
        assert!(
            off + body.len() <= pre.send_bytes.len(),
            "{l}: written_eq span"
        );
        assert_eq!(
            &pre.send_bytes[off..off + body.len()],
            body,
            "{l}: sent_before/written_eq"
        );
    }
    // ack_allowance_sync, hack_allow, unacked_rx_le: every segment but a
    // SYN-SENT SYN acknowledges RCV.NXT and spends what was owed.
    if !(syn && p.state == State::SynSent) {
        assert!(ack, "{l}: ack_allowance_sync");
        assert_eq!(
            d.fields.acknowledgment as u64,
            q.recv.next & 0xffff_ffff,
            "{l}: hack_allow"
        );
        assert_eq!(q.recv.unacknowledged, 0, "{l}: unacked_rx_le");
        assert!(!q.ack_owed, "{l}: ack_allowance_sync owed spent");
    }
    // cong_sync: an emit moves no congestion value.
    // (The RFC 5681 4.1 restart window after an idle period is the prepare
    // step's reaction, before the emit: cwnd may fall to min(IW, cwnd).)
    let (g0, g) = (p.congestion, q.congestion);
    assert_eq!(
        (g.ssthresh, g.mss, g.recovery, g.recover, g.duplicate_acks),
        (
            g0.ssthresh,
            g0.mss,
            g0.recovery,
            g0.recover,
            g0.duplicate_acks
        ),
        "{l}: cong_sync"
    );
    if g.cwnd != g0.cwnd {
        // RFC 5681 3.1: 2, 3 or 4 segments by SMSS.
        let iw = g0.mss
            * if g0.mss > 2190 {
                2
            } else if g0.mss > 1095 {
                3
            } else {
                4
            };
        assert!(
            g.cwnd == g0.cwnd.min(iw) && now >= p.last_send + post.rto as u64,
            "{l}: cong_sync cwnd {} -> {} only by an idle restart",
            g0.cwnd,
            g.cwnd
        );
        memo.hit("idle restart");
    }
    // ts_sync, hts_clock, hprev_syn_ack_ts, hfirst_syn_ack_ts
    if !syn {
        assert_eq!(
            o.timestamps.is_some(),
            matches!(p.agreed.stamps, Stamps::On),
            "{l}: ts_sync presence"
        );
    }
    if let Some(ts) = o.timestamps {
        // The pull steps the clock first; TSval is the stepped clock's.
        assert_eq!(ts.value, c.tx_tsval(), "{l}: ts_sync TSval");
        let _ = pre.tsval;
        if ack {
            assert_eq!(ts.echo, p.ts_recent, "{l}: ts_sync TSecr");
        }
        if let Some(last) = memo.last_tsval {
            assert!(ts.value.wrapping_sub(last) < 1 << 31, "{l}: hts_clock");
        }
        memo.last_tsval = Some(ts.value);
    }
    if syn && ack {
        let has = o.timestamps.is_some();
        if let Some(first) = memo.syn_acks_ts {
            assert_eq!(has, first, "{l}: hprev_syn_ack_ts");
        }
        memo.syn_acks_ts = Some(has);
        if p.state == State::SynReceived && p.send.una == p.send.iss {
            assert_eq!(
                has,
                matches!(p.agreed.stamps, Stamps::On),
                "{l}: hfirst_syn_ack_ts"
            );
        }
    }
    // alive_sync, hka: a keep-alive (SEG.SEQ = SND.UNA - 1) carries at most
    // one octet and counts one unanswered probe.
    if seq + 1 == p.send.una && !syn && !fin && !probe {
        assert!(text <= 1, "{l}: hka");
        assert_eq!(
            q.probes_unanswered,
            p.probes_unanswered.saturating_add(1),
            "{l}: alive_sync"
        );
    } else {
        assert!(
            q.probes_unanswered <= p.probes_unanswered,
            "{l}: alive_sync"
        );
    }
    // alive_sync, hzwp_step: with SND.WND = 0 outside SYN-SENT, text goes only as one octet
    // sent again at SND.UNA, and only that or the empty probe sets probe_answered to No; any
    // other emit keeps it.
    if text > 0 && !syn && p.send.window == 0 && p.state != State::SynSent {
        memo.hit("zero-window text");
        if seq < p.send.max {
            memo.hit("zero-window resend");
        }
        assert!(
            text == 1 && seq == p.send.una && p.send.una < p.send.max,
            "{l}: zero-window text goes again"
        );
        assert!(
            matches!(q.probe_answered, Answered::No),
            "{l}: alive_sync probe answered"
        );
    } else if probe {
        assert!(
            p.retrans.probe_owed == fictionet_layer_tcp::conn::Probe::Owed
                && q.retrans.probe_owed == fictionet_layer_tcp::conn::Probe::No,
            "{l}: probe owed"
        );
        assert_eq!(q.send.max, p.send.max, "{l}: nothing outstanding");
        assert!(
            matches!(q.probe_answered, Answered::No),
            "{l}: alive_sync probe answered"
        );
    } else if p.state != State::TimeWait {
        assert_eq!(
            q.probe_answered, p.probe_answered,
            "{l}: alive_sync probe kept"
        );
    }
    // retrans_sync: the first octet sent over an idle row starts the stall
    // clock at the emit.
    if end1 > seq && p.send.una == p.send.max && end1 > p.send.max {
        assert_eq!(q.retrans.una_since, now, "{l}: retrans_sync fresh stall");
    }
    // retrans_timer_ge_lastSend
    if q.timers.retransmit != FAR && (text > 0 || syn || fin) {
        assert!(
            q.timers.retransmit >= q.last_send,
            "{l}: retrans_timer_ge_lastSend"
        );
    }
    // karn_sync: a marker starts only on a new segment, at its end, sent now;
    // with Timestamps on no marker is needed.
    if q.karn.active && !p.karn.active {
        assert!(
            seq >= p.send.max || p.send.max == p.send.iss,
            "{l}: karn_sync new segment"
        );
        assert_eq!(q.karn.seq, end1, "{l}: karn_sync marker end");
        assert_eq!(q.karn.sent_at, now, "{l}: karn_sync sent_at");
    }
    if p.karn.active
        && seq < p.karn.seq
        && end1 > p.send.una
        && seq < p.send.max
        && (text > 0 || syn || fin)
    {
        assert!(
            !q.karn.active || q.karn.seq != p.karn.seq || seq >= p.send.max,
            "{l}: karn_sync resend clears"
        );
    }

    // ---- trace step fields
    // hag': the options agree with the handshake: no MSS / WS after it, no TS
    // without the agreement.
    if !syn {
        assert!(o.mss.is_none() && o.window_scale.is_none(), "{l}: hag'");
    }
    // hntw: a TIME-WAIT row sends only an ACK.
    if p.state == State::TimeWait {
        assert!(text == 0 && !syn && !fin, "{l}: hntw");
    }
    // hsend: text fits SMSS; new text inside the peer's window.
    assert!(text <= p.agreed.send_mss, "{l}: hsend smss");
    if text > 0 && seq + text > p.send.max {
        assert!(
            seq + text <= p.send.una + p.send.window,
            "{l}: hsend window"
        );
    }
    // hwu: the advertised right edge never moves left.
    assert!(q.recv.edge >= p.recv.edge, "{l}: hwu");
    // hurg_active: URG only while urgent data is active.
    if flags & F_URG != 0 {
        assert!(p.send_cold.urgent_active, "{l}: hurg_active");
    }
    // hstream_obl: a FIN goes only behind all the text.
    if fin {
        let start = p.send.una.max(p.send.iss + 1);
        assert_eq!(
            seq + text,
            start + pre.s.send_len as u64,
            "{l}: hstream_obl"
        );
    }
    // hreop_first_syn: checked in `time_wait_takes_a_new_syn` (the new ISS).

    // ---- records_after
    // recovery_after: the RowRecovery clauses an emit can touch.
    assert!(
        q.send_cold.timer_resent.end <= q.send.max,
        "{l}: recovery_after"
    );
    if q.congestion.recovery == Recovery::Timeout {
        assert!(q.send.una < q.send.max, "{l}: recovery_after Timeout");
    }
    assert_eq!(
        q.retrans.first_handoff,
        FirstHandoff::None,
        "{l}: recovery_after handoff"
    );
    if q.send.una < q.send.max && q.retrans.una_since == FAR {
        assert_eq!(q.timers.retransmit, FAR, "{l}: recovery_after sinceFar");
    }
    // reads_after: the receive side is untouched by an emit.
    assert!(
        q.recv.next == p.recv.next && q.recv.fin == p.recv.fin && q.recv.irs == p.recv.irs,
        "{l}: reads_after"
    );
}

/// Moves segments both ways until quiet, checking each emit; `drop(side,
/// seg)` loses a segment on the way (`side` true: from A).
/// Whether a segment is lost on the way (`true` side: from A).
type Loss = dyn FnMut(bool, &[u8]) -> bool;

struct Wire {
    memo: [Memo; 2],
    drop: Box<Loss>,
    tag: String,
    sack: bool,
    /// Window Scale and Timestamps of every SYN delivered to host `k`.
    peer_syns: [Vec<(Option<u8>, bool)>; 2],
}

/// agreed_scaling_sync: outside SYN-SENT a row has scaling on only with a
/// delivered peer SYN offering Window Scale, the send shift being that offer
/// clamped to 14, and Timestamps on only with a delivered peer SYN carrying
/// them.
fn check_agreed(h: &Host, row: usize, syns: &[(Option<u8>, bool)], tag: &str) {
    let r = &h.rows[row].incarnation;
    if matches!(r.state, State::Closed | State::Listen | State::SynSent) {
        return;
    }
    if matches!(r.agreed.scaling, Scaling::On) {
        assert!(
            syns.iter().any(|(ws, _)| ws
                .is_some_and(|w| u32::from(r.agreed.send_shift) == u32::from(w.min(14)))),
            "{tag}: agreed_scaling_sync shift"
        );
    }
    if matches!(r.agreed.stamps, Stamps::On) {
        assert!(
            syns.iter().any(|(_, ts)| *ts),
            "{tag}: agreed_scaling_sync ts"
        );
    }
}

fn run(a: &mut Host, b: &mut Host, now: u64, w: &mut Wire) {
    let mut out = vec![0u8; 70000];
    for _ in 0..100_000 {
        let mut moved = false;
        for side in [true, false] {
            loop {
                let (x, y, net, k) = if side {
                    (&mut *a, &mut *b, A_TO_B, 0)
                } else {
                    (&mut *b, &mut *a, B_TO_A, 1)
                };
                let x_row = active_row(x);
                let pre = pre_of_row(x, x_row);
                let Some((len, _)) = pull(x, &mut out, now) else {
                    break;
                };
                let mut s = out[..len].to_vec();
                check(&pre, &x.rows[x_row], &net, &s, now, &mut w.memo[k], &w.tag);
                if !w.sack && flags_of(&s) & F_SYN != 0 {
                    s = strip_sack_permitted(&net, &s);
                }
                if !(w.drop)(side, &s) {
                    if flags_of(&s) & F_SYN != 0 {
                        let d = segment::decode(&net, &s).expect("segment decodes");
                        let o = d.options;
                        w.peer_syns[1 - k].push((o.window_scale, o.timestamps.is_some()));
                    }
                    let _ = y.take(&net, &s, Syns::Taken, 0, now, 0);
                    let y_row = active_row(y);
                    check_agreed(y, y_row, &w.peer_syns[1 - k], &w.tag);
                }
                moved = true;
            }
        }
        if !moved {
            return;
        }
    }
    panic!("no quiet point");
}

fn hosts(o: &Opts, bytes: usize) -> (Host, Host) {
    let a = made(bytes, 11);
    let mut b = made(bytes, 22);
    b.listen(0, 80, Bound::Any).unwrap();
    options(o, &mut b);
    (a, b)
}

/// The option set on row `at` that holds its connection's settings (after
/// LISTEN or an active OPEN, which start from the defaults).
fn options_at(o: &Opts, h: &mut Host, at: usize) {
    h.rows[at].set_timestamps(o.ts);
    h.rows[at].set_ecn(o.ecn);
    h.rows[at].apply_setting(TcpSetting::Cubic(o.cubic_a));
}

fn options(o: &Opts, h: &mut Host) {
    options_at(o, h, 0);
}

/// An active OPEN from A with the option set.
fn open(o: &Opts, a: &mut Host, now: u64) {
    a.connect(0, ends(), now).unwrap();
    options(o, a);
}

fn ends() -> Ends {
    Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    }
}

fn row_opts() -> Vec<Opts> {
    Opts::all()
        .into_iter()
        .map(|o| Opts {
            cubic_a: o.cubic_b,
            cubic_b: false,
            ..o
        })
        .collect()
}

/// Runs `body` with a fresh pair for every option set, counting emits.
fn each(
    name: &str,
    bytes: usize,
    body: &dyn Fn(&Opts, &mut Host, &mut Host, &mut Wire),
) -> std::collections::BTreeMap<&'static str, usize> {
    let mut total = std::collections::BTreeMap::new();
    for o in row_opts() {
        let (mut a, mut b) = hosts(&o, bytes);
        let mut w = Wire {
            memo: [Memo::default(), Memo::default()],
            drop: Box::new(|_, _| false),
            tag: format!("{name} {o:?}"),
            sack: o.sack,
            peer_syns: [Vec::new(), Vec::new()],
        };
        body(&o, &mut a, &mut b, &mut w);
        for m in &w.memo {
            *total.entry("emits").or_default() += m.emits;
            for (k, v) in &m.hits {
                *total.entry(*k).or_default() += v;
            }
        }
    }
    eprintln!("{name}: {total:?}");
    total
}

fn has(h: &std::collections::BTreeMap<&'static str, usize>, keys: &[&str]) {
    for k in keys {
        assert!(h.get(k).copied().unwrap_or(0) > 0, "no {k} emit: {h:?}");
    }
}

fn ticks(a: &mut Host, b: &mut Host, w: &mut Wire, at: &[u64]) {
    for &t in at {
        a.fire_timers(t);
        b.fire_timers(t);
        run(a, b, t, w);
    }
}

#[test]
fn open_text_both_ways_and_closes() {
    for first_closer in [true, false] {
        let n = each("text+close", 65536, &|o, a, b, w| {
            open(o, a, 1);
            run(a, b, 1, w);
            assert_eq!(a.rows[0].incarnation.state, State::Established);
            row_send(a, 0, &vec![7u8; 20000]).unwrap();
            row_send(b, 0, &vec![8u8; 5000]).unwrap();
            run(a, b, 2, w);
            let n = b.rows[0].recv_buffer.len;
            b.rows[0].consume(n);
            let n = a.rows[0].recv_buffer.len;
            a.rows[0].consume(n);
            run(a, b, 3, w);
            if first_closer {
                a.rows[0].close().unwrap();
                run(a, b, 4, w);
                b.rows[0].close().unwrap();
            } else {
                b.rows[0].close().unwrap();
                run(a, b, 4, w);
                row_send(a, 0, &[1u8; 300]).unwrap();
                a.rows[0].close().unwrap();
            }
            run(a, b, 5, w);
        });
        has(&n, &["syn", "syn-ack", "fin", "ts", "time-wait ack"]);
    }
}

#[test]
fn simultaneous_close_and_simultaneous_open() {
    let n = each("closing", 65536, &|o, a, b, w| {
        open(o, a, 1);
        run(a, b, 1, w);
        row_send(a, 0, &vec![7u8; 3000]).unwrap();
        a.rows[0].close().unwrap();
        b.rows[0].close().unwrap();
        run(a, b, 2, w);
    });
    has(&n, &["fin"]);
    let n = each("crossing", 65536, &|o, a, b, w| {
        // B opens actively too: the SYNs cross.
        let mut b2 = made(65536, 33);
        b2.rows[0].set_timestamps(o.ts);
        b2.rows[0].set_ecn(o.ecn);
        let back = Ends {
            network: B_TO_A,
            local_port: 80,
            remote_port: 10000,
        };
        b2.connect(0, back, 1).unwrap();
        options(o, &mut b2);
        open(o, a, 1);
        let _ = b;
        // Both SYNs leave before either arrives.
        let mut out = vec![0u8; 1600];
        let pa = pre_of_row(a, 0);
        let (na, _) = pull(a, &mut out, 1).unwrap();
        let sa = out[..na].to_vec();
        check(&pa, &a.rows[0], &A_TO_B, &sa, 1, &mut w.memo[0], &w.tag);
        let pb = pre_of_row(&b2, 0);
        let (nb, _) = pull(&mut b2, &mut out, 1).unwrap();
        let sb = out[..nb].to_vec();
        check(&pb, &b2.rows[0], &B_TO_A, &sb, 1, &mut w.memo[1], &w.tag);
        let (sa, sb) = if o.sack {
            (sa, sb)
        } else {
            (
                strip_sack_permitted(&A_TO_B, &sa),
                strip_sack_permitted(&B_TO_A, &sb),
            )
        };
        let _ = b2.take(&A_TO_B, &sa, Syns::Taken, 0, 1, 0);
        let _ = a.take(&B_TO_A, &sb, Syns::Taken, 0, 1, 0);
        run(a, &mut b2, 1, w);
        ticks(a, &mut b2, w, &[1_200, 4_000, 10_000]);
        row_send(a, 0, &[3u8; 500]).unwrap();
        run(a, &mut b2, 10_001, w);
    });
    has(&n, &["syn-ack after own syn"]);
}

#[test]
fn losses_resent() {
    for lose in 0..4 {
        let n = each("loss", 65536, &|o, a, b, w| {
            let mut lost = 0;
            w.drop = Box::new(move |side: bool, s: &[u8]| {
                let f = flags_of(s);
                let hit = match lose {
                    0 => side && f & F_SYN != 0,
                    1 => !side && f & F_SYN != 0,
                    2 => side && text_len(s) > 0,
                    _ => side && f & F_FIN != 0,
                };
                if hit && lost < 1 {
                    lost += 1;
                    return true;
                }
                false
            });
            open(o, a, 1);
            run(a, b, 1, w);
            ticks(a, b, w, &[1_100, 3_500]);
            row_send(a, 0, &vec![9u8; 8000]).unwrap();
            if lose == 3 {
                a.rows[0].close().unwrap();
            }
            run(a, b, 3_600, w);
            ticks(a, b, w, &[5_000, 8_000, 15_000, 30_000, 60_000]);
            let n = b.rows[0].recv_buffer.len;
            b.rows[0].consume(n);
            run(a, b, 60_001, w);
            assert_eq!(
                a.rows[0].incarnation.send.una, a.rows[0].incarnation.send.max,
                "{}",
                w.tag
            );
            w.drop = Box::new(|_, _| false);
        });
        if lose >= 2 {
            has(&n, &["resend"]);
        } else {
            has(&n, &["syn", "text"]);
        }
    }
}

#[test]
fn zero_window_probes_keep_alives_urgent() {
    let n = each("zero window", 4096, &|o, a, b, w| {
        open(o, a, 1);
        run(a, b, 1, w);
        row_send(a, 0, &vec![2u8; 8000]).unwrap();
        run(a, b, 2, w);
        // B's window is shut and A holds more text: A probes.
        row_send(a, 0, &vec![2u8; 2000]).unwrap();
        run(a, b, 3, w);
        ticks(a, b, w, &[2_000, 6_000, 14_000]);
        let n = b.rows[0].recv_buffer.len;
        b.rows[0].consume(n);
        run(a, b, 14_001, w);
        ticks(a, b, w, &[30_000, 60_000]);
    });
    has(&n, &["zero-window probe"]);
    let n = each("keep-alive", 65536, &|o, a, b, w| {
        open(o, a, 1);
        run(a, b, 1, w);
        a.rows[0].set_keep_alive(1_000);
        w.drop = Box::new(|side: bool, _: &[u8]| !side);
        ticks(a, b, w, &[1_500, 3_000, 5_000, 8_000]);
        w.drop = Box::new(|_, _| false);
        ticks(a, b, w, &[9_000, 12_000]);
    });
    has(&n, &["keep-alive"]);
    let n = each("urgent", 65536, &|o, a, b, w| {
        open(o, a, 1);
        run(a, b, 1, w);
        a.rows[0].send_data(&[6u8; 100], true).unwrap();
        a.rows[0].send_data(&[6u8; 3000], false).unwrap();
        run(a, b, 2, w);
    });
    has(&n, &["urg"]);
}

/// `hreop_first_syn`: a fresh SYN handed from a TIME-WAIT row to a listener
/// on the port (RFC 6191) answers from a new ISS above the old sequence
/// space.
#[test]
fn time_wait_takes_a_new_syn() {
    let mut reopened = 0;
    for o in row_opts() {
        let mut a = made(65536, 11);
        let mut b = made_rows(2, 65536, 22);
        b.listen(0, 80, Bound::Any).unwrap();
        options(&o, &mut b);
        let mut w = Wire {
            memo: [Memo::default(), Memo::default()],
            drop: Box::new(|_, _| false),
            tag: format!("reopen {o:?}"),
            sack: o.sack,
            peer_syns: [Vec::new(), Vec::new()],
        };
        open(&o, &mut a, 1);
        run(&mut a, &mut b, 1, &mut w);
        row_send(&mut b, 0, &[1u8; 100]).unwrap();
        b.rows[0].close().unwrap();
        run(&mut a, &mut b, 2, &mut w);
        a.rows[0].consume(100);
        a.rows[0].close().unwrap();
        run(&mut a, &mut b, 3, &mut w);
        assert_eq!(b.rows[0].incarnation.state, State::TimeWait, "{}", w.tag);
        let old_max = b.rows[0].incarnation.send.max;
        b.listen(1, 80, Bound::Any).unwrap();
        options_at(&o, &mut b, 1);
        drain_reports(&mut a);
        a.connect(0, ends(), 10).unwrap();
        options(&o, &mut a);
        w.memo = [Memo::default(), Memo::default()];
        run(&mut a, &mut b, 10, &mut w);
        if b.rows[1].incarnation.state != State::Listen {
            assert_eq!(b.rows[0].incarnation.state, State::Closed, "{}", w.tag);
            let iss = b.rows[1].incarnation.send.iss;
            assert!(
                (iss.wrapping_sub(old_max) & 0xffff_ffff) < 1 << 31,
                "{}: the new ISS is above the old sequence space",
                w.tag
            );
            reopened += 1;
        }
    }
    assert!(reopened > 0, "a listener took a new SYN from TIME-WAIT");
}

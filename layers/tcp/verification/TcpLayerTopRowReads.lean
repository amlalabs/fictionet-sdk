import TcpLayerTopInv
import TcpLayerTopChallengeCount
import TcpProtoSpec.Progress
import TcpLayerTopRowSynUnacked

/-! # Row reads carried next to `RowMatchesInc`

`RowReads row inc` holds facts of a live row that its consumers read and
that `RowMatchesInc` does not carry:

* keep-alives off: no keep-alive is counted unanswered (`ka_off_probes`);
* TIME-WAIT counts no unanswered keep-alive (`tw_probes_zero`);
* ECN not agreed: no ECN-Echo is owed (`ecn_off_quiet`);
* ECN agreed past SYN-SENT: the log allows ECT marking (`ecn_may_mark`,
  RFC 3168 section 6.1.1);
* TIME-WAIT has no first segment waiting for the link (`tw_no_handoff`);
* the native challenge-ACK window starts no later than the row's clock and
  its count is at most the challenge ACKs the log answered since that start
  (`challenge_sync`, RFC 5961 section 7);
* the native probe marks against the effective probes the log sent
  (`probe_sync`);
* an active SYN-RECEIVED row past its crossing has the crossing SYN,ACK in its
  log (`crossing_taken`), and one still awaiting it has none and no crossing
  ACK (`crossing_awaited`);
* a SYN-RECEIVED row that has not sent its SYN,ACK has an unscaled receive window
  (`unsent_wnd`) and no awaited crossing (`unsent_crossing`);
* an active SYN-RECEIVED row awaiting the crossing SYN,ACK has the log's two
  initial SYNs as its own (`awaited_syns`): the peer's first processed initial
  SYN carries IRS (`PeerSynIrs`), our first initial SYN carries ISS and the SYNs
  with that sequence number span at most SND.MAX - ISS (`OurSynIss`);
* a SYN-RECEIVED row reopened from TIME-WAIT awaits no crossing SYN,ACK
  (`reopened_settled`: the reopen runs on a bare SYN, never through SYN-SENT);
* SYN-SENT: what OPEN zeroes and SYN-SENT never sets (`syn_sent`,
  `SynSentFresh`): the delayed-ACK timer off, nothing unacknowledged, no
  urgent data signalled, no kept peer FIN (`recv_cold.early_fin` outside
  `[RCV.NXT, edge)`), no owed replies on the log, the timestamp byte count
  below 2^31 and counted no later than the row's clock, no previous loss
  episode end, no ECE owed or ECN timer hold, no FIN marker
  (`early_fin = FAR`), no data octets sent, Timestamps not yet agreed and no
  zero-window probe stall (`probe_since = FAR`), our first initial SYN with the ISS, its copies spanning at most
  SND.MAX - ISS (`our_syn`, `OurSynIss`), ECN not agreed (`ecn_off`), the
  open active (`active`), NewReno's `recover` at the ISS (`recover_iss`),
  no deferred first-segment handoff once our SYN is out (`handoff_sent`),
  no fast recovery (`not_fast`), and timeout recovery once our SYN is out
  and SND.NXT is back at the ISS (`rewound_timeout`: only the SYN-SENT RTO
  pulls SND.NXT back, and it sets timeout recovery);
* outside TIME-WAIT, once the peer's FIN is taken a running delayed-ACK timer
  has its ACK owed (`fin_ack_owed`): `arrive_fin` owes the ACK, the timer is
  armed only for text (`text_taken_delayed`), and every write that clears the
  ACK owed also stops the timer;
* a SYN-RECEIVED row has sent at most its SYN,ACK (`synrecv_max`: SND.MAX <=
  ISS + 1): it enters SYN-RECEIVED with SND.MAX = ISS (`accept_syn`, the
  TIME-WAIT reopen) or with SYN-SENT's SND.MAX (the crossing SYN), and while it
  stays there `Conn::sent` raises SND.MAX only to the SYN,ACK's end ISS + 1
  (a FIN sent moves it to FIN-WAIT-1 in the same step);
* a SYN-RECEIVED row awaiting the crossing SYN,ACK is of an active open whose
  log is the crossing's (`awaited_open`, `AwaitedOpen`): our initial SYN was
  sent and is our first SYN, the peer's SYN records an active OPEN, every
  processed arrival is an initial SYN, and a row without window scaling has
  send shift zero.
* outside TIME-WAIT, a row with SND.UNA = ISS has seen no zero-window probe
  (`syn_unseen`, `TcpLayerTopRowSynUnacked.SynUnackedUnseen`), and a
  <SYN,ACK> its log owes is the only one, at the head of the owed list, with
  our FIN not sent (`synack_head`, `TcpLayerTopRowSynUnacked.SynAckOwedHead`).
  A CLOSE in SYN-RECEIVED followed by the peer's FIN at SEG.ACK = ISS reaches
  CLOSING with SND.UNA = ISS, and the processed row of that state reads both.
* a CLOSING row whose SYN is unacknowledged (SND.UNA = ISS) has an empty send
  buffer (`closing_no_text`): a row enters CLOSING only from FIN-WAIT-1, on the
  peer's FIN (`arrive_fin`), and a FIN-WAIT-1 row at SND.UNA = ISS has an empty
  buffer (`RowMatchesInc.syn_unacked_no_text`); SND.UNA only rises, and SEND is
  refused after CLOSE (`send_refusal`).
* in SYN-RECEIVED, FIN-WAIT-1 and CLOSING with SND.UNA = ISS, a <SYN,ACK> the
  log owes is owed on a row whose SYN has not gone or with an ACK owed
  (`synack_ack`, `SynAckAckOwed`): LISTEN's SYN and the reopen SYN demand it with
  SND.MAX = ISS, SYN-SENT's crossing SYN demands it and sets `ack_owed`, and the
  first segment sent answers it. The retransmission-denied branch of the offer,
  which owes no ACK, reads that no <SYN,ACK> is owed;
* a SYN-SENT or SYN-RECEIVED row waiting to choose its ISS has no ECN reduction
  in force or pending first-segment handoff (`seat_reads`, `SeatReads`).
* a SYN-RECEIVED row has the congestion state it entered with (`syn_recv_fresh`,
  `SynRecvCong`): the congestion SMSS is the send MSS, no fast recovery, no
  previous loss window, a window within the initial window, and no FIN kept
  ahead of RCV.NXT (`early_fin` is FAR).
* a SYN-RECEIVED row whose SYN or SYN,ACK was lost, or which is about to send
  its SYN,ACK again, has a window of one SMSS (`syn_recv_lost`, `SynRecvLost`,
  RFC 5681 section 3.1).
* a FIN-WAIT-1 row whose SYN is unacknowledged keeps the four congestion facts
  of SYN-RECEIVED and the one-SMSS window after a lost SYN (`fw1_syn_cong`,
  `Fw1SynCong`).
* a CLOSE-WAIT row has taken the peer's FIN and a FIN-WAIT-1 row has not
  (`recv_fin_state`, `RecvFinState`): `arrive_fin` (arrive.rs) is the only
  `recv.fin := true`; it moves SYN-RECEIVED and ESTABLISHED to CLOSE-WAIT and
  FIN-WAIT-1 to CLOSING or TIME-WAIT in the same call, and FIN-WAIT-1 is
  entered only from ESTABLISHED and SYN-RECEIVED, which have not taken it.
* outside an ECN timer hold, a four-tuple row with data outstanding
  (SND.UNA < SND.MAX) has its retransmission timer armed, or a clock so late
  that arming it saturates at FAR (`rto_armed`, `RtoArmed`): FAR is written to
  the timer only at SND.UNA = SND.MAX (the ACK of all data, the hold release,
  `Timers::NONE` at `start_sending`, `listen_again`, `close_row` and the
  TIME-WAIT restore), every other write is `now.saturating_add(rto)` or keeps an
  armed timer, a segment that occupies sequence space arms a timer that is off
  (`sent`, outside the hold), and the RTO changes only where the timer is
  rewritten (an RTT sample on an advancing ACK, the timeout's backoff).

`TcpLayerTopRowsInvPlus` carries it for every live row. The producers below
build each field from the old row's field and what a step changed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

/-- Our first initial SYN carries the row's ISS, and the SYNs with that
sequence number span at most SND.MAX - ISS. -/
def OurSynIss {Bf Rn : Type} (row : conn.Conn Bf Rn) (p : List Event) : Prop :=
  ∀ ours : Tx, (txs p).find? (·.seg.isInitialSyn) = some ours →
    ours.seg.header.seq = UInt32.ofNat row.send.iss.val ∧
    ((txs p).filter (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq)).foldl
      (fun n t => max n t.seg.segLen) 0 ≤ row.send.max.val - row.send.iss.val

/-- A SYN-SENT row: what OPEN zeroes and SYN-SENT never sets. -/
structure SynSentFresh {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ack_far      : row.timers.ack = seq.FAR
  unacked_zero : row.recv.unacknowledged = 0#u8
  urgent_clear : row.recv_cold.urgent_signaled = false
  no_kept_fin  : ¬ (row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
                   row.recv_cold.early_fin.val < row.recv.edge.val)
  no_owed      : owedReplies inc.agreed inc.proto = []
  ts_bytes_small : row.send_cold.ts_bytes.val < 2 ^ 31
  ts_bytes_at_le : row.send_cold.ts_bytes_at.val ≤ row.now.val
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  ece_clear      : row.ecn.ece_owed = false
  hold_clear     : row.ecn.timer_hold = false
  early_far      : row.recv_cold.early_fin = seq.FAR
  bytes_zero     : ∀ t, bytesSent inc.proto t = 0
  stamps_off     : row.agreed.stamps = .Off
  probe_far      : row.retrans.probe_since = seq.FAR
  our_syn        : OurSynIss row inc.proto
  ecn_off        : row.agreed.ecn = .Off
  active         : row.opened = .Active
  /-- RFC 6582 section 3.2 step 1: `recover` is the ISS (`seat_iss` seats both, and a
  SYN-SENT RTO sets it to SND.MAX - 1, the ISS). -/
  recover_iss    : row.congestion.recover = row.send.iss
  /-- Once our SYN is out no first-segment handoff is deferred (`arm_deferred_first`
  defers only with SND.MAX = SND.UNA, and `Conn::sent` clears it past SND.MAX). -/
  handoff_sent   : row.send.iss.val < row.send.max.val → row.retrans.first_handoff = .None
  not_fast       : row.congestion.recovery ≠ .Fast
  unsent_ts_offer : row.send.max = row.send.iss → row.send_cold.active_ts_offer = .Current
  /-- Our SYN is out and SND.NXT is back at the ISS only after a SYN-SENT retransmission
  timeout, which sets timeout recovery (`backoff` with `syn`, output.rs; `congestion::timeout`),
  so the SYN goes again in timeout recovery (RFC 6298 section 5.7, RFC 5681 section 3.1). -/
  rewound_timeout : row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
    row.congestion.recovery = .Timeout
  /-- Duplicate ACK processing has not granted Limited Transmit credit before establishment. -/
  limited_credit_zero : row.send_cold.limited_credit = 0#u8

/-- A SYN-RECEIVED row that sent an initial SYN and whose crossing marker is no
longer `Awaited` has counted the peer's crossing SYN,ACK (RFC 9293 section 3.5).
An active OPEN can receive the peer's SYN before sending its own initial SYN. -/
def CrossingTaken {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → (ourSyns inc.proto).any (·.isInitialSyn) = true →
    row.incarnation.send_cold.crossing ≠ .Awaited → (peerSyns inc.proto).any (·.isSynAck) = true

/-- The converse: an actively opened SYN-RECEIVED row whose crossing marker is `Awaited`
has no SYN,ACK among the peer's SYNs and has seen no crossing ACK. -/
def CrossingAwaited {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited →
      (peerSyns inc.proto).any (·.isSynAck) = false ∧ crossingAckSeen inc.proto = false

/-- A SYN-RECEIVED row that has not sent its SYN,ACK offers an unscaled receive window
(`offer_syn_window`; RFC 7323 section 2.2: the window of a SYN is never scaled). -/
def UnsentWnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.max = row.send.iss →
    row.recv.edge.val - row.recv.next.val ≤ 65535

/-- A SYN-RECEIVED row that has not sent its SYN,ACK is not awaiting a crossing
SYN,ACK: the marker is set only once our SYN has gone (`ISS < SND.MAX`), and
`start_sending` clears it. -/
def UnsentCrossing {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.max = row.send.iss →
    row.incarnation.send_cold.crossing ≠ .Awaited

/-- The peer's first processed initial SYN carries the row's IRS. -/
def PeerSynIrs {Bf Rn : Type} (row : conn.Conn Bf Rn) (p : List Event) : Prop :=
  ∀ theirs : Rx, (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some theirs →
    theirs.seg.header.seq = UInt32.ofNat row.recv.irs.val

/-- An actively opened SYN-RECEIVED row awaiting the crossing SYN,ACK has the log's two
initial SYNs as its own (RFC 9293 section 3.10.7.3, SYN-SENT fourth check: IRS is the
peer's SEG.SEQ; our SYN went with ISS). -/
def AwaitedSyns {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited → PeerSynIrs row inc.proto ∧ OurSynIss row inc.proto

/-- A SYN-RECEIVED row reopened from TIME-WAIT awaits no crossing SYN,ACK (RFC 9293
section 3.6.1, RFC 6191: the reopen takes a bare SYN; only SYN-SENT marks `Awaited`). -/
def ReopenedSettled {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.reopen.from_tw = true → row.incarnation.send_cold.crossing ≠ .Awaited

/-- Outside TIME-WAIT, a row that took the peer's FIN and has its delayed-ACK
timer running owes the ACK (RFC 9293 section 3.10.7.4, eighth check: the FIN is
acknowledged). Natively `arrive_fin` sets `ack_owed`; the timer is armed only by
`text_taken_delayed`; every `ack_owed := false` (the ACK sent, `to_listen`,
`close_row`, the reset of a reused row) also stops the timer. -/
def FinAckOwed {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → row.recv.fin = true →
    row.timers.ack ≠ seq.FAR → row.ack_owed = true

/-- An actively opened SYN-RECEIVED row awaiting the crossing SYN,ACK whose SYN
offered Timestamps that the peer's SYN left off (so they are off on the row):
Last.ACK.sent = RCV.NXT = IRS + 1 (the crossing SYN's text is not taken, RFC
9293 section 3.10.7.3), no data sent, the timestamp byte count of the send
side unset, no timestamp state on the log (RFC 7323 section 3.2: the peer's
SYN had no TSopt), and some SYN of ours carried the TSopt: our initial SYN.
Not every SYN of ours: the SYN,ACKs we sent carry no TSopt, since a SYN,ACK
carries one only if the SYN it answers did (RFC 7323 section 3.2). -/
def AwaitedFresh {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited →
    row.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer row = true →
    row.last_ack_sent = row.recv.next ∧ row.recv.next.val = row.recv.irs.val + 1 ∧
    (∀ t, bytesSent inc.proto t = 0) ∧ row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧ tsState inc.agreed inc.proto = none ∧
    (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true

/-- An actively opened SYN-RECEIVED row awaiting the crossing SYN,ACK owes no
ECN-Echo and its log has sent no ECT: it has sent only its SYN and SYN,ACKs
(RFC 3168 section 6.1.2: ECT only on data), and it owes ECN-Echo only after
taking CE-marked data, which it does from ESTABLISHED on. The crossing SYN,ACK
reads it where a non-ECN-setup SYN,ACK turns ECN off (RFC 3168 section 6.1.1). -/
def AwaitedQuiet {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited →
    row.ecn.ece_owed = false ∧ ectEver inc.proto = false

/-- A SYN-RECEIVED row has sent at most its SYN,ACK: SND.MAX <= ISS + 1 (RFC 9293
section 3.10.7.4: in SYN-RECEIVED only the SYN,ACK occupies sequence space; data and
a FIN wait for ESTABLISHED or leave SYN-RECEIVED). -/
def SynRecvMaxLe {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.max.val ≤ row.send.iss.val + 1

/-- The log of a crossing that awaits the peer's SYN,ACK: an active OPEN,
only initial SYNs processed, and our initial SYN sent first. -/
def AwaitedLogOk (p : List Event) : Prop :=
  passiveOpen p = false ∧ (∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true) ∧
    (∀ s, (ourSyns p).head? = some s → s.isInitialSyn = true) ∧
    (ourSyns p).any (·.isInitialSyn) = true


/-- A SYN-RECEIVED row awaiting the crossing SYN,ACK is of an active open: the
marker is set only at SYN-SENT's bare-SYN crossing (RFC 9293 section 3.10.7.3,
fourth check), after our initial SYN went and before any segment was
processed, and the peer's SYN processed then is initial; in SYN-RECEIVED only
an acceptable ACK is processed, and it moves the row on (section 3.10.7.4,
fifth check). The agreement at the crossing sets the send shift with the
scaling flag (RFC 7323 section 2.2: no Window Scale option, no shift), and
only the crossing SYN,ACK, which leaves `Awaited`, changes them after. -/
def AwaitedOpen {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → row.incarnation.send_cold.crossing = .Awaited →
    AwaitedLogOk inc.proto ∧ (row.agreed.scaling = .Off → row.agreed.send_shift.val = 0)

/-- A row past SYN-SENT without window scaling has send shift zero (RFC 7323
section 2.2: with no Window Scale option on both SYNs the shift is zero). Every
native write sets the two together: `agree` (on with the peer's shift, or off
with zero), `crossing_syn_ack` (on with the peer's shift), the reset of a reused
row and `Incarnation::EMPTY` (off with zero); the restore of a saved incarnation
puts back a pair that held. -/
def ShiftOff {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.state ≠ .SynSent →
    row.agreed.scaling = .Off → row.agreed.send_shift.val = 0

/-- A CLOSING row whose SYN is not yet acknowledged has no text queued (RFC
9293 section 3.10.4, CLOSE in SYN-RECEIVED: the FIN goes only when no data is
pending; SEND is refused after CLOSE). -/
def ClosingNoText {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .Closing → row.send.una = row.send.iss → row.send_buffer.len = 0#usize

/-- The congestion state of a SYN-RECEIVED row before the ACK of its SYN,ACK:
the congestion SMSS is the effective send MSS, no fast recovery and no previous
loss window. `agree` (the peer's SYN) and `accept_syn` open the congestion state
with the send MSS, and the two later writes in SYN-RECEIVED lower both together
(`path_mtu`, `icmp.rs`; `crossing_syn_ack`, `arrive.rs`). Only fast recovery
opens a previous loss window (RFC 6582 section 4), and in SYN-RECEIVED an ACK at
or below SND.UNA is answered with a reset (RFC 9293 section 3.10.7.4), so no
duplicate ACK is counted and fast recovery never starts. -/
structure SynRecvCong {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  mss_eq : row.congestion.mss = row.agreed.send_mss
  not_fast : row.congestion.recovery ≠ .Fast
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  /-- RFC 5681 section 3.1: the window a SYN-RECEIVED row opens with is at
  most the initial window of its SMSS (`agree`, `accept_syn`); an RTO sets
  one SMSS and `lowered_before_data` keeps the cap when SMSS falls. -/
  iw_cap : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val
  /-- No FIN is kept ahead of RCV.NXT: only `hold_fin` (`arrive_text`, after
  the ACK of the SYN,ACK has moved the row out of SYN-RECEIVED) writes
  `early_fin` other than FAR. `accept_syn` and `agree` leave it FAR (a
  LISTEN <SYN,FIN> keeps no FIN: `accept_syn` ignores it), the TIME-WAIT
  reopen clears `recv_cold`, and the crossing SYN keeps SYN-SENT's FAR. -/
  early_far : row.recv_cold.early_fin = seq.FAR
  /-- RFC 6582 section 3.2 step 1 ("recover is set to the initial send sequence number"):
  once the ISS is seated and until the SYN,ACK goes (SND.MAX = ISS), `recover` is the ISS.
  `seat_iss` sets both, the crossing SYN keeps SYN-SENT's, the TIME-WAIT reopen opens the
  congestion state at its ISS, and a retransmission timeout with nothing outstanding backs
  off without writing `recover`. -/
  recover_unsent : row.send.max = row.send.iss → row.isn ≠ conn.Isn.Due →
    row.congestion.recover = row.send.iss

/-- `SynRecvCong` of every SYN-RECEIVED row. -/
def SynRecvFresh {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → SynRecvCong row

/-- RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the initial window
used by a sender after a correctly transmitted SYN MUST be one segment". A
SYN-RECEIVED row whose log shows a lost SYN or SYN,ACK (`synLost`) has a
window of at most one SMSS, and so has a row about to send its SYN,ACK again
(SND.NXT = ISS with a SYN,ACK already sent): a SYN,ACK goes only at SND.NXT =
ISS (`plan_syn_received`), and after the first one only the RTO of the
SYN,ACK pulls SND.NXT back to ISS, setting the window to one SMSS
(`congestion.timeout`). A crossing SYN on a SYN-SENT row whose SYN was resent
opens the window at one SMSS (`agree`, `RowRecovery.syn_resent_timeout`).
A SYN,ACK sent has moved SND.MAX past the ISS. -/
def SynRecvLost {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived →
    ((ourSyns inc.proto).any (·.isSynAck) = true → row.send.iss.val < row.send.max.val) ∧
    ((synLost inc.proto = true ∨
      (row.send.next = row.send.iss ∧ (ourSyns inc.proto).any (·.isSynAck) = true)) →
      row.congestion.cwnd.val ≤ row.congestion.mss.val)

/-- The four congestion facts of a row whose SYN is unacknowledged, as
`SynRecvCong` has them: SMSS is the send MSS, no fast recovery, no previous loss
window and a window within the initial window (RFC 5681 section 3.1). -/
structure SynUnackedCong {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  mss_eq : row.congestion.mss = row.agreed.send_mss
  not_fast : row.congestion.recovery ≠ .Fast
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  iw_cap : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val

/-- A FIN-WAIT-1 or CLOSING row whose SYN is unacknowledged (SND.UNA = ISS, a CLOSE in
SYN-RECEIVED, then the peer's FIN) keeps the congestion state of SYN-RECEIVED (`SynUnackedCong`) and,
when its log shows a lost SYN or SYN,ACK or it is about to send its SYN,ACK
again, a window of one SMSS (RFC 5681 section 3.1, as `SynRecvLost`). CLOSE
leaves the congestion state; a duplicate ACK needs SND.UNA > ISS (`arrive.rs`,
RFC 5681 section 2), so fast recovery does not start and no previous loss window
opens; the RTO sets one SMSS; a Packet Too Big lowers SMSS and the window
together (`lowered_before_data` at SND.UNA = ISS, `icmp.rs`). -/
def Fw1SynCong {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.una = row.send.iss →
    SynUnackedCong row ∧
    ((synLost inc.proto = true ∨
      (row.send.next = row.send.iss ∧ (ourSyns inc.proto).any (·.isSynAck) = true)) →
      row.congestion.cwnd.val ≤ row.congestion.mss.val)

/-- A SYN-RECEIVED row must have used its local SYN sequence number before ECN marking. -/
def EcnMayMarkReady {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.iss.val < row.send.max.val

theorem ecnMayMarkReady_of_not_synRecv {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (state : row.state ≠ .SynReceived) : EcnMayMarkReady row :=
  fun syn => (state syn).elim

theorem ecnMayMarkReady_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max) :
    EcnMayMarkReady row' → EcnMayMarkReady row := by
  unfold EcnMayMarkReady
  rw [state, iss, max]
  exact id

/-- The states past SYN-SENT in which our SYN can be unacknowledged. -/
def SynUnackedState (st : conn.State) : Prop :=
  st = .SynReceived ∨ st = .FinWait1 ∨ st = .Closing

/-- In SYN-RECEIVED, FIN-WAIT-1 and CLOSING with our SYN unacknowledged
(SND.UNA = ISS), a <SYN,ACK> the log owes on a row whose SYN has gone is owed
with an ACK. The arrivals that demand a <SYN,ACK>
are LISTEN's SYN and the reopen SYN, which leave SND.MAX = ISS
(`start_sending`), and SYN-SENT's crossing SYN, which sets `ack_owed` (RFC 9293
section 3.10.7.3, fourth check). The first segment sent after the demand
answers it (`owedStep`), and every `ack_owed := false` either sends a segment
or leaves the four-tuple states (`to_listen`, `close_row`). -/
def SynAckAckOwed {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SynUnackedState row.state → row.send.una = row.send.iss →
    Reply.synAck ∈ owedReplies inc.agreed inc.proto →
    row.send.max = row.send.iss ∨ row.ack_owed = true

/-- The values read when choosing the ISS for an unsent SYN. The first handoff
can be armed only after the ISS is seated. A timeout on the deferred SYN can
then record an ECN reduction at the SYN's sequence position. While the ISS is
still to be seated no segment has gone out, so no retransmission timer has run,
no loss was detected and no ECN-Echo was processed: no ECN timer hold is set
(`handle_ece` sets it, src/arrive.rs) and the log `inc` holds no reduction
(RFC 3168 section 6.1.2; `lastReductionOffset = none`). -/
def SeatReads {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss →
    row.isn = .Due →
    row.ecn.reduced_until.val < seq.CYCLE.val ∧ row.retrans.first_handoff = .None ∧
      row.ecn.timer_hold = false ∧ lastReductionOffset inc.agreed (entries inc.log) = none ∧
        row.congestion.mss.val < row.congestion.cwnd.val

/-- A SYN-RECEIVED row whose ISS is still to be chosen (`isn = Due`, its first
SYN not sent) was opened passively: by `accept_syn` (`opened = Passive`) or by
the TIME-WAIT reopen (`from_tw`), so its peer SYN is passive
(`RowMatchesInc.syn_recv_passive`). `start_sending` sets `Due` (`accept_syn`,
the reopen, and connect, in SYN-SENT); a SYN-SENT row seats its ISS before it
takes a bare SYN (lib.rs `seat_syn_iss` before `arrive_syn_sent`), so an
actively opened SYN-RECEIVED row is never `Due`. -/
def IsnDuePassive {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived →
    row.send.max = row.send.iss →
    row.isn = .Due →
    row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true

/-- A SYN-RECEIVED row holds no new data for an ECN timer (RFC 3168 section 6.1.2):
only `handle_ece` sets the hold, in `accept_ack` (src/arrive.rs), which a SYN-RECEIVED
row reaches only after `ack_of_syn` has moved it out of SYN-RECEIVED; `accept_syn`
opens LISTEN's row with the hold clear, the TIME-WAIT reopen clears the ECN state,
and SYN-SENT never holds (`SynSentFresh.hold_clear`). -/
def SynRecvUnheld {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.ecn.timer_hold = false

/-- A row whose SYN or SYN,ACK handshake is open runs no delayed-ACK or persist timer and has
no keep-alive probe unanswered: `start_sending` (`connect`, `accept_syn`) stops every timer and
`start_idle` zeroes the probes; only `text_taken_delayed` arms the delayed ACK (ESTABLISHED and
the FIN-WAITs), `arm_persist` runs only for a `Planned::Held` plan (never in SYN-SENT or
SYN-RECEIVED), `Conn::sent` arms persist only at SND.NXT = SND.UNA, where these states send
their SYN or SYN,ACK, `expire` arms it only once the SYN is acknowledged, and `idle_sent`
counts a probe only below SND.NXT, where these states send nothing (src/output.rs). -/
def SynTimersQuiet {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynSent ∨ row.state = .SynReceived →
    row.timers.ack = seq.FAR ∧ row.timers.persist = seq.FAR ∧ row.probes_unanswered = 0#u8

/-- Outside an ECN timer hold, a four-tuple row with data outstanding has its
retransmission timer armed, or a clock at which arming the timer saturates at
FAR (`now.saturating_add(rto)`, with the RTO floor of 1 s). -/
def RtoArmed {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.ecn.timer_hold = false →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val

/-- CLOSE-WAIT is entered only by taking the peer's FIN (`arrive_fin`, which sets
`recv.fin` in the same call), and FIN-WAIT-1 leaves on the peer's FIN (RFC 9293
section 3.10.7.4, eighth check). -/
abbrev RecvFinState {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.state = .CloseWait → row.recv.fin = true) ∧ (row.state = .FinWait1 → row.recv.fin = false)

/-- Our `<FIN>`, once sent, lies past ISS: the SYN takes ISS (RFC 9293 section 3.3.1), and
`sent` (output.rs:1368) writes `Fin::Sent(plan.seq + plan.text)` only for a FIN plan, which
never carries the SYN and goes at SND.NXT > ISS (`plan_syn_received`, `plan_open`: a plan at
SND.NXT = ISS is the SYN's), or again at the FIN's own position (`plan_resend`). -/
abbrev FinPastIss {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
    row.send.iss.val < at'.val ∧ at'.val < row.send.max.val

/-- While our SYN is unacknowledged (SND.UNA = ISS, in SYN-SENT, SYN-RECEIVED,
FIN-WAIT-1 or CLOSING) no ECN timer hold is set, and a window of at most one SMSS
has its reduction marker at the data end. `handle_ece` (arrive.rs) runs before
`advance_una` and sets the hold only when cwnd <= SMSS and the data end passes
`reduced_until`; an RTO that cuts cwnd to one SMSS sets `reduced_until := SND.MAX`
(`retransmit_timeout`, output.rs), `backoff_waiting_first` sets it to ISS + 1 or
SND.MAX, an ECE cut sets it to the data end, `lowered_before_data` keeps cwnd above
SMSS when it was, and no data goes before the SYN is acknowledged. Before the
SYN has gone (SND.UNA = SND.MAX = ISS) a window of at most one SMSS has its marker
past the SYN, at ISS + 1: only `backoff_waiting_first` writes the marker then (ISS + 1,
its `syn` being SND.UNA = ISS), the full RTO and every ACK need something sent, and a
crossing SYN that opens the window at one SMSS follows such a timeout. -/
def IssGuard {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
      row.state = .Closing) →
    row.send.una = row.send.iss →
    row.ecn.timer_hold = false ∧
      (row.congestion.cwnd.val ≤ row.congestion.mss.val →
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) ∧
      (row.send.max = row.send.iss → row.congestion.cwnd.val ≤ row.congestion.mss.val →
        (core.num.U64.saturating_add row.send.iss 1#u64).val ≤ row.ecn.reduced_until.val)

/-- In fast recovery SND.UNA is at most `recover` (RFC 6582 section 3.2): fast
recovery starts with `recover` at SND.MAX - 1 and SND.UNA below SND.MAX
(`enter_fast_recovery`, `enter_sack_recovery`, arrive.rs), and an ACK past
`recover` leaves it (`recovery_ack`, congestion.rs; the ECN-Echo branch of
`advance_una`, arrive.rs). -/
def FastUnaLe {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.congestion.recovery = .Fast →
    row.send.una.val ≤ row.congestion.recover.val

/-- In fast recovery with ECN on, `recover` is below `reduced_until`: an entry to fast
recovery sets `recover` to SND.MAX - 1 and, with ECN on, `reduced_until` to SND.MAX
(`enter_sack_recovery` and the third duplicate ACK, arrive.rs); while fast recovery
lasts `handle_ece` does not cut (its guard holds, SND.UNA <= `recover` <
`reduced_until`), and the steps that set `reduced_until` otherwise (RTO, zero-window
probe timeout) leave fast recovery. -/
def FastRecoverLtRu {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.agreed.ecn = conn.Ecn.On → row.congestion.recovery = .Fast →
    row.congestion.recover.val < row.ecn.reduced_until.val

/-- In timeout recovery nothing else is owed again, and SND.NXT, while below SND.MAX, is at
most the end of the timer's contiguous resend from SND.UNA (RFC 5681 section 3.1, RFC 6298
section 5): the retransmission timeout pulls SND.NXT back to SND.UNA (to the ISS in SYN-SENT)
and owes nothing (`backoff`, output.rs), each send from SND.NXT in timeout recovery moves
`timer_resent_end` with it (`sent`), a refused send moves SND.NXT to SND.MAX
(`refused_after_sent`), a resend owed again only enters or follows fast recovery, and any ACK
of new data ends timeout recovery (`open_ack`, congestion.rs). -/
def TimeoutResendCursor {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.congestion.recovery = .Timeout →
    row.incarnation.resend = .No ∧ (row.send.next.val < row.send.max.val →
      row.send.next.val ≤ max row.send.una.val row.send_cold.timer_resent_end.val)

/-- cwnd and ssthresh are at most the largest advertised window, 65535 * 2^14
octets (`LARGEST_WINDOW`, congestion.rs): every raise of cwnd is capped there
(`open_ack`, `recovery_ack`, `duplicate_ack`, the CUBIC steps), ssthresh starts
there (`Congestion::new`) and is otherwise half a flight or a fraction of cwnd,
and cwnd := ssthresh keeps the bound (Linux `snd_cwnd_clamp`). -/
def CwndLeLargest {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state →
    row.congestion.cwnd.val ≤ 1073725440 ∧ row.congestion.ssthresh.val ≤ 1073725440

/-- In SYN-SENT a retransmission timeout of our SYN leaves cwnd at most one SMSS
(RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the initial window used by
a sender after a correctly transmitted SYN MUST be one segment"): `timeout` and
`cubic_timeout` (congestion.rs) set cwnd := mss and recovery := Timeout, and in
SYN-SENT no ACK grows cwnd. Stated at SND.UNA = ISS, where `IssGuard` reads it and where a
path MTU cut keeps a window of one SMSS (`PathMtuWindow`). -/
def SynSentTimeoutCwnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynSent → row.congestion.recovery = .Timeout → row.send.una = row.send.iss →
    row.congestion.cwnd.val ≤ row.congestion.mss.val

/-- SMSS is positive on every row with a four-tuple (RFC 9293 section 3.7.1: a SYN or
SYN,ACK leaving Eff.snd.MSS = 0, no room for text, is answered with a reset: LISTEN,
TIME-WAIT reopen, SYN-SENT and the crossed SYN,ACK (`crossing_syn_ack_no_send_room`);
OPEN starts at the default MSS; a path MTU cut keeps it positive). -/
def MssPos {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → 0 < row.congestion.mss.val

/-- ssthresh is at least one SMSS, and so is cwnd outside fast recovery (RFC 3168 section
6.1.2: "the value of the congestion window is bounded below by a value of one MSS"; RFC 5681
section 3.1 equation 4: ssthresh = max(FlightSize / 2, 2 * SMSS)). cwnd starts at the initial
window or one SMSS, a timeout sets it to SMSS, growth only raises it, an ECN-Echo cut takes it
to at least SMSS (`handle_ece`), and every exit from fast recovery leaves it at ssthresh or at
least SMSS (`recovery_ack`, the ECN-Echo full-ACK exit); ssthresh is set to at least 2 SMSS
(`loss_threshold`, `cubic_ssthresh`) or lowered only to such a value or to cwnd outside fast
recovery; a path MTU cut only lowers SMSS. In fast recovery cwnd may deflate below SMSS
(RFC 6582 section 3.2 step 3), but not while SND.UNA is still where a persist probe went before
fast recovery began (`probe_at`, set only with nothing outstanding): no partial ACK has come, so
cwnd is still at least the window fast recovery began with, and a timeout of that probe alone,
which ends fast recovery keeping cwnd, leaves it at least SMSS. A probe goes only once our SYN is
acknowledged (no text before), so until then the position is unset (`FAR`). -/
def CwndFloor {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state →
    row.congestion.mss.val ≤ row.congestion.ssthresh.val ∧
    (row.congestion.recovery ≠ .Fast ∨ row.retrans.probe_at = row.send.una →
      row.congestion.mss.val ≤ row.congestion.cwnd.val) ∧
    (row.retrans.probe_at = seq.FAR ∨
      row.send.iss.val < row.send.una.val ∧ row.retrans.probe_at.val ≤ row.send.una.val)

/-- The row reads kept outside `RowMatchesInc` for the row `row` against its
last log `inc`. -/
structure RowReads {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ka_off_probes  : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8
  tw_probes_zero : row.state = .TimeWait → row.probes_unanswered = 0#u8
  ecn_off_quiet  : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false
  ecn_may_mark   : HasFourTuple row.state → row.state ≠ .SynSent → EcnMayMarkReady row → row.agreed.ecn = conn.Ecn.On →
                     TcpProtoSpec.ecnMayMark inc.proto = true
  tw_no_handoff  : row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None
  challenge_sync : HasFourTuple row.state → row.challenge.window_ms.val ≤ row.now.val ∧
                     ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
                       TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
                         (entries inc.log) row.challenge.window_ms.val
  syn_sent       : row.state = .SynSent → SynSentFresh row inc
  probe_sync     : HasFourTuple row.state →
                     (row.retrans.probe_seen = true ↔
                       ((withPrefix inc.proto).any fun pe => match pe.2 with
                         | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
                     (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true)
  crossing_taken : CrossingTaken row inc
  crossing_awaited : CrossingAwaited row inc
  unsent_wnd : UnsentWnd row
  unsent_crossing : UnsentCrossing row
  awaited_syns : AwaitedSyns row inc
  reopened_settled : ReopenedSettled row
  fin_ack_owed : FinAckOwed row
  awaited_fresh : AwaitedFresh row inc
  synrecv_max : SynRecvMaxLe row
  awaited_open : AwaitedOpen row inc
  awaited_quiet : AwaitedQuiet row inc
  syn_unseen : row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row
  synack_head : HasFourTuple row.state → row.state ≠ .TimeWait →
    TcpLayerTopRowSynUnacked.SynAckOwedHead inc
  shift_off : ShiftOff row
  closing_no_text : ClosingNoText row
  synack_ack : SynAckAckOwed row inc
  seat_reads : SeatReads row inc
  syn_recv_fresh : SynRecvFresh row
  rto_armed : RtoArmed row
  syn_recv_lost : SynRecvLost row inc
  fw1_syn_cong : Fw1SynCong row inc
  recv_fin_state : RecvFinState row
  fin_past_iss : FinPastIss row
  fast_una_le : FastUnaLe row
  cwnd_le_largest : CwndLeLargest row
  iss_guard : IssGuard row
  isn_due_passive : IsnDuePassive row
  syn_sent_timeout : SynSentTimeoutCwnd row
  mss_pos : MssPos row
  fast_recover_lt_ru : FastRecoverLtRu row
  syn_recv_unheld : SynRecvUnheld row
  syn_timers_quiet : SynTimersQuiet row
  timer_resend_cursor : TimeoutResendCursor row
  cwnd_floor : CwndFloor row

section
variable {Bf Rn : Type}

theorem four_of_timeWait {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    HasFourTuple row.state := by
  rw [h]; trivial

/-- A row without a four-tuple (CLOSED or LISTEN) has every row read. -/
theorem RowReads.of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowReads row inc where
  ka_off_probes four := absurd four h
  tw_probes_zero tw := absurd (four_of_timeWait tw) h
  ecn_off_quiet four := absurd four h
  ecn_may_mark four := absurd four h
  tw_no_handoff tw := absurd (four_of_timeWait tw) h
  challenge_sync four := absurd four h
  syn_sent st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  probe_sync four := absurd four h
  crossing_taken st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  crossing_awaited st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  unsent_wnd st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  unsent_crossing st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  awaited_syns st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  reopened_settled st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  fin_ack_owed four := absurd four h
  awaited_fresh st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  synrecv_max st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  awaited_open st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  awaited_quiet st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  syn_unseen _ := TcpLayerTopRowSynUnacked.unseen_of_not_four h
  synack_head four := absurd four h
  shift_off four := absurd four h
  closing_no_text st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  synack_ack st _ := absurd (show HasFourTuple row.state by
    rcases st with st | st | st <;> rw [st] <;> trivial) h
  seat_reads st := absurd (show HasFourTuple row.state by
    rcases st with st | st <;> rw [st] <;> trivial) h
  isn_due_passive st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  syn_recv_unheld st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  syn_timers_quiet st := absurd (show HasFourTuple row.state by
    rcases st with st | st <;> rw [st] <;> trivial) h
  syn_recv_fresh st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  rto_armed four := absurd four h
  syn_recv_lost st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  fw1_syn_cong st := absurd (show HasFourTuple row.state by
    rcases st with st | st <;> rw [st] <;> trivial) h
  recv_fin_state := ⟨fun st => absurd (show HasFourTuple row.state by rw [st]; trivial) h,
    fun st => absurd (show HasFourTuple row.state by rw [st]; trivial) h⟩
  fin_past_iss four := absurd four h
  fast_una_le four := absurd four h
  cwnd_le_largest four := absurd four h
  fast_recover_lt_ru four := absurd four h
  timer_resend_cursor four := absurd four h
  iss_guard st := absurd (show HasFourTuple row.state by
    rcases st with st | st | st | st <;> rw [st] <;> trivial) h
  syn_sent_timeout st := absurd (show HasFourTuple row.state by rw [st]; trivial) h
  mss_pos four := absurd four h
  cwnd_floor four := absurd four h

/-! ## `syn_unseen` and `synack_head` -/

/-- TIME-WAIT reads neither. -/
theorem synUnseen_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row :=
  fun ntw => absurd h ntw

/-- A row with no probe seen: OPEN, `accept_syn`, the TIME-WAIT reopen. -/
theorem synUnseen_of_probe_false {row : conn.Conn Bf Rn} (h : row.retrans.probe_seen = false) :
    row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row :=
  fun _ => TcpLayerTopRowSynUnacked.unseen_of_probe_false h

/-- A step that keeps the state, ISS, SND.UNA and the probe mark. -/
theorem synUnseen_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una)
    (probe : row'.retrans.probe_seen = row.retrans.probe_seen) :
    row'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row' :=
  fun ntw => TcpLayerTopRowSynUnacked.unseen_of_same (old (state ▸ ntw)) state iss una probe

/-- TIME-WAIT reads no owed <SYN,ACK>. -/
theorem synackHead_of_tw {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.state = .TimeWait) :
    HasFourTuple row.state → row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc :=
  fun _ ntw => absurd h ntw

/-- The owed list of the row's log, read off the log alone. -/
theorem synackHead_of_head {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowSynUnacked.SynAckOwedHead inc) :
    HasFourTuple row.state → row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc :=
  fun _ _ => h

/-- A step that keeps the state and the projected log. -/
theorem synackHead_of_log {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (state : row'.state = row.state) (agreed : inc'.agreed = inc.agreed)
    (proto : inc'.proto = inc.proto) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' :=
  fun four ntw =>
    TcpLayerTopRowSynUnacked.owedHead_of_log (old (state ▸ four) (state ▸ ntw)) agreed proto

/-- A step that keeps the state and appends no arrival to the log. -/
theorem synackHead_of_noRx {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (state : row'.state = row.state) (agreed : inc'.agreed = inc.agreed)
    (es : List TcpProtoSpec.Event) (proto : inc'.proto = inc.proto ++ es)
    (hes : ∀ e ∈ es, e.rx? = none) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := by
  intro four ntw
  unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
  rw [agreed, proto]
  exact TcpLayerTopRowSynUnacked.head_append_noRx inc.proto es hes (old (state ▸ four) (state ▸ ntw))

/-- A step that keeps the state and appends to a log past the peer's SYN. -/
theorem synackHead_of_synced {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (state : row'.state = row.state) (agreed : inc'.agreed = inc.agreed)
    (es : List TcpProtoSpec.Event) (proto : inc'.proto = inc.proto ++ es)
    (hps : (TcpProtoSpec.peerSyn inc.proto).isSome = true) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := by
  intro four ntw
  unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
  rw [agreed, proto]
  exact TcpLayerTopRowSynUnacked.head_append_synced inc.proto es hps (old (state ▸ four) (state ▸ ntw))

/-! ## `synack_ack` and `seat_reads` -/

/-- A row outside SYN-RECEIVED, FIN-WAIT-1 and CLOSING. -/
theorem synAckAck_of_state {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ SynUnackedState row.state) : SynAckAckOwed row inc := fun st => absurd st h

theorem synAckAck_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : SynAckAckOwed row inc := synAckAck_of_state (by
  rintro (st | st | st) <;> exact h (by rw [st]; trivial))

theorem synAckAck_of_tw {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.state = .TimeWait) :
    SynAckAckOwed row inc := synAckAck_of_state (by
  rintro (st | st | st) <;> rw [st] at h <;> cases h)

/-- A row in one of the given states, none of them SYN-RECEIVED, FIN-WAIT-1 or CLOSING. -/
theorem notSynUnacked_of_ne {st : conn.State} (h1 : st ≠ .SynReceived) (h2 : st ≠ .FinWait1)
    (h3 : st ≠ .Closing) : ¬ SynUnackedState st := by
  rintro (e | e | e)
  · exact h1 e
  · exact h2 e
  · exact h3 e

/-- A log that owes no <SYN,ACK>. -/
theorem synAckAck_of_notMem {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : Reply.synAck ∉ owedReplies inc.agreed inc.proto) : SynAckAckOwed row inc :=
  fun _ _ hm => absurd hm h

/-- A row whose SYN has been acknowledged. -/
theorem synAckAck_of_acked {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.una ≠ row.send.iss) : SynAckAckOwed row inc := fun _ hu => absurd hu h

/-- A row whose SYN has not gone (`start_sending`: LISTEN's SYN, the reopen SYN). -/
theorem synAckAck_of_max {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max = row.send.iss) : SynAckAckOwed row inc := fun _ _ _ => Or.inl h

/-- A row that owes an ACK (the crossing SYN). -/
theorem synAckAck_of_ack {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.ack_owed = true) : SynAckAckOwed row inc := fun _ _ _ => Or.inr h

/-- A step that owes a <SYN,ACK> only where the old log did and keeps the
disjunct. -/
theorem synAckAck_of_mono {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc)
    (st : SynUnackedState row'.state → SynUnackedState row.state)
    (una : row'.send.una = row'.send.iss → row.send.una = row.send.iss)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (keep : row.send.max = row.send.iss ∨ row.ack_owed = true →
      row'.send.max = row'.send.iss ∨ row'.ack_owed = true) :
    SynAckAckOwed row' inc' := fun hst hu hm => keep (old (st hst) (una hu) (owed hm))

/-- A step that keeps the state, the projected log, the send sequence and the
owed ACK. -/
theorem synAckAck_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row'.ack_owed = row.ack_owed) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_mono old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h)
    (fun h => by rw [agreed, proto] at h; exact h)
    (fun h => by rw [max, iss, ack]; exact h)

/-- A step whose log owes a <SYN,ACK> only where the old log did, that keeps
the state, the send sequence and the owed ACK. -/
theorem synAckAck_of_owed {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row'.ack_owed = row.ack_owed) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_mono old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h) owed
    (fun h => by rw [max, iss, ack]; exact h)

/-- A step that keeps the state and the send sequence, owes a <SYN,ACK> only
where the old log did, and clears no owed ACK. -/
theorem synAckAck_of_step {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_mono old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h) owed
    (fun h => by rw [max, iss]; exact h.imp id ack)

/-- A step that appends no arrival to the log, keeps the state and the send
sequence, and clears no owed ACK. -/
theorem synAckAck_of_noRx {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (agreed : inc'.agreed = inc.agreed)
    (es : List TcpProtoSpec.Event) (proto : inc'.proto = inc.proto ++ es)
    (hes : ∀ e ∈ es, e.rx? = none)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_step old state
    (fun h => by
      rw [agreed, proto] at h
      exact TcpLayerTopRowSynUnacked.mem_append_noRx _ _ hes h) max iss ack una

/-- A step that appends to a log past the peer's SYN, keeps the state and the
send sequence, and clears no owed ACK. -/
theorem synAckAck_of_synced {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (agreed : inc'.agreed = inc.agreed)
    (es : List TcpProtoSpec.Event) (proto : inc'.proto = inc.proto ++ es)
    (hps : (TcpProtoSpec.peerSyn inc.proto).isSome = true)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_step old state
    (fun h => by
      rw [agreed, proto] at h
      exact TcpLayerTopRowSynUnacked.mem_append_synced _ _ hps h) max iss ack una

/-- A log whose last segment we sent is no reset and that took no arrival after
it owes no <SYN,ACK> (the segment answered the head). -/
theorem synAckAck_of_sent {row : conn.Conn Bf Rn} {inc : Inc Msg} {p : List TcpProtoSpec.Event}
    {x : TcpProtoSpec.Tx} (es : List TcpProtoSpec.Event)
    (proto : inc.proto = p ++ [.sent x] ++ es) (hes : ∀ e ∈ es, e.rx? = none)
    (hrst : x.seg.header.flags.rst = false)
    (head : TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed p) : SynAckAckOwed row inc :=
  synAckAck_of_notMem (by
    rw [proto]
    exact fun h => TcpLayerTopRowSynUnacked.notMem_snoc_sent hrst head
      (TcpLayerTopRowSynUnacked.mem_append_noRx _ _ hes h))

/-- The delayed-ACK timer step owes the ACK when it fires and keeps it
otherwise: it clears no owed ACK. -/
theorem tickAck_mono {row row1 : conn.Conn Bf Rn} {now at' origAck : U64} {a' origOwed : Bool}
    (horigOwed : origOwed = row.ack_owed)
    (hack_s : if origAck.val ≤ now.val ∧ origAck.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = origOwed ∧ at' = origAck)
    (hrow1_owed : row1.ack_owed = a') : row.ack_owed = true → row1.ack_owed = true := by
  intro h
  rw [hrow1_owed]
  split at hack_s
  · exact hack_s.1
  · rw [hack_s.1, horigOwed]
    exact h

theorem seatReads_of_lt {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.ecn.reduced_until.val < seq.CYCLE.val)
    (handoff : row.retrans.first_handoff = .None) (hold : row.ecn.timer_hold = false)
    (log : lastReductionOffset inc.agreed (entries inc.log) = none)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val) : SeatReads row inc :=
  fun _ _ _ => ⟨h, handoff, hold, log, cw⟩

/-- A row with no ECN reduction recorded (`EcnState::OFF`) and no first-segment
handoff pending (`start_sending`), on a log with no reduction. -/
theorem seatReads_of_zero {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.ecn.reduced_until = 0#u64)
    (handoff : row.retrans.first_handoff = .None) (hold : row.ecn.timer_hold = false)
    (log : lastReductionOffset inc.agreed (entries inc.log) = none)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val) : SeatReads row inc := by
  have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  refine seatReads_of_lt ?_ handoff hold log cw
  rw [h, hc]
  simp

theorem seatReads_of_tw {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.state = .TimeWait) :
    SeatReads row inc := fun st => by rcases st with st | st <;> rw [st] at h <;> cases h

theorem seatReads_of_sent {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.send.max ≠ row.send.iss) :
    SeatReads row inc := fun _ hm => absurd hm h

theorem seatReads_of_state {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) : SeatReads row inc := by
  intro st _
  rcases st with st | st
  · exact absurd st h.1
  · exact absurd st h.2

theorem seatReads_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : ¬ HasFourTuple row.state) :
    SeatReads row inc :=
  seatReads_of_state ⟨fun st => h (by rw [st]; trivial), fun st => h (by rw [st]; trivial)⟩

/-- Entries that record no reduction for `lastReductionOffset` (RFC 3168
section 6.1.2): no `cwndReduced`, timeout, loss or congestion record. -/
def NoRedEntry {M : Type} : Entry M → Prop
  | .wire (.cwndReduced _) => False
  | .timerExpired _ => False
  | .lossDetected _ _ => False
  | .congestion _ _ => False
  | _ => True

theorem noRed_nil {M : Type} : ∀ x ∈ ([] : List (Entry M)), NoRedEntry x :=
  fun _ h => absurd h (List.not_mem_nil)

theorem noRed_cons {M : Type} {e : Entry M} {es : List (Entry M)} (h : NoRedEntry e)
    (t : ∀ x ∈ es, NoRedEntry x) : ∀ x ∈ e :: es, NoRedEntry x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact t x hx

/-- Appending entries that record no reduction keeps a log with no reduction. -/
theorem lastReductionOffset_append_noRed {M : Type} (a : Agreed) (tr : List (Entry M)) :
    ∀ (es : List (Entry M)), lastReductionOffset a tr = none → (∀ e ∈ es, NoRedEntry e) →
      lastReductionOffset a (tr ++ es) = none := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro h _; rw [List.append_nil]; exact h
  | append_singleton es e ih =>
    intro h hq
    have h0 := ih h (fun x hx => hq x (List.mem_append_left _ hx))
    have he : NoRedEntry e := hq e (List.mem_append_right _ (List.mem_singleton_self e))
    rw [← List.append_assoc]
    unfold lastReductionOffset at h0 ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, h0]
    simp only [List.foldl_cons, List.foldl_nil]
    cases e with
    | wire w => cases w <;> first | exact False.elim he | rfl
    | timerExpired t => exact False.elim he
    | lossDetected t y => exact False.elim he
    | congestion t c => exact False.elim he
    | _ => rfl

/-- A step that keeps the state, the send sequence, the ECN reduction, the ISS
choice and the first-segment handoff, and that sets no ECN timer hold and
records no reduction where the old row had none (`rest`). -/
theorem seatReads_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (old : SeatReads row inc)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val →
      row'.congestion.mss.val < row'.congestion.cwnd.val)
    (rest : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → row.ecn.timer_hold = false →
      lastReductionOffset inc.agreed (entries inc.log) = none →
      row'.ecn.timer_hold = false ∧ lastReductionOffset inc'.agreed (entries inc'.log) = none) :
    SeatReads row' inc' := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  rw [reduced, handoff]
  obtain ⟨h1, h2, h3, h4, h5⟩ := old st hm due
  obtain ⟨r3, r4⟩ := rest st hm due h3 h4
  exact ⟨h1, h2, r3, r4, cw h5⟩

/-- `seatReads_of_same` for a step that appends to the log entries that record
no reduction. -/
theorem seatReads_of_append {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (old : SeatReads row inc)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val →
      row'.congestion.mss.val < row'.congestion.cwnd.val)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → ∀ e ∈ es, NoRedEntry e) : SeatReads row' inc' :=
  seatReads_of_same old state max iss reduced isn handoff cw (fun st hm due h0 h => ⟨by rw [hold]; exact h0, by
    rw [agreed, log]; exact lastReductionOffset_append_noRed _ _ es h (quiet st hm due)⟩)

/-- The handoff armed on the segment `prepare` just built: the row's ISS is
seated or its SYN has gone (`plan_row` seats an unsent ISS before planning), so
the new handoff is on no row still to seat its ISS. -/
theorem seatReads_of_armed {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (isn : row'.isn = row.isn)
    (seated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss) : SeatReads row' inc := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  exact absurd hm (seated due st)

/-! ## `syn_recv_unheld` -/

theorem synRecvUnheld_of_state {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    SynRecvUnheld row := fun st => absurd st h

theorem synRecvUnheld_of_clear {row : conn.Conn Bf Rn} (h : row.ecn.timer_hold = false) :
    SynRecvUnheld row := fun _ => h

/-- A step that keeps the state and the hold. -/
theorem synRecvUnheld_of_same {row row' : conn.Conn Bf Rn} (old : SynRecvUnheld row)
    (state : row'.state = row.state) (hold : row'.ecn.timer_hold = row.ecn.timer_hold) :
    SynRecvUnheld row' := fun st => by
  rw [hold]; exact old (state ▸ st)

/-- A step that keeps the state and only clears the hold. -/
theorem synRecvUnheld_of_mono {row row' : conn.Conn Bf Rn} (old : SynRecvUnheld row)
    (state : row'.state = row.state)
    (hold : row'.ecn.timer_hold = true → row.ecn.timer_hold = true) :
    SynRecvUnheld row' := fun st => by
  cases h : row'.ecn.timer_hold
  · rfl
  · have := old (state ▸ st); rw [hold h] at this; cases this

/-! ## `syn_timers_quiet` -/

theorem synTimersQuiet_of_state {row : conn.Conn Bf Rn}
    (h : row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) : SynTimersQuiet row :=
  fun st => by rcases st with st | st; exact absurd st h.1; exact absurd st h.2

theorem synTimersQuiet_of_vals {row : conn.Conn Bf Rn} (ack : row.timers.ack = seq.FAR)
    (persist : row.timers.persist = seq.FAR) (probes : row.probes_unanswered = 0#u8) :
    SynTimersQuiet row := fun _ => ⟨ack, persist, probes⟩

/-- A step that keeps the state, the delayed-ACK and persist deadlines and the probes. -/
theorem synTimersQuiet_of_same {row row' : conn.Conn Bf Rn} (old : SynTimersQuiet row)
    (state : row'.state = row.state) (ack : row'.timers.ack = row.timers.ack)
    (persist : row'.timers.persist = row.timers.persist)
    (probes : row'.probes_unanswered = row.probes_unanswered) : SynTimersQuiet row' := fun st => by
  rw [ack, persist, probes]; exact old (state ▸ st)

/-! ## `isn_due_passive` -/

theorem isnDuePassive_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    IsnDuePassive row := fun st => by rw [st] at h; cases h

theorem isnDuePassive_of_sent {row : conn.Conn Bf Rn} (h : row.send.max ≠ row.send.iss) :
    IsnDuePassive row := fun _ hm => absurd hm h

theorem isnDuePassive_of_state {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    IsnDuePassive row := fun st => absurd st h

theorem isnDuePassive_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    IsnDuePassive row :=
  isnDuePassive_of_state fun st => h (by rw [st]; trivial)

/-- A row whose ISS is seated. -/
theorem isnDuePassive_of_seated {row : conn.Conn Bf Rn} (h : row.isn = .Seated) :
    IsnDuePassive row := fun _ _ due => by rw [h] at due; cases due

/-- A passively opened row. -/
theorem isnDuePassive_of_passive {row : conn.Conn Bf Rn} (h : row.opened = conn.Opened.Passive) :
    IsnDuePassive row := fun _ _ _ => Or.inl h

/-- A row reopened from TIME-WAIT. -/
theorem isnDuePassive_of_reopened {row : conn.Conn Bf Rn} (h : row.reopen.from_tw = true) :
    IsnDuePassive row := fun _ _ _ => Or.inr h

/-- A LISTEN row was opened passively: its log is listening, so its last OPEN was
passive (`RowMatchesInc.listen_sync`, `settings_sync`). -/
theorem opened_passive_of_listen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hlis : row.state = .Listen) :
    row.opened = conn.Opened.Passive := by
  have hlis_tr : listening (entries inc.log) = true := (hm.listen_sync hlis).2.1
  have hop_pass : openedPassively (entries inc.log) = true := by
    have h1 := hlis_tr
    unfold listening at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    unfold openedPassively; rw [h1.1.1.1]; rfl
  have h0 := hm.settings_sync.2.2.2.2.2.2.2.2.2
  rw [hop_pass] at h0
  cases ho : row.opened with
  | Passive => rfl
  | Active => rw [ho] at h0; cases h0

/-- A step that keeps the fields the clause reads. -/
theorem isnDuePassive_of_same {row row' : conn.Conn Bf Rn} (old : IsnDuePassive row)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (isn : row'.isn = row.isn) (opened : row'.opened = row.opened)
    (fromTw : row'.reopen.from_tw = row.reopen.from_tw) : IsnDuePassive row' := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  rw [opened, fromTw]
  exact old st hm due

/-- The ISS seated or the SYN gone on the row a step leaves (`plan_row` seats an
unsent ISS before planning), as `seatReads_of_armed`. -/
theorem isnDuePassive_of_armed {row row' : conn.Conn Bf Rn}
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (isn : row'.isn = row.isn)
    (seated : row.isn = .Due → row.state = .SynReceived → row.send.max ≠ row.send.iss) :
    IsnDuePassive row' := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  exact absurd hm (seated due st)

/-! ## `rto_armed` -/

theorem rtoArmed_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    RtoArmed row := fun four => absurd four h

/-- A row with nothing outstanding: SND.MAX ≤ SND.UNA. -/
theorem rtoArmed_of_idle {row : conn.Conn Bf Rn}
    (h : row.send.max.val ≤ row.send.una.val) : RtoArmed row :=
  fun _ _ lt => absurd (Nat.lt_of_lt_of_le lt h) (Nat.lt_irrefl _)

/-- A row with SND.UNA = SND.MAX. -/
theorem rtoArmed_of_una_eq_max {row : conn.Conn Bf Rn}
    (h : row.send.una = row.send.max) : RtoArmed row :=
  rtoArmed_of_idle (Nat.le_of_eq (congrArg UScalar.val h.symm))

/-- A row under an ECN timer hold. -/
theorem rtoArmed_of_hold {row : conn.Conn Bf Rn} (h : row.ecn.timer_hold = true) :
    RtoArmed row := fun _ hold _ => by rw [h] at hold; cases hold

/-- A row whose retransmission timer is armed. -/
theorem rtoArmed_of_armed {row : conn.Conn Bf Rn} (h : row.timers.retransmit ≠ seq.FAR) :
    RtoArmed row := fun _ _ _ => Or.inl h

/-- A row whose retransmission deadline is `now.saturating_add(rto)`: the timer
is armed, or it saturated at FAR with FAR ≤ now + rto. -/
theorem rtoArmed_of_deadline {row : conn.Conn Bf Rn}
    (h : row.timers.retransmit = seq.FAR → seq.FAR.val ≤ row.now.val + row.rtt.rto.val) :
    RtoArmed row := fun _ _ _ => by
  by_cases far : row.timers.retransmit = seq.FAR
  · exact Or.inr ((h far).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _))
  · exact Or.inl far

/-- The deadline `min (now + rto) FAR` of `now.saturating_add(rto)`, read as a value. -/
theorem rtoArmed_of_deadline_val {row : conn.Conn Bf Rn}
    (h : row.timers.retransmit.val = min (row.now.val + row.rtt.rto.val) seq.FAR.val) :
    RtoArmed row :=
  rtoArmed_of_deadline (fun far => by
    rw [far] at h
    rw [h]
    exact Nat.min_le_left _ _)

/-- A step that keeps the state, holds the timer only where the old row held it,
has data outstanding only where the old row had, and keeps the disjunct. -/
theorem rtoArmed_of_mono {row row' : conn.Conn Bf Rn} (old : RtoArmed row)
    (state : row'.state = row.state)
    (hold : row'.ecn.timer_hold = false → row.ecn.timer_hold = false)
    (out : row'.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (keep : (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) →
      row'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row'.now.val + max 1000 row'.rtt.rto.val) : RtoArmed row' :=
  fun four h lt => keep (old (state ▸ four) (hold h) (out lt))

/-- The disjunct kept by a step that keeps the retransmission timer and the RTO
and does not move the clock back. -/
theorem rtoDisj_of_same {row row' : conn.Conn Bf Rn}
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto) (clock : row.now.val ≤ row'.now.val)
    (d : row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) :
    row'.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ row'.now.val + max 1000 row'.rtt.rto.val := by
  rw [retransmit, rto]
  rcases d with d | d
  · exact Or.inl d
  · exact Or.inr (d.trans (Nat.add_le_add_right clock _))

/-- A step that keeps the state, the hold, SND.UNA, SND.MAX, the retransmission
timer and the RTO, and does not move the clock back. -/
theorem rtoArmed_of_same {row row' : conn.Conn Bf Rn} (old : RtoArmed row)
    (state : row'.state = row.state)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto)
    (clock : row.now.val ≤ row'.now.val) : RtoArmed row' :=
  rtoArmed_of_mono old state (fun h => by rw [← hold]; exact h)
    (fun h => by rw [una, max] at h; exact h)
    (rtoDisj_of_same retransmit rto clock)

/-- `rtoArmed_of_same` for steps that keep the send sequence, the ECN state, the
timers and the RTT estimator. -/
theorem rtoArmed_of_frame {row row' : conn.Conn Bf Rn} (old : RtoArmed row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (ecn : row'.ecn = row.ecn) (timers : row'.timers = row.timers)
    (rtt : row'.rtt = row.rtt) (clock : row.now.val ≤ row'.now.val) : RtoArmed row' :=
  rtoArmed_of_same old state (by rw [ecn]) (by rw [send]) (by rw [send]) (by rw [timers])
    (by rw [rtt]) clock

/-! ## `shift_off` -/

theorem shiftOff_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    ShiftOff row := fun four => absurd four h

theorem shiftOff_of_zero {row : conn.Conn Bf Rn} (h : row.agreed.send_shift.val = 0) :
    ShiftOff row := fun _ _ _ => h

theorem shiftOff_of_synSent {row : conn.Conn Bf Rn} (h : row.state = .SynSent) :
    ShiftOff row := fun _ ns => absurd h ns

/-- A step that keeps the state, the scaling flag and the send shift keeps
`shift_off`. -/
theorem shiftOff_of_same {row row' : conn.Conn Bf Rn} (old : ShiftOff row)
    (state : row'.state = row.state)
    (scaling : row'.agreed.scaling = row.agreed.scaling)
    (shift : row'.agreed.send_shift = row.agreed.send_shift) : ShiftOff row' := by
  intro f ns off
  rw [shift]
  rw [state] at f ns
  exact old f ns (scaling.symm.trans off)

/-- A step that keeps the agreed options and the state keeps `shift_off`. -/
theorem shiftOff_of_agreed {row row' : conn.Conn Bf Rn} (old : ShiftOff row)
    (state : row'.state = row.state) (agreed : row'.agreed = row.agreed) : ShiftOff row' :=
  shiftOff_of_same old state (by rw [agreed]) (by rw [agreed])

/-- **The FIN-WAIT-1 row of a simultaneous open whose SYN is not yet acknowledged**
(SND.UNA = ISS) without window scaling has send shift zero: the agreement at the
crossing SYN set them together (RFC 7323 section 2.2), and nothing after changes
them apart. -/
theorem finWait1_una_iss_send_shift_off_of_reads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : RowReads row inc) (fw1 : row.state = .FinWait1)
    (_una : row.send.una = row.send.iss) (off : row.agreed.scaling = .Off) :
    row.agreed.send_shift.val = 0 :=
  reads.shift_off (by rw [fw1]; trivial) (by rw [fw1]; exact conn.State.noConfusion) off

/-! ## `closing_no_text` -/

theorem closingNoText_of_not_closing {row : conn.Conn Bf Rn} (h : row.state ≠ .Closing) :
    ClosingNoText row := fun st => absurd st h

theorem closingNoText_of_empty {row : conn.Conn Bf Rn} (h : row.send_buffer.len = 0#usize) :
    ClosingNoText row := fun _ _ => h

/-- A step that keeps the state, SND.UNA and ISS and does not grow the send
buffer keeps `closing_no_text`. -/
theorem closingNoText_of_mono {row row' : conn.Conn Bf Rn} (old : ClosingNoText row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss)
    (len : row'.send_buffer.len.val ≤ row.send_buffer.len.val) : ClosingNoText row' := by
  intro st hu
  have h := old (state ▸ st) (by rw [← una, ← iss]; exact hu)
  have h0 : row.send_buffer.len.val = 0 := by rw [h]; rfl
  exact UScalar.eq_of_val_eq (show row'.send_buffer.len.val = 0 by omega)

/-- A step that keeps the state, SND.UNA, ISS and the send buffer's length keeps
`closing_no_text`. -/
theorem closingNoText_of_same {row row' : conn.Conn Bf Rn} (old : ClosingNoText row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss)
    (len : row'.send_buffer.len = row.send_buffer.len) : ClosingNoText row' :=
  closingNoText_of_mono old state una iss (by rw [len])

/-- The producer at an arrival: the new row is CLOSING at SND.UNA = ISS only if
the old row was FIN-WAIT-1 or CLOSING at SND.UNA = ISS (`arrive_fin` moves
FIN-WAIT-1 to CLOSING; SND.UNA only rises), and the arrival does not grow the
send buffer. The old FIN-WAIT-1 row's empty buffer is
`RowMatchesInc.syn_unacked_no_text`. -/
theorem closingNoText_of_arrive {row row' : conn.Conn Bf Rn} (old : ClosingNoText row)
    (finWait1 : row.state = .FinWait1 → row.send.una = row.send.iss →
      row.send_buffer.len = 0#usize)
    (enter : row'.state = .Closing → row'.send.una = row'.send.iss →
      (row.state = .FinWait1 ∨ row.state = .Closing) ∧ row.send.una = row.send.iss)
    (len : row'.send_buffer.len.val ≤ row.send_buffer.len.val) : ClosingNoText row' := by
  intro st hu
  obtain ⟨hst, hu0⟩ := enter st hu
  have h : row.send_buffer.len = 0#usize := by
    rcases hst with hst | hst
    · exact finWait1 hst hu0
    · exact old hst hu0
  have h0 : row.send_buffer.len.val = 0 := by rw [h]; rfl
  exact UScalar.eq_of_val_eq (show row'.send_buffer.len.val = 0 by omega)

/-! ## `syn_recv_fresh` -/

theorem synRecvFresh_of_not_synRecv {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    SynRecvFresh row := fun st => absurd st h

theorem synRecvFresh_of_cong {row : conn.Conn Bf Rn} (h : SynRecvCong row) :
    SynRecvFresh row := fun _ => h

/-- A step that keeps the state, both MSS values, the recovery flag, the
previous loss end, the window and the kept FIN keeps `syn_recv_fresh`. -/
theorem synRecvFresh_of_same {row row' : conn.Conn Bf Rn} (old : SynRecvFresh row)
    (state : row'.state = row.state)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (recoverUnsent : (row.send.max = row.send.iss → row.isn ≠ conn.Isn.Due →
        row.congestion.recover = row.send.iss) →
      row'.send.max = row'.send.iss → row'.isn ≠ conn.Isn.Due →
        row'.congestion.recover = row'.send.iss) :
    SynRecvFresh row' := by
  intro st
  have h := old (state ▸ st)
  exact ⟨by rw [mss, sendMss]; exact h.mss_eq, by rw [recovery]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cwnd, mss]; exact h.iw_cap,
    by rw [earlyFin]; exact h.early_far, recoverUnsent h.recover_unsent⟩

/-- A step that keeps the state, the congestion state, the agreed options, the
previous loss end and the kept FIN keeps `syn_recv_fresh`. -/
theorem synRecvFresh_of_kept {row row' : conn.Conn Bf Rn} (old : SynRecvFresh row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (agreed : row'.agreed = row.agreed)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (isn : row'.isn = row.isn) :
    SynRecvFresh row' :=
  synRecvFresh_of_same old state (by rw [cong]) (by rw [agreed]) (by rw [cong]) prevLoss
    (by rw [cong]) earlyFin (fun h hm hd => by
      rw [iss, smax] at hm; rw [isn] at hd; rw [cong, iss]; exact h hm hd)

/-- One SMSS is within the initial window of that SMSS (RFC 5681 section 3.1:
IW is at least two segments). -/
theorem le_initialWindow (m : Nat) : m ≤ initialWindow m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-- The initial window of a positive SMSS holds more than one segment (RFC 5681 section 3.1). -/
theorem lt_initialWindow {m : Nat} (h : 0 < m) : m < initialWindow m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-- The initial window is at most four segments (RFC 5681 section 3.1). -/
theorem initialWindow_le_four (m : Nat) : initialWindow m ≤ 4 * m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-- A congestion state whose cwnd is at most the initial window of an SMSS of at
most 65535 octets and whose ssthresh is at most the largest window. -/
theorem cwndLeLargest_of_iw {row : conn.Conn Bf Rn}
    (cw : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val)
    (mss : row.congestion.mss.val ≤ 65535) (ss : row.congestion.ssthresh.val ≤ 1073725440) :
    CwndLeLargest row := by
  intro _
  have := initialWindow_le_four row.congestion.mss.val
  exact ⟨by omega, ss⟩

/-! ## `syn_recv_lost` -/

/-- `synLost` reads only the SYNs we sent and the received segments. -/
theorem synLost_congr {p q : List Event} (hours : ourSyns q = ourSyns p)
    (hrx : rxs q = rxs p) : synLost q = synLost p := by
  unfold synLost
  rw [hours, hrx]

/-- A received segment that is not processed, or carries no SYN, leaves
`synLost` (RFC 5681 section 3.1) as it was. -/
theorem synLost_snoc_received (p : List Event) (x : Rx)
    (h : (x.d.action == .process && x.seg.header.flags.syn) = false) :
    synLost (p ++ [.received x]) = synLost p := by
  have h1 : (x.d.action == .process && x.seg.isInitialSyn) = false := by
    cases ha : (x.d.action == .process)
    · rfl
    · rw [ha, Bool.true_and] at h
      simp [Segment.isInitialSyn, h]
  have h2 : (x.d.action == .process && x.seg.isSynAck) = false := by
    cases ha : (x.d.action == .process)
    · rfl
    · rw [ha, Bool.true_and] at h
      simp [Segment.isSynAck, h]
  have hours : ourSyns (p ++ [.received x]) = ourSyns p := by
    simp [ourSyns, txs, List.filterMap_append, Event.tx?]
  have hrx : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  unfold synLost
  rw [hours, hrx, List.filter_append, List.filter_append]
  simp [h1, h2]

/-- A sent segment without SYN leaves `synLost` as it was. -/
theorem synLost_snoc_sent (p : List Event) (t : Tx) (h : t.seg.header.flags.syn = false) :
    synLost (p ++ [.sent t]) = synLost p := by
  apply synLost_congr
  · simp [ourSyns, txs, List.filterMap_append, Event.tx?, Segment.isSyn, h]
  · simp [rxs, List.filterMap_append, Event.rx?]

/-- A sent segment that is no initial SYN shows a lost SYN only when the log
already did, or when a SYN,ACK had already been sent (the new one is its
retransmission). -/
theorem synLost_snoc_sent_cases (p : List Event) (t : Tx)
    (hinit : t.seg.isInitialSyn = false) (h : synLost (p ++ [.sent t]) = true) :
    synLost p = true ∨ (ourSyns p).any (·.isSynAck) = true := by
  have hrx : rxs (p ++ [.sent t]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have hours : ourSyns (p ++ [.sent t]) = ourSyns p ++ ([t.seg].filter (·.isSyn)) := by
    simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]
    rfl
  have h0 : ([t.seg].filter (·.isSyn)).filter (·.isInitialSyn) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    split <;> simp [hinit]
  have h1 : (([t.seg].filter (·.isSyn)).filter (·.isSynAck)).length ≤ 1 := by
    simp only [List.filter_cons, List.filter_nil]
    split
    · simp only [List.filter_cons, List.filter_nil]
      split <;> simp
    · simp
  unfold synLost at h
  rw [hrx, hours, List.filter_append, List.filter_append, h0, List.append_nil] at h
  by_cases hany : (ourSyns p).any (·.isSynAck) = true
  · exact Or.inr hany
  · left
    have hz : (ourSyns p).filter (·.isSynAck) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs hsa
      exact hany (List.any_eq_true.mpr ⟨s, hs, hsa⟩)
    rw [hz, List.nil_append] at h
    unfold synLost
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exfalso
      omega
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem synRecvLost_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : SynRecvLost row inc := fun st => absurd st h

/-- A step that keeps the state, the ISS, SND.MAX and the SYN,ACKs sent, and
leaves a window of at most one SMSS (the RTO of the SYN,ACK,
`congestion.timeout`). -/
theorem synRecvLost_of_le {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynRecvLost row inc) (state : row'.state = row.state)
    (iss : row'.send.iss = row.send.iss) (max : row'.send.max = row.send.max)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck))
    (h : row'.state = .SynReceived →
      row'.congestion.cwnd.val ≤ row'.congestion.mss.val) : SynRecvLost row' inc' := by
  intro st
  refine ⟨fun ha => ?_, fun _ => h st⟩
  rw [iss, max]
  rw [syns] at ha
  exact (old (state ▸ st)).1 ha

/-- A step that keeps the state, the window, SMSS, SND.NXT, SND.MAX and the
ISS, and whose log shows a lost SYN or a SYN,ACK sent only when the old one
did. -/
theorem synRecvLost_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynRecvLost row inc) (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (mss : row'.congestion.mss = row.congestion.mss)
    (next : row'.send.next = row.send.next) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max)
    (lost : synLost inc'.proto = synLost inc.proto)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck)) :
    SynRecvLost row' inc' := by
  intro st
  have h0 := old (state ▸ st)
  refine ⟨fun ha => ?_, fun hl => ?_⟩
  · rw [iss, max]
    rw [syns] at ha
    exact h0.1 ha
  · rw [cwnd, mss]
    rw [lost, syns, next, iss] at hl
    exact h0.2 hl

/-- `synRecvLost_of_same` for a step that leaves the log's SYNs and received
segments as they were. -/
theorem synRecvLost_of_log {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynRecvLost row inc) (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (mss : row'.congestion.mss = row.congestion.mss)
    (next : row'.send.next = row.send.next) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    SynRecvLost row' inc' :=
  synRecvLost_of_same old state cwnd mss next iss max (synLost_congr hours hrx) (by rw [hours])

/-- A row that has sent no SYN,ACK and shows no lost SYN: the SYN-RECEIVED row
LISTEN's SYN and the TIME-WAIT reopen leave. -/
theorem synRecvLost_of_fresh {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (syns : (ourSyns inc.proto).any (·.isSynAck) = false) (lost : synLost inc.proto = false) :
    SynRecvLost row inc := by
  intro _
  refine ⟨fun ha => (by rw [syns] at ha; cases ha), fun hl => ?_⟩
  rw [lost, syns] at hl
  simp at hl

/-- The log of a single received segment shows no lost SYN. -/
theorem synLost_single (x : Rx) : synLost [.received x] = false := by
  unfold synLost
  change (decide (1 < (([] : List Segment).filter (·.isInitialSyn)).length) ||
    decide (1 < (([] : List Segment).filter (·.isSynAck)).length) ||
    decide (1 < ([x].filter fun r => r.d.action == .process && r.seg.isInitialSyn).length) ||
    decide (1 < ([x].filter fun r => r.d.action == .process && r.seg.isSynAck).length)) = false
  simp only [List.filter_nil, List.filter_cons, List.length_nil]
  split <;> split <;> simp

/-! ## `recv_fin_state` -/

/-- A row neither in CLOSE-WAIT nor in FIN-WAIT-1. -/
theorem recvFinState_of_state {row : conn.Conn Bf Rn} (cw : row.state ≠ .CloseWait)
    (fw1 : row.state ≠ .FinWait1) : RecvFinState row :=
  ⟨fun st => absurd st cw, fun st => absurd st fw1⟩

/-- A step that keeps the state and `recv.fin`. -/
theorem recvFinState_of_same {row row' : conn.Conn Bf Rn} (old : RecvFinState row)
    (state : row'.state = row.state) (fin : row'.recv.fin = row.recv.fin) :
    RecvFinState row' :=
  ⟨fun st => fin.trans (old.1 (state ▸ st)), fun st => fin.trans (old.2 (state ▸ st))⟩

/-- A row that took the peer's FIN, outside FIN-WAIT-1. -/
theorem recvFinState_of_fin {row : conn.Conn Bf Rn} (fin : row.recv.fin = true)
    (fw1 : row.state ≠ .FinWait1) : RecvFinState row :=
  ⟨fun _ => fin, fun st => absurd st fw1⟩

/-- A row that has not taken the peer's FIN, outside CLOSE-WAIT. -/
theorem recvFinState_of_not_fin {row : conn.Conn Bf Rn} (fin : row.recv.fin = false)
    (cw : row.state ≠ .CloseWait) : RecvFinState row :=
  ⟨fun st => absurd st cw, fun _ => fin⟩

/-! ## `fin_past_iss` -/

/-- A row without a four-tuple. -/
theorem finPastIss_of_state {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    FinPastIss row :=
  fun four => absurd four h

/-- A row whose FIN is not sent (none, or queued). -/
theorem finPastIss_of_not_sent {row : conn.Conn Bf Rn}
    (h : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at') : FinPastIss row :=
  fun _ at' hs => absurd hs (h at')

/-- A step that keeps the FIN and ISS and does not lower SND.MAX. -/
theorem finPastIss_of_le {row row' : conn.Conn Bf Rn} (old : FinPastIss row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (fin : row'.send.fin = row.send.fin) (iss : row'.send.iss = row.send.iss)
    (max : row.send.max.val ≤ row'.send.max.val) :
    FinPastIss row' := by
  intro h4 at' hs
  rw [iss]
  obtain ⟨h1, h2⟩ := old (four h4) at' (fin.symm.trans hs)
  exact ⟨h1, Nat.lt_of_lt_of_le h2 max⟩

/-- A step that keeps the FIN, ISS and SND.MAX. -/
theorem finPastIss_of_same {row row' : conn.Conn Bf Rn} (old : FinPastIss row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (fin : row'.send.fin = row.send.fin) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max) :
    FinPastIss row' :=
  finPastIss_of_le old four fin iss (by rw [max])

/-- A step that keeps the send state. -/
theorem finPastIss_of_send {row row' : conn.Conn Bf Rn} (old : FinPastIss row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send) : FinPastIss row' :=
  finPastIss_of_same old four (by rw [send]) (by rw [send]) (by rw [send])

/-! ## `iss_guard` -/

/-- A row outside SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and CLOSING. -/
theorem issGuard_of_state {row : conn.Conn Bf Rn} (h1 : row.state ≠ .SynSent)
    (h2 : row.state ≠ .SynReceived) (h3 : row.state ≠ .FinWait1) (h4 : row.state ≠ .Closing) :
    IssGuard row := by
  intro st
  rcases st with st | st | st | st
  exacts [absurd st h1, absurd st h2, absurd st h3, absurd st h4]

/-- A row past its ISS. -/
theorem issGuard_of_past {row : conn.Conn Bf Rn} (h : row.send.una ≠ row.send.iss) :
    IssGuard row :=
  fun _ hu => absurd hu h

/-- SND.MAX is at most the marker a waiting first segment's RTO writes (`backoff_waiting_first`). -/
theorem max_le_waitingFirst (send : conn.Sending) (syn : Bool) :
    send.max.val ≤ (TcpLayerTier1.waitingFirstReducedUntil send syn).val := by
  unfold TcpLayerTier1.waitingFirstReducedUntil
  split
  · split
    · rename_i h
      rw [h, core.num.U64.saturating_add_val_eq]
      have hb : send.iss.val ≤ UScalar.max .U64 := by scalar_tac
      have h1 : (1#u64).val = 1 := rfl
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- A row with no hold, the reduction marker at or past the data end, and, before the
SYN has gone, past ISS + 1. -/
theorem issGuard_of_marker {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (red : (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val)
    (wait : (row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing) → row.send.una = row.send.iss → row.send.max = row.send.iss →
      row.congestion.cwnd.val ≤ row.congestion.mss.val →
      (core.num.U64.saturating_add row.send.iss 1#u64).val ≤ row.ecn.reduced_until.val) :
    IssGuard row :=
  fun st hu => ⟨hold, fun _ => red, wait st hu⟩

/-- A row with something outstanding, no hold and the reduction marker at or past SND.MAX
(an RTO, `retransmit_timeout`: `reduced_until := SND.MAX`). -/
theorem issGuard_of_max {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (red : row.send.max.val ≤ row.ecn.reduced_until.val)
    (out : row.send.una.val < row.send.max.val) : IssGuard row :=
  issGuard_of_marker hold (Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max row.send) red)
    (fun _ hu hm _ => absurd out (by rw [hu, hm]; exact Nat.lt_irrefl _))

/-- A row with no hold and the marker a waiting first segment's RTO writes
(`backoff_waiting_first`, its `syn` being SND.UNA = ISS). -/
theorem issGuard_of_waitingFirst {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (hru : row.ecn.reduced_until = TcpLayerTier1.waitingFirstReducedUntil row.send
      (decide (row.send.una = row.send.iss))) : IssGuard row := by
  intro _ hu
  refine ⟨hold, fun _ => ?_, fun hm _ => ?_⟩
  · rw [hru]
    exact Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max row.send) (max_le_waitingFirst _ _)
  · rw [hru]
    unfold TcpLayerTier1.waitingFirstReducedUntil
    simp [hu, hm]

/-- A row with no hold and the initial window of a positive SMSS. -/
theorem issGuard_of_iw {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (pos : 0 < row.congestion.mss.val)
    (iw : row.congestion.cwnd.val = initialWindow row.congestion.mss.val) : IssGuard row :=
  fun _ _ => ⟨hold, fun h => absurd h (Nat.not_le.mpr (iw ▸ lt_initialWindow pos)),
    fun _ h => absurd h (Nat.not_le.mpr (iw ▸ lt_initialWindow pos))⟩

/-- A step that keeps the state, the send state, the ECN hold and marker and the
SMSS, and either keeps the window or restarts it at the initial window of a
positive SMSS (RFC 5681 section 4.1). -/
theorem issGuard_of_restart {row row' : conn.Conn Bf Rn} (old : IssGuard row) (pos : MssPos row)
    (hst : row'.state = row.state) (hsend : row'.send = row.send)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hru : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hmss : row'.congestion.mss = row.congestion.mss)
    (hcw : row'.congestion.cwnd.val = row.congestion.cwnd.val ∨
      row'.congestion.cwnd.val = initialWindow row.congestion.mss.val) : IssGuard row' := by
  intro hs hu
  rw [hst] at hs
  rw [hsend] at hu
  obtain ⟨hold, cut, wait⟩ := old hs hu
  have hp : 0 < row.congestion.mss.val :=
    pos (by rcases hs with h1 | h1 | h1 | h1 <;> rw [h1] <;> exact trivial)
  refine ⟨hhold.trans hold, fun hle => ?_, fun hm hle => ?_⟩
  · rcases hcw with h | h
    · rw [hsend, hru]
      exact cut (by rw [← h, ← hmss]; exact hle)
    · exact absurd hle (Nat.not_le.mpr (by rw [h, hmss]; exact lt_initialWindow hp))
  · rcases hcw with h | h
    · rw [hsend, hru]
      exact wait (by rw [← hsend]; exact hm) (by rw [← h, ← hmss]; exact hle)
    · exact absurd hle (Nat.not_le.mpr (by rw [h, hmss]; exact lt_initialWindow hp))

/-- A row with no hold and a window above one SMSS. -/
theorem issGuard_of_wide {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (wide : row.congestion.mss.val < row.congestion.cwnd.val) : IssGuard row :=
  fun _ _ => ⟨hold, fun h => absurd h (Nat.not_le.mpr wide), fun _ h => absurd h (Nat.not_le.mpr wide)⟩

/-- A step that keeps what the clause reads. -/
theorem issGuard_of_same {row row' : conn.Conn Bf Rn} (old : IssGuard row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss) (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (cong : row'.congestion = row.congestion) (max : row'.send.max = row.send.max)
    (fin : row'.send.fin = row.send.fin)
    (red : row'.ecn.reduced_until = row.ecn.reduced_until) : IssGuard row' := by
  intro st hu
  rw [state] at st
  rw [una, iss] at hu
  obtain ⟨h1, h2, h3⟩ := old st hu
  refine ⟨by rw [hold]; exact h1, fun hc => ?_, fun hm hc => ?_⟩
  · rw [cong] at hc
    rw [red, TcpLayerTier1.eceDataEnd_val_congr fin max]
    exact h2 hc
  · rw [cong] at hc
    rw [red, iss]
    exact h3 (by rw [← max, ← iss]; exact hm) hc

/-- A step that keeps what the clause reads, except that it clears the hold. -/
theorem issGuard_of_clear {row row' : conn.Conn Bf Rn} (old : IssGuard row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss) (hold : row'.ecn.timer_hold = false)
    (cong : row'.congestion = row.congestion) (max : row'.send.max = row.send.max)
    (fin : row'.send.fin = row.send.fin)
    (red : row'.ecn.reduced_until = row.ecn.reduced_until) : IssGuard row' := by
  intro st hu
  rw [state] at st
  rw [una, iss] at hu
  refine ⟨hold, fun hc => ?_, fun hm hc => ?_⟩
  · rw [cong] at hc
    rw [red, TcpLayerTier1.eceDataEnd_val_congr fin max]
    exact (old st hu).2.1 hc
  · rw [cong] at hc
    rw [red, iss]
    exact (old st hu).2.2 (by rw [← max, ← iss]; exact hm) hc

/-- TIME-WAIT reads nothing of the clause. -/
theorem issGuard_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) : IssGuard row :=
  issGuard_of_state (by rw [h]; exact conn.State.noConfusion) (by rw [h]; exact conn.State.noConfusion)
    (by rw [h]; exact conn.State.noConfusion) (by rw [h]; exact conn.State.noConfusion)

/-- A step that keeps the state, the send state, the congestion state and the ECN state. -/
theorem issGuard_of_send {row row' : conn.Conn Bf Rn} (old : IssGuard row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (cong : row'.congestion = row.congestion) (ecn : row'.ecn = row.ecn) : IssGuard row' :=
  issGuard_of_same old state (by rw [send]) (by rw [send]) (by rw [ecn]) cong (by rw [send])
    (by rw [send]) (by rw [ecn])

/-! ## `fast_una_le` -/

/-- A row outside fast recovery. -/
theorem fastUnaLe_of_not_fast {row : conn.Conn Bf Rn} (h : row.congestion.recovery ≠ .Fast) :
    FastUnaLe row :=
  fun _ fast => absurd fast h

/-- A row with SND.UNA at most `recover`. -/
theorem fastUnaLe_of_le {row : conn.Conn Bf Rn}
    (h : row.send.una.val ≤ row.congestion.recover.val) : FastUnaLe row :=
  fun _ _ => h

/-- A step that keeps the state, the recovery phase, `recover` and SND.UNA. -/
theorem fastUnaLe_of_kept {row row' : conn.Conn Bf Rn} (old : FastUnaLe row)
    (state : row'.state = row.state)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (una : row'.send.una = row.send.una) : FastUnaLe row' := by
  intro four fast
  rw [una, recover]
  exact old (state ▸ four) (recovery ▸ fast)

/-- A step that keeps the state, the congestion state and SND.UNA. -/
theorem fastUnaLe_of_same {row row' : conn.Conn Bf Rn} (old : FastUnaLe row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (una : row'.send.una = row.send.una) : FastUnaLe row' :=
  fastUnaLe_of_kept old state (by rw [cong]) (by rw [cong]) una

/-- A SYN-SENT row: `SynSentFresh` has no fast recovery. -/
theorem fastUnaLe_of_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state = .SynSent → SynSentFresh row inc) (st : row.state = .SynSent) :
    FastUnaLe row :=
  fastUnaLe_of_not_fast (h st).not_fast

/-- A SYN-RECEIVED row: `SynRecvCong` has no fast recovery. -/
theorem fastUnaLe_of_synRecv {row : conn.Conn Bf Rn} (h : SynRecvFresh row)
    (st : row.state = .SynReceived) : FastUnaLe row :=
  fastUnaLe_of_not_fast (h st).not_fast

/-! ## `syn_sent_timeout` -/

/-- A row outside SYN-SENT. -/
theorem synSentTimeoutCwnd_of_not {row : conn.Conn Bf Rn} (h : row.state ≠ .SynSent) :
    SynSentTimeoutCwnd row :=
  fun st => absurd st h

/-- A row not in timeout recovery. -/
theorem synSentTimeoutCwnd_of_not_timeout {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery ≠ .Timeout) : SynSentTimeoutCwnd row :=
  fun _ hr _ => absurd hr h

/-- A row past its ISS. -/
theorem synSentTimeoutCwnd_of_past {row : conn.Conn Bf Rn} (h : row.send.una ≠ row.send.iss) :
    SynSentTimeoutCwnd row :=
  fun _ _ hu => absurd hu h

/-- A row with cwnd at most one SMSS. -/
theorem synSentTimeoutCwnd_of_le {row : conn.Conn Bf Rn}
    (h : row.congestion.cwnd.val ≤ row.congestion.mss.val) : SynSentTimeoutCwnd row :=
  fun _ _ _ => h

/-- A step that keeps the state, the congestion state, SND.UNA and the ISS. -/
theorem synSentTimeoutCwnd_of_same {row row' : conn.Conn Bf Rn} (old : SynSentTimeoutCwnd row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss) :
    SynSentTimeoutCwnd row' := by
  intro st hr hu
  rw [cong] at hr ⊢
  rw [una, iss] at hu
  exact old (state ▸ st) hr hu

/-! ## `mss_pos` -/

/-- A row with a positive SMSS. -/
theorem mssPos_of_pos {row : conn.Conn Bf Rn} (h : 0 < row.congestion.mss.val) : MssPos row :=
  fun _ => h

/-- A step that keeps SMSS and does not give a row without a four-tuple one. -/
theorem mssPos_of_kept {row row' : conn.Conn Bf Rn} (old : MssPos row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (mss : row'.congestion.mss = row.congestion.mss) : MssPos row' := by
  intro h
  rw [mss]
  exact old (four h)

/-- A step that keeps the state and the congestion state. -/
theorem mssPos_of_same {row row' : conn.Conn Bf Rn} (old : MssPos row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion) : MssPos row' :=
  mssPos_of_kept old (fun h => state ▸ h) (by rw [cong])

/-! ## `cwnd_floor` -/

/-- A row with ssthresh at least SMSS, cwnd too outside fast recovery or at the probe, and the
probe position not past SND.UNA. -/
theorem cwndFloor_of_bounds {row : conn.Conn Bf Rn}
    (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val)
    (cw : row.congestion.recovery ≠ .Fast ∨ row.retrans.probe_at = row.send.una →
      row.congestion.mss.val ≤ row.congestion.cwnd.val)
    (ord : row.retrans.probe_at = seq.FAR ∨
      row.send.iss.val < row.send.una.val ∧ row.retrans.probe_at.val ≤ row.send.una.val) :
    CwndFloor row :=
  fun _ => ⟨ss, cw, ord⟩

/-- A step that keeps SMSS, cwnd, ssthresh, the recovery phase, SND.UNA and the probe position. -/
theorem cwndFloor_of_kept {row row' : conn.Conn Bf Rn} (old : CwndFloor row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (mss : row'.congestion.mss = row.congestion.mss)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (ssthresh : row'.congestion.ssthresh = row.congestion.ssthresh)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_at = row.retrans.probe_at) : CwndFloor row' := by
  intro h
  rw [mss, cwnd, ssthresh, recovery, una, iss, probe]
  exact old (four h)

/-- A step that keeps the state, the congestion state, SND.UNA and the probe position. -/
theorem cwndFloor_of_same {row row' : conn.Conn Bf Rn} (old : CwndFloor row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_at = row.retrans.probe_at) : CwndFloor row' :=
  cwndFloor_of_kept old (fun h => state ▸ h) (by rw [cong]) (by rw [cong]) (by rw [cong])
    (by rw [cong]) una iss probe

/-- The probe-position clause after SND.UNA moves forward with ISS and the position kept. -/
theorem probeOrd_of_una_up {row row' : conn.Conn Bf Rn}
    (ord : row.retrans.probe_at = seq.FAR ∨
      row.send.iss.val < row.send.una.val ∧ row.retrans.probe_at.val ≤ row.send.una.val)
    (iss : row'.send.iss = row.send.iss) (probe : row'.retrans.probe_at = row.retrans.probe_at)
    (le : row.send.una.val ≤ row'.send.una.val) :
    row'.retrans.probe_at = seq.FAR ∨
      row'.send.iss.val < row'.send.una.val ∧ row'.retrans.probe_at.val ≤ row'.send.una.val := by
  rw [iss, probe]
  rcases ord with o | ⟨o1, o2⟩
  · exact Or.inl o
  · exact Or.inr ⟨Nat.lt_of_lt_of_le o1 le, Nat.le_trans o2 le⟩

/-- A step that keeps the state, the congestion state, ISS and the probe position and moves
SND.UNA forward, below `FAR`. -/
theorem cwndFloor_of_una_up {row row' : conn.Conn Bf Rn} (old : CwndFloor row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_at = row.retrans.probe_at)
    (le : row.send.una.val ≤ row'.send.una.val) (far : row'.send.una.val < seq.FAR.val) :
    CwndFloor row' := by
  intro h
  obtain ⟨ss, cw, ord⟩ := old (state ▸ h)
  refine ⟨by rw [cong]; exact ss, fun hc => ?_, probeOrd_of_una_up ord iss probe le⟩
  rw [cong]
  apply cw
  rcases hc with hc | hc
  · left; rw [cong] at hc; exact hc
  · have hv := congrArg UScalar.val hc
    rw [probe] at hv
    rcases ord with o | ⟨-, o⟩
    · rw [o] at hv; rw [← hv] at far; exact absurd far (Nat.lt_irrefl _)
    · right
      have e : row'.send.una.val = row.send.una.val := by omega
      rw [← probe, hc]; exact UScalar.eq_of_val_eq e

/-! ## `timer_resend_cursor` -/

/-- A row outside timeout recovery. -/
theorem timeoutResendCursor_of_not_timeout {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery ≠ .Timeout) : TimeoutResendCursor row :=
  fun _ t => absurd t h

/-- A row with nothing sent past SND.NXT and nothing owed again. -/
theorem timeoutResendCursor_of_caught_up {row : conn.Conn Bf Rn}
    (resend : row.incarnation.resend = .No) (caught : row.send.max.val ≤ row.send.next.val) :
    TimeoutResendCursor row :=
  fun _ _ => ⟨resend, fun lt => absurd lt (Nat.not_lt.mpr caught)⟩

/-- A step that keeps the state's four-tuple, the recovery phase, SND.UNA, SND.NXT, SND.MAX,
the resend owed and `timer_resent_end`. -/
theorem timeoutResendCursor_of_kept {row row' : conn.Conn Bf Rn} (old : TimeoutResendCursor row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (una : row'.send.una = row.send.una) (next : row'.send.next = row.send.next)
    (max : row'.send.max = row.send.max)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end) :
    TimeoutResendCursor row' := by
  intro hf t
  rw [recovery] at t
  rw [una, next, max, resend, resentEnd]
  exact old (four hf) t

/-- A step that keeps the state, the congestion state, the send sequence, the resend owed
and `timer_resent_end`. -/
theorem timeoutResendCursor_of_same {row row' : conn.Conn Bf Rn} (old : TimeoutResendCursor row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (send : row'.send = row.send) (resend : row'.incarnation.resend = row.incarnation.resend)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end) :
    TimeoutResendCursor row' :=
  timeoutResendCursor_of_kept old (fun f => state ▸ f) (by rw [cong]) (by rw [send])
    (by rw [send]) (by rw [send]) resend resentEnd

/-! ## `fast_recover_lt_ru` -/

/-- A row outside fast recovery. -/
theorem fastRecoverLtRu_of_not_fast {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery ≠ .Fast) : FastRecoverLtRu row :=
  fun _ _ fast => absurd fast h

/-- A row with ECN off. -/
theorem fastRecoverLtRu_of_off {row : conn.Conn Bf Rn} (h : row.agreed.ecn ≠ conn.Ecn.On) :
    FastRecoverLtRu row :=
  fun _ on _ => absurd on h

/-- A row with `recover` below `reduced_until`. -/
theorem fastRecoverLtRu_of_lt {row : conn.Conn Bf Rn}
    (h : row.congestion.recover.val < row.ecn.reduced_until.val) : FastRecoverLtRu row :=
  fun _ _ _ => h

/-- A step that keeps the state, the agreed ECN, the recovery phase, `recover` and
`reduced_until`. -/
theorem fastRecoverLtRu_of_kept {row row' : conn.Conn Bf Rn} (old : FastRecoverLtRu row)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (ru : row'.ecn.reduced_until = row.ecn.reduced_until) : FastRecoverLtRu row' := by
  intro four on fast
  rw [recover, ru]
  exact old (state ▸ four) (ecn ▸ on) (recovery ▸ fast)

/-- A step that keeps the state, the Agreed, the congestion state and `reduced_until`. -/
theorem fastRecoverLtRu_of_same {row row' : conn.Conn Bf Rn} (old : FastRecoverLtRu row)
    (state : row'.state = row.state) (agreed : row'.agreed = row.agreed)
    (cong : row'.congestion = row.congestion)
    (ru : row'.ecn.reduced_until = row.ecn.reduced_until) : FastRecoverLtRu row' :=
  fastRecoverLtRu_of_kept old state (by rw [agreed]) (by rw [cong]) (by rw [cong]) ru

/-- A SYN-SENT row: `SynSentFresh` has no fast recovery. -/
theorem fastRecoverLtRu_of_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state = .SynSent → SynSentFresh row inc) (st : row.state = .SynSent) :
    FastRecoverLtRu row :=
  fastRecoverLtRu_of_not_fast (h st).not_fast

/-- A SYN-RECEIVED row: `SynRecvCong` has no fast recovery. -/
theorem fastRecoverLtRu_of_synRecv {row : conn.Conn Bf Rn} (h : SynRecvFresh row)
    (st : row.state = .SynReceived) : FastRecoverLtRu row :=
  fastRecoverLtRu_of_not_fast (h st).not_fast

/-! ## `cwnd_le_largest` -/

/-- A row with cwnd and ssthresh within the largest window. -/
theorem cwndLeLargest_of_le {row : conn.Conn Bf Rn}
    (cw : row.congestion.cwnd.val ≤ 1073725440) (ss : row.congestion.ssthresh.val ≤ 1073725440) :
    CwndLeLargest row :=
  fun _ => ⟨cw, ss⟩

/-- A step that keeps the state, cwnd and ssthresh. -/
theorem cwndLeLargest_of_kept {row row' : conn.Conn Bf Rn} (old : CwndLeLargest row)
    (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (ssthresh : row'.congestion.ssthresh = row.congestion.ssthresh) : CwndLeLargest row' := by
  intro four
  rw [cwnd, ssthresh]
  exact old (state ▸ four)

/-- A step that keeps the state and the congestion state. -/
theorem cwndLeLargest_of_same {row row' : conn.Conn Bf Rn} (old : CwndLeLargest row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion) :
    CwndLeLargest row' :=
  cwndLeLargest_of_kept old state (by rw [cong]) (by rw [cong])

/-- A step that keeps the state and ssthresh and does not raise cwnd. -/
theorem cwndLeLargest_of_lower {row row' : conn.Conn Bf Rn} (old : CwndLeLargest row)
    (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (ssthresh : row'.congestion.ssthresh = row.congestion.ssthresh) : CwndLeLargest row' := by
  intro four
  obtain ⟨h1, h2⟩ := old (state ▸ four)
  rw [ssthresh]
  exact ⟨Nat.le_trans cwnd h1, h2⟩

/-! ## `fw1_syn_cong` -/

theorem fw1SynCong_of_not_fw1 {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .FinWait1) (h' : row.state ≠ .Closing) : Fw1SynCong row inc :=
  fun st => (st.elim h h').elim

theorem fw1SynCong_of_past {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.una ≠ row.send.iss) : Fw1SynCong row inc := fun _ hu => absurd hu h

/-- A step that keeps the state, SND.UNA, ISS, SND.NXT, both MSS values, the
recovery flag, the previous loss end and the window, and whose log shows a lost
SYN or a SYN,ACK sent only when the old one did. -/
theorem fw1SynCong_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (next : row'.send.next = row.send.next)
    (lost : synLost inc'.proto = synLost inc.proto)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck)) :
    Fw1SynCong row' inc' := by
  intro st hu
  obtain ⟨h, hl⟩ := old (by rw [← state]; exact st) (by rw [← una, ← iss]; exact hu)
  refine ⟨⟨by rw [mss, sendMss]; exact h.mss_eq, by rw [recovery]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cwnd, mss]; exact h.iw_cap⟩, fun l => ?_⟩
  rw [cwnd, mss]
  rw [lost, syns, next, iss] at l
  exact hl l

/-- `fw1SynCong_of_same` for a step that keeps the congestion state and whose
log keeps its SYNs and received segments. -/
theorem fw1SynCong_of_kept {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (cong : row'.congestion = row.congestion)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (next : row'.send.next = row.send.next)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    Fw1SynCong row' inc' :=
  fw1SynCong_of_same old state una iss (by rw [cong]) sendMss (by rw [cong]) prevLoss
    (by rw [cong]) next (synLost_congr hours hrx) (by rw [hours])

/-- A step that keeps the state, SND.UNA, ISS, SMSS, the send MSS and the
previous loss end, and leaves a window of at most one SMSS outside fast recovery
(the RTO, `congestion.timeout`). -/
theorem fw1SynCong_of_one {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (recovery : row'.congestion.recovery ≠ .Fast)
    (le : row'.congestion.cwnd.val ≤ row'.congestion.mss.val) : Fw1SynCong row' inc' := by
  intro st hu
  obtain ⟨h, -⟩ := old (by rw [← state]; exact st) (by rw [← una, ← iss]; exact hu)
  exact ⟨⟨by rw [mss, sendMss]; exact h.mss_eq, recovery, by rw [prevLoss]; exact h.prev_loss_zero,
    Nat.le_trans le (le_initialWindow _)⟩, fun _ => le⟩

/-- A step that keeps the state, SND.UNA, ISS, SND.NXT, SMSS, the send MSS, the
recovery flag and the previous loss end, does not raise the window, and leaves
it at most one SMSS when it was (the ECN-Echo cut of `handle_ece`, RFC 3168
section 6.1.2), with the log's SYNs and received segments kept. -/
theorem fw1SynCong_of_cut {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (next : row'.send.next = row.send.next)
    (cwnd : row'.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (small : row.congestion.cwnd.val ≤ row.congestion.mss.val →
      row'.congestion.cwnd.val ≤ row'.congestion.mss.val)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    Fw1SynCong row' inc' := by
  intro st hu
  obtain ⟨h, hl⟩ := old (by rw [← state]; exact st) (by rw [← una, ← iss]; exact hu)
  refine ⟨⟨by rw [mss, sendMss]; exact h.mss_eq, by rw [recovery]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [mss]; exact Nat.le_trans cwnd h.iw_cap⟩,
    fun l => small (hl ?_)⟩
  rw [synLost_congr hours hrx, hours, next, iss] at l
  exact l

/-- CLOSE in SYN-RECEIVED: the FIN-WAIT-1 row keeps the congestion state and the
log's SYNs of the SYN-RECEIVED row, which reads `syn_recv_fresh` and
`syn_recv_lost`. -/
theorem fw1SynCong_of_synRecv {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (fresh : SynRecvFresh row) (lost : SynRecvLost row inc) (st0 : row.state = .SynReceived)
    (cong : row'.congestion = row.congestion)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (next : row'.send.next = row.send.next) (iss : row'.send.iss = row.send.iss)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    Fw1SynCong row' inc' := by
  intro _ _
  have h := fresh st0
  have hl := (lost st0).2
  refine ⟨⟨by rw [cong, sendMss]; exact h.mss_eq, by rw [cong]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cong]; exact h.iw_cap⟩, fun l => ?_⟩
  rw [cong]
  rw [synLost_congr hours hrx, hours, next, iss] at l
  exact hl l

/-- The peer's FIN on a FIN-WAIT-1 row (FIN-WAIT-1 -> CLOSING, RFC 9293 section
3.10.7.4 eighth check): at SND.UNA' = ISS the ACK did not advance (SND.UNA only
grows, so SND.UNA = ISS), the congestion state, the send MSS, the previous loss end,
ISS and SND.NXT are kept (no duplicate ACK at SND.UNA = ISS, RFC 5681 section 2), and
the log's SYNs and lost-SYN verdict are kept (`synLost_snoc_received`). -/
theorem fw1SynCong_to_closing {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (st : row.state = .FinWait1)
    (keep : row'.send.una = row'.send.iss →
      row.send.una = row.send.iss ∧ row'.send.iss = row.send.iss ∧
        row'.congestion = row.congestion ∧ row'.agreed.send_mss = row.agreed.send_mss ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        row'.send.next = row.send.next)
    (lost : synLost inc'.proto = synLost inc.proto)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) :
    Fw1SynCong row' inc' := by
  intro _ hu
  obtain ⟨hu0, iss, cong, sendMss, prevLoss, next⟩ := keep hu
  obtain ⟨h, hl⟩ := old (Or.inl st) hu0
  refine ⟨⟨by rw [cong, sendMss]; exact h.mss_eq, by rw [cong]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cong]; exact h.iw_cap⟩, fun l => ?_⟩
  rw [cong]
  rw [lost, hours, next, iss] at l
  exact hl l

/-! ## `synrecv_max` -/

theorem synRecvMaxLe_of_not_synRecv {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    SynRecvMaxLe row := fun st => absurd st h

theorem synRecvMaxLe_of_le {row : conn.Conn Bf Rn}
    (h : row.send.max.val ≤ row.send.iss.val + 1) : SynRecvMaxLe row := fun _ => h

/-- A step that keeps the state and ISS and does not raise SND.MAX keeps `synrecv_max`. -/
theorem synRecvMaxLe_of_mono {row row' : conn.Conn Bf Rn} (old : SynRecvMaxLe row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (smax : row'.send.max.val ≤ row.send.max.val) : SynRecvMaxLe row' := by
  intro st
  have h := old (state ▸ st)
  rw [iss]
  omega

/-- A step that keeps the state, ISS and SND.MAX keeps `synrecv_max`. -/
theorem synRecvMaxLe_of_same {row row' : conn.Conn Bf Rn} (old : SynRecvMaxLe row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (smax : row'.send.max = row.send.max) : SynRecvMaxLe row' :=
  synRecvMaxLe_of_mono old state iss (by rw [smax])

/-! ## `awaited_open` -/

theorem awaitedOpen_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedOpen row inc := fun st => absurd st h

theorem awaitedOpen_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedOpen row inc :=
  fun _ aw => absurd aw h

/-- A step that keeps the state, the marker, the scaling flag and the send
shift, and whose log keeps the crossing's log facts. -/
theorem awaitedOpen_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedOpen row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (scaling : row'.agreed.scaling = row.agreed.scaling)
    (shift : row'.agreed.send_shift = row.agreed.send_shift)
    (keep : AwaitedLogOk inc.proto → AwaitedLogOk inc'.proto) : AwaitedOpen row' inc' := by
  intro st aw
  obtain ⟨hlog, hshift⟩ := old (state ▸ st) (marker ▸ aw)
  refine ⟨keep hlog, fun off => ?_⟩
  rw [shift]
  exact hshift (scaling ▸ off)

/-- A log with the same arrivals and transmissions. -/
theorem awaitedLogOk_of_eq {p p' : List Event} (rx : rxs p' = rxs p) (tx : txs p' = txs p)
    (h : AwaitedLogOk p) : AwaitedLogOk p' := by
  have os : ourSyns p' = ourSyns p := by unfold ourSyns; rw [tx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold passiveOpen peerSyn
    rw [rx]
    exact h.1
  · rw [rx]; exact h.2.1
  · rw [os]; exact h.2.2.1
  · rw [os]; exact h.2.2.2

/-- Appending events whose processed arrivals are initial SYNs keeps the
crossing's log facts: our initial SYN stays sent and first. -/
theorem awaitedLogOk_append {p : List Event} (q : List Event)
    (hq : ∀ r ∈ rxs q, r.d.action = .process → r.seg.isInitialSyn = true)
    (h : AwaitedLogOk p) : AwaitedLogOk (p ++ q) := by
  obtain ⟨hpass, hproc, hfirst, hsent⟩ := h
  have os : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
    unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
  have ne : ourSyns p ≠ [] := by
    intro e
    rw [e] at hsent
    cases hsent
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hp : peerSyn p with
    | none => simp [passiveOpen, hp] at hpass
    | some peer =>
      have kept : peerSyn (p ++ q) = some peer := by
        unfold peerSyn at hp ⊢
        rw [show rxs (p ++ q) = rxs p ++ rxs q by simp [rxs, List.filterMap_append],
          List.find?_append, hp]
        rfl
      simpa only [passiveOpen, kept, hp] using hpass
  · intro r hr hp
    have hr' : r ∈ rxs p ++ rxs q := by
      unfold rxs at hr ⊢; rw [← List.filterMap_append]; exact hr
    rcases List.mem_append.mp hr' with hr | hr
    · exact hproc r hr hp
    · exact hq r hr hp
  · intro s hs
    rw [os] at hs
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil ne
    rw [e, List.cons_append, List.head?_cons] at hs
    exact hfirst s (by rw [e, List.head?_cons]; exact hs)
  · rw [os, List.any_append, hsent, Bool.true_or]

/-! ## `fin_ack_owed` -/

theorem finAckOwed_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) : FinAckOwed row :=
  fun _ ntw => absurd h ntw

theorem finAckOwed_of_far {row : conn.Conn Bf Rn} (h : row.timers.ack = seq.FAR) :
    FinAckOwed row :=
  fun _ _ _ run => absurd h run

theorem finAckOwed_of_owed {row : conn.Conn Bf Rn} (h : row.ack_owed = true) : FinAckOwed row :=
  fun _ _ _ _ => h

theorem finAckOwed_of_not_fin {row : conn.Conn Bf Rn} (h : row.recv.fin = false) :
    FinAckOwed row :=
  fun _ _ fin => by rw [h] at fin; cases fin

/-- A step from a row with a four-tuple outside TIME-WAIT that keeps the peer's
FIN and the delayed-ACK timer and does not clear the ACK owed keeps
`fin_ack_owed`. -/
theorem finAckOwed_of_mono {row row' : conn.Conn Bf Rn} (old : FinAckOwed row)
    (four : HasFourTuple row.state) (ntw : row.state ≠ .TimeWait)
    (fin : row'.recv.fin = row.recv.fin) (ack : row'.timers.ack = row.timers.ack)
    (owed : row.ack_owed = true → row'.ack_owed = true) : FinAckOwed row' := by
  intro _ _ hfin hrun
  rw [fin] at hfin
  rw [ack] at hrun
  exact owed (old four ntw hfin hrun)

/-- A step that keeps the state, the peer's FIN and the delayed-ACK timer and
does not clear the ACK owed keeps `fin_ack_owed`. -/
theorem finAckOwed_of_same {row row' : conn.Conn Bf Rn} (old : FinAckOwed row)
    (state : row'.state = row.state)
    (fin : row'.recv.fin = row.recv.fin) (ack : row'.timers.ack = row.timers.ack)
    (owed : row.ack_owed = true → row'.ack_owed = true) : FinAckOwed row' := by
  intro four ntw
  exact finAckOwed_of_mono old (by rw [← state]; exact four) (fun h => ntw (state.trans h)) fin ack
    owed four ntw

/-! ## `ka_off_probes` and `tw_probes_zero` -/

theorem kaOffProbes_of_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 := by
  intro four off
  rw [state] at four
  rw [ka] at off
  rw [probes]
  exact old four off

theorem kaOffProbes_of_zero {row' : conn.Conn Bf Rn} (probes : row'.probes_unanswered = 0#u8) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 :=
  fun _ _ => probes

/-- A count that only drops to zero, or stays, keeps `ka_off_probes`. -/
theorem kaOffProbes_of_zero_or_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = 0#u8 ∨ row'.probes_unanswered = row.probes_unanswered) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 := by
  rcases probes with zero | same
  · exact kaOffProbes_of_zero zero
  · exact kaOffProbes_of_same old state ka same

theorem twProbesZero_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (probes : row'.probes_unanswered = row.probes_unanswered) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 := by
  intro tw
  rw [state] at tw
  rw [probes]
  exact old tw

theorem twProbesZero_of_zero {row' : conn.Conn Bf Rn} (probes : row'.probes_unanswered = 0#u8) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 :=
  fun _ => probes

theorem twProbesZero_of_not_tw {row' : conn.Conn Bf Rn} (state : row'.state ≠ .TimeWait) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 :=
  fun tw => absurd tw state

/-- A count that only drops to zero, or stays, keeps `tw_probes_zero`. -/
theorem twProbesZero_of_zero_or_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state)
    (probes : row'.probes_unanswered = 0#u8 ∨ row'.probes_unanswered = row.probes_unanswered) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 := by
  rcases probes with zero | same
  · exact twProbesZero_of_zero zero
  · exact twProbesZero_of_same old state same

/-! ## `ecn_off_quiet` -/

theorem ecnOffQuiet_of_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false := by
  intro four off
  rw [state] at four
  rw [ecn] at off
  rw [ece]
  exact old four off

theorem ecnOffQuiet_of_clear {row' : conn.Conn Bf Rn} (ece : row'.ecn.ece_owed = false) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false :=
  fun _ _ => ece

/-- An ECN-Echo raised only by a CE mark taken with ECN agreed keeps
`ecn_off_quiet`. -/
theorem ecnOffQuiet_of_or {row row' : conn.Conn Bf Rn} {b : Bool}
    (old : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = (row.ecn.ece_owed || b))
    (marked : b = true → row.agreed.ecn = conn.Ecn.On) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false := by
  intro four off
  rw [state] at four
  rw [ecn] at off
  rw [ece, old four off, Bool.false_or]
  cases hb : b
  · rfl
  · rw [marked hb] at off; cases off

/-! ## `ecn_may_mark` -/

private theorem any_filterMap_or {α : Type} (o1 o2 o1' o2' : Option α) (f : α → Bool)
    (h : ([o1, o2].filterMap id).any f = true) :
    ([o1.or o1', o2.or o2'].filterMap id).any f = true := by
  cases o1 <;> cases o2 <;> cases o1' <;> cases o2' <;> simp_all

theorem peerSyns_any_append (p es : List Event) (f : Segment → Bool)
    (h : (peerSyns p).any f = true) : (peerSyns (p ++ es)).any f = true := by
  unfold peerSyns at h ⊢
  dsimp only at h ⊢
  have hr : rxs (p ++ es) = rxs p ++ rxs es := by simp [rxs, List.filterMap_append]
  have hw : withPrefix (p ++ es) = withPrefix p ++ withPrefixAux p es := by
    simpa [withPrefix] using TcpProtoSpec.Progress.withPrefixAux_append_list [] p es
  rw [hr, hw, List.find?_append, List.findSome?_append, Option.map_or]
  exact any_filterMap_or _ _ _ _ f h

private theorem peerSyns_snoc_sent' (p : List Event) (x : Tx) :
    peerSyns (p ++ [.sent x]) = peerSyns p := by
  unfold peerSyns
  have hr : rxs (p ++ [.sent x]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  rw [hr, TcpProtoSpec.Progress.withPrefix_append]
  have hfs : ∀ (f : List Event × Event → Option Segment), f (p, Event.sent x) = none →
      (withPrefix p ++ [(p, Event.sent x)]).findSome? f = (withPrefix p).findSome? f := fun f hf => by
    rw [List.findSome?_append]
    cases (withPrefix p).findSome? f <;> simp [hf]
  dsimp only
  rw [hfs _ rfl]

/-- Segments sent with no SYN keep `ecnMayMark`. Only sent events: a received
non-ECN-setup SYN would rule marking out (RFC 3168 section 6.1.1). -/
theorem ecnMayMark_append (p es : List Event) (noSyn : ∀ x ∈ txs es, x.seg.isSyn = false)
    (sentOnly : ∀ e ∈ es, ∃ t, e = .sent t)
    (h : ecnMayMark p = true) : ecnMayMark (p ++ es) = true := by
  induction es generalizing p with
  | nil => simpa using h
  | cons e es ih =>
    obtain ⟨t, rfl⟩ := sentOnly _ (List.mem_cons_self ..)
    have ht : t.seg.isSyn = false := noSyn t (by simp [txs, Event.tx?])
    have h1 : ecnMayMark (p ++ [.sent t]) = true := by
      unfold ecnMayMark at h ⊢
      have htx : txs (p ++ [.sent t]) = txs p ++ [t] := by
        simp [txs, List.filterMap_append, Event.tx?]
      have hn : t.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, ht]
      have hsyn : t.seg.header.flags.syn = false := ht
      have he : t.seg.isEcnSetup = false := by
        simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, Segment.isEcnSetupSynAck,
          Segment.isInitialSyn, Segment.isSynAck, hsyn]
      rw [peerSyns_snoc_sent', htx, List.any_append, List.any_append]
      simp only [List.any_cons, List.any_nil, hn, he, Bool.or_false]
      exact h
    have e2 : p ++ Event.sent t :: es = (p ++ [.sent t]) ++ es := by simp
    rw [e2]
    refine ih (p ++ [.sent t]) (fun x hx => noSyn x ?_) (fun e he => sentOnly e (List.mem_cons_of_mem _ he)) h1
    simp only [txs, List.filterMap_cons, Event.tx?] at hx ⊢
    exact List.mem_cons_of_mem _ hx

theorem ecnMayMark_of_mono {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .SynSent → EcnMayMarkReady row → row.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc.proto = true)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ready : EcnMayMarkReady row' → EcnMayMarkReady row)
    (mono : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' → row'.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro four syn markReady on
  rw [state] at four syn
  rw [ecn] at on
  exact mono (old four syn (ready markReady) on)

theorem ecnMayMark_of_off {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (off : row'.agreed.ecn = conn.Ecn.Off) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' → row'.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro _ _ _ on
  rw [off] at on; cases on

/-! ## `tw_no_handoff` -/

theorem twNoHandoff_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None)
    (state : row'.state = row.state) (handoff : row'.retrans.first_handoff = row.retrans.first_handoff) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None := by
  intro tw
  rw [state] at tw
  rw [handoff]
  exact old tw

theorem twNoHandoff_of_none {row' : conn.Conn Bf Rn}
    (handoff : row'.retrans.first_handoff = conn.FirstHandoff.None) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None :=
  fun _ => handoff

theorem twNoHandoff_of_not_tw {row' : conn.Conn Bf Rn} (state : row'.state ≠ .TimeWait) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None :=
  fun tw => absurd tw state

/-! ## `challenge_sync` -/

/-- `challenge_sync` after log entries are appended, for a row that keeps its state
and challenge window and whose clock does not go back. -/
theorem challengeSync_of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {M : Type}
    {a : TcpProtoSpec.Agreed} {tr es : List (TcpProtoSpec.Entry M)}
    (old : HasFourTuple row.state →
      row.challenge.window_ms.val ≤ row.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a tr
          row.challenge.window_ms.val)
    (state : row'.state = row.state) (clock : row.now.val ≤ row'.now.val)
    (same : row'.challenge = row.challenge) :
    HasFourTuple row'.state →
      row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a (tr ++ es)
          row'.challenge.window_ms.val := by
  intro four
  rw [state] at four
  obtain ⟨window, count⟩ := old four
  rw [same]
  exact ⟨Nat.le_trans window clock, fun rb key =>
    Nat.le_trans (count rb key) (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ es _)⟩

/-- A fresh challenge counter (count zero) at a window start no later than the
clock. -/
theorem challengeSync_of_zero {row' : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (window : row'.challenge.window_ms.val ≤ row'.now.val) (count : row'.challenge.count = 0#u32) :
    HasFourTuple row'.state → row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a tr
          row'.challenge.window_ms.val := by
  intro _
  refine ⟨window, fun _ _ => ?_⟩
  rw [count]
  exact Nat.zero_le _

/-! ## The whole record -/

/-! ## `syn_sent` -/

/-- A row outside SYN-SENT has nothing to keep. -/
theorem synSent_of_not_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynSent) : row.state = .SynSent → SynSentFresh row inc :=
  fun st => absurd st h

/-- An empty receive window `[RCV.NXT, edge)` keeps no FIN (OPEN: both are `seq.CYCLE`). -/
theorem noKeptFin_of_empty {row : conn.Conn Bf Rn}
    (h : row.recv.edge.val ≤ row.recv.next.val) :
    ¬ (row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
      row.recv_cold.early_fin.val < row.recv.edge.val) := by
  intro ⟨_, _⟩
  omega

/-- No FIN marker (`early_fin = FAR`, the largest `u64`) keeps no FIN. -/
theorem noKeptFin_of_far {row : conn.Conn Bf Rn} (h : row.recv_cold.early_fin = seq.FAR) :
    ¬ (row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
      row.recv_cold.early_fin.val < row.recv.edge.val) := by
  intro ⟨_, hi⟩
  have e := row.recv.edge.hBounds
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  rw [h, far] at hi
  simp only [UScalarTy.numBits] at e
  omega

/-- A step that keeps the state, the row fields and the owed replies, and does not
move the clock back (SYN retransmit: the log only gains our SYN). -/
theorem synSent_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : row.state = .SynSent → SynSentFresh row inc)
    (credit : row.send_cold.limited_credit = 0#u8 → row'.send_cold.limited_credit = 0#u8)
    (rewound : (row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
        row.congestion.recovery = .Timeout) →
      row'.send.iss.val < row'.send.max.val → row'.send.next = row'.send.iss →
        row'.congestion.recovery = .Timeout)
    (state : row'.state = row.state) (ack : row'.timers.ack = row.timers.ack)
    (unack : row'.recv.unacknowledged = row.recv.unacknowledged)
    (urgent : row'.recv_cold.urgent_signaled = row.recv_cold.urgent_signaled)
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge)
    (fin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (owed : owedReplies inc.agreed inc.proto = [] → owedReplies inc'.agreed inc'.proto = [])
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (now : row.now.val ≤ row'.now.val)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (bytes : (∀ t, bytesSent inc.proto t = 0) → ∀ t, bytesSent inc'.proto t = 0)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (probeSince : row'.retrans.probe_since = row.retrans.probe_since)
    (ourSyn : OurSynIss row inc.proto → OurSynIss row' inc'.proto)
    (agreedEcn : row'.agreed.ecn = row.agreed.ecn) (opened : row'.opened = row.opened)
    (recover : row.congestion.recover = row.send.iss → row'.congestion.recover = row'.send.iss)
    (handoff : (row.send.iss.val < row.send.max.val → row.retrans.first_handoff = .None) →
      row'.send.iss.val < row'.send.max.val → row'.retrans.first_handoff = .None)
    (notFast : row.congestion.recovery ≠ .Fast → row'.congestion.recovery ≠ .Fast)
    (unsentTs : row.state = .SynSent →
      (row.send.max = row.send.iss → row.send_cold.active_ts_offer = .Current) →
      row'.send.max = row'.send.iss → row'.send_cold.active_ts_offer = .Current) :
    row'.state = .SynSent → SynSentFresh row' inc' := by
  intro st
  obtain ⟨a, u, g, f, o, tb, ta, pl, ec, ho, ef, bz, so, pf, os, ae, op, ri, hs, nf, ut, rt, lc⟩ :=
    old (state ▸ st)
  exact ⟨by rw [ack]; exact a, by rw [unack]; exact u, by rw [urgent]; exact g,
    by rw [next, edge, fin]; exact f, owed o, by rw [tsBytes]; exact tb,
    by rw [tsAt]; omega, by rw [prevLoss]; exact pl, by rw [ece]; exact ec,
    by rw [hold]; exact ho, by rw [fin]; exact ef, bytes bz, by rw [stamps]; exact so,
    by rw [probeSince]; exact pf, ourSyn os, by rw [agreedEcn]; exact ae, by rw [opened]; exact op,
    recover ri, handoff hs, notFast nf, unsentTs (state ▸ st) ut, rewound rt, credit lc⟩

/-- A step that keeps the ISS, SND.MAX, SND.NXT and the recovery state keeps
`rewound_timeout`. -/
theorem rewoundTimeout_of_same {row row' : conn.Conn Bf Rn}
    (iss : row'.send.iss = row.send.iss) (max : row'.send.max = row.send.max)
    (next : row'.send.next = row.send.next)
    (recovery : row'.congestion.recovery = row.congestion.recovery) :
    (row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
        row.congestion.recovery = .Timeout) →
      row'.send.iss.val < row'.send.max.val → row'.send.next = row'.send.iss →
        row'.congestion.recovery = .Timeout := by
  intro h
  rw [iss, max, next, recovery]; exact h

/-- A row whose SND.NXT is past the ISS has nothing to keep. -/
theorem rewoundTimeout_of_next_ne {row : conn.Conn Bf Rn}
    (next : row.send.next ≠ row.send.iss) :
    row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
      row.congestion.recovery = .Timeout :=
  fun _ h => absurd h next

/-- A row whose SYN is not out has nothing to keep. -/
theorem rewoundTimeout_of_unsent {row : conn.Conn Bf Rn}
    (unsent : row.send.max.val ≤ row.send.iss.val) :
    row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
      row.congestion.recovery = .Timeout :=
  fun h _ => absurd h (Nat.not_lt.mpr unsent)

/-- A step that keeps `recover` and the ISS keeps `recover_iss`. -/
theorem recoverIss_of_same {row row' : conn.Conn Bf Rn}
    (recover : row'.congestion.recover = row.congestion.recover)
    (iss : row'.send.iss = row.send.iss) :
    row.congestion.recover = row.send.iss → row'.congestion.recover = row'.send.iss := by
  intro h
  rw [recover, iss]; exact h

/-- A step that keeps the ISS, SND.MAX and the first-segment handoff keeps
`handoff_sent`. -/
theorem handoffSent_of_same {row row' : conn.Conn Bf Rn}
    (iss : row'.send.iss = row.send.iss) (max : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff) :
    (row.send.iss.val < row.send.max.val → row.retrans.first_handoff = .None) →
      row'.send.iss.val < row'.send.max.val → row'.retrans.first_handoff = .None := by
  intro h
  rw [iss, max, handoff]; exact h
/-- A step that keeps the send sequence keeps `OurSynIss` against the same log. -/
theorem ourSynIss_of_send {row row' : conn.Conn Bf Rn} {p : List Event} (old : OurSynIss row p)
    (send : row'.send = row.send) : OurSynIss row' p := by
  unfold OurSynIss at old ⊢
  rw [send]
  exact old

/-! ## `probe_sync` -/

/-- The inner test of `probe_sync`: the log sent an effective zero-window probe. -/
def effProbeAny (a : Agreed) (p : List Event) : Bool :=
  (withPrefix p).any fun pe => match pe.2 with
    | .sent x => isEffProbe a pe.1 x.seg | _ => false

/-- Appending non-`.sent` protocol events preserves `effProbeAny`. -/
theorem effProbeAny_append_no_sent (a : Agreed) (p es : List Event)
    (hno : ∀ e ∈ es, match e with | .sent _ => False | _ => True) :
    effProbeAny a (p ++ es) = effProbeAny a p := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton rest e ih =>
    have hrest : ∀ x ∈ rest, match x with | .sent _ => False | _ => True :=
      fun x hx => hno x (List.mem_append_left _ hx)
    have he : ∀ x, e ≠ .sent x := fun x hx => by
      subst hx; exact hno (.sent x) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [← List.append_assoc, ← ih hrest]
    unfold effProbeAny
    rw [TcpProtoSpec.Progress.withPrefix_append, List.any_append]
    cases e with
    | sent x => exact absurd rfl (he x)
    | _ => simp

/-- `probe_sync` of a row whose probe marks and effective probes are kept. -/
theorem probeSync_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state →
        (row.retrans.probe_seen = true ↔
          ((withPrefix inc.proto).any fun pe => match pe.2 with
            | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
        (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true))
    (state : row'.state = row.state) (seen : row'.retrans.probe_seen = row.retrans.probe_seen)
    (answered : row'.probe_answered = row.probe_answered)
    (eff : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto) :
    HasFourTuple row'.state →
        (row'.retrans.probe_seen = true ↔
          ((withPrefix inc'.proto).any fun pe => match pe.2 with
            | .sent x => isEffProbe inc'.agreed pe.1 x.seg | _ => false) = true) ∧
        (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true) := by
  intro four
  have h : (row.retrans.probe_seen = true ↔ effProbeAny inc.agreed inc.proto = true) ∧
      (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true) :=
    old (state ▸ four)
  show (row'.retrans.probe_seen = true ↔ effProbeAny inc'.agreed inc'.proto = true) ∧
    (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true)
  rw [seen, answered, eff]
  exact h

/-! ## `crossing_taken` -/

theorem crossingTaken_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : CrossingTaken row inc := fun st => absurd st h

/-- A row with no initial SYN sent has no crossing SYN,ACK to count. -/
theorem crossingTaken_of_no_initialSyn {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : (ourSyns inc.proto).any (·.isInitialSyn) = false) : CrossingTaken row inc :=
  fun _ sent => by rw [h] at sent; cases sent

/-- With no initial SYN sent, the crossing tests cannot identify a crossing SYN,ACK. -/
theorem crossingSynAck_false_of_no_initialSyn {p : List Event} (x : Rx)
    (h : (ourSyns p).any (·.isInitialSyn) = false) : crossingSynAck p x = false := by
  apply crossingSynAck_false_of_tests
  have absent : (txs p).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht initial
    have member : t.seg ∈ ourSyns p := by
      simp only [Segment.isInitialSyn, Bool.and_eq_true] at initial
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, initial.1⟩
    have sent : (ourSyns p).any (·.isInitialSyn) = true :=
      List.any_eq_true.mpr ⟨t.seg, member, initial⟩
    rw [h] at sent
    cases sent
  unfold crossingSynAckTests
  rw [absent]

/-- The marker awaits the first crossing SYN,ACK (SYN-SENT to SYN-RECEIVED on a bare SYN). -/
theorem crossingTaken_of_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing = .Awaited) : CrossingTaken row inc :=
  fun _ _ ne => absurd h ne

/-- A SYN,ACK among the peer's SYNs (the crossing step that counts it). -/
theorem crossingTaken_of_synAck {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : (peerSyns inc.proto).any (·.isSynAck) = true) : CrossingTaken row inc :=
  fun _ _ _ => h

/-- A step that keeps the state and the marker, and whose log keeps the initial SYN send and
every SYN,ACK of the peer (accept_ack, listen, restore). -/
theorem crossingTaken_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : CrossingTaken row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (initial : (ourSyns inc'.proto).any (·.isInitialSyn) = (ourSyns inc.proto).any (·.isInitialSyn))
    (syns : (peerSyns inc.proto).any (·.isSynAck) = true →
      (peerSyns inc'.proto).any (·.isSynAck) = true) : CrossingTaken row' inc' :=
  fun st sent ne => syns (old (state ▸ st) (initial ▸ sent) (marker ▸ ne))

theorem crossingAwaited_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : CrossingAwaited row inc := fun st => absurd st h

theorem crossingAwaited_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : CrossingAwaited row inc := fun _ act => by
  rw [h] at act; cases act

/-- The marker not awaiting (Settled after the crossing SYN,ACK, or Arrived). -/
theorem crossingAwaited_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : CrossingAwaited row inc :=
  fun _ _ aw => absurd aw h

/-- No SYN,ACK and no crossing ACK in the log (the bare SYN that sets the marker). -/
theorem crossingAwaited_of_none {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (syns : (peerSyns inc.proto).any (·.isSynAck) = false)
    (ack : crossingAckSeen inc.proto = false) : CrossingAwaited row inc :=
  fun _ _ _ => ⟨syns, ack⟩

/-- A step that keeps the state and the marker, and whose log adds no peer SYN,ACK and no
crossing ACK while the marker awaits. -/
theorem crossingAwaited_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : CrossingAwaited row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (keep : (peerSyns inc.proto).any (·.isSynAck) = false ∧ crossingAckSeen inc.proto = false →
      (peerSyns inc'.proto).any (·.isSynAck) = false ∧ crossingAckSeen inc'.proto = false) :
    CrossingAwaited row' inc' :=
  fun st act aw => keep (old (state ▸ st) (passive ▸ act) (marker ▸ aw))

/-! ## `awaited_syns` and `reopened_settled` -/

theorem awaitedSyns_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedSyns row inc := fun st => absurd st h

theorem awaitedSyns_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : AwaitedSyns row inc := fun _ act => by
  rw [h] at act; cases act

theorem awaitedSyns_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedSyns row inc :=
  fun _ _ aw => absurd aw h

/-- The two initial SYNs read as the row's (the SYN-SENT crossing step). -/
theorem awaitedSyns_of_syns {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (peer : PeerSynIrs row inc.proto) (ours : OurSynIss row inc.proto) : AwaitedSyns row inc :=
  fun _ _ _ => ⟨peer, ours⟩

/-- The peer's SYN read against a row with the same IRS and a log with the same arrivals. -/
theorem peerSynIrs_of_same {row row' : conn.Conn Bf Rn} {p p' : List Event}
    (old : PeerSynIrs row p) (irs : row'.recv.irs = row.recv.irs) (rx : rxs p' = rxs p) :
    PeerSynIrs row' p' := by
  intro theirs h
  rw [rx] at h
  rw [irs]
  exact old theirs h

/-- Our SYN read against a row with the same ISS and SND.MAX and a log with the same
transmissions. -/
theorem ourSynIss_of_same {row row' : conn.Conn Bf Rn} {p p' : List Event}
    (old : OurSynIss row p) (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (tx : txs p' = txs p) : OurSynIss row' p' := by
  intro ours h
  rw [tx] at h ⊢
  rw [iss, smax]
  exact old ours h

/-- A step that keeps the state and the marker, the open's side, and the two SYN reads
(under the old ones). -/
theorem awaitedSyns_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedSyns row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (keep : PeerSynIrs row inc.proto ∧ OurSynIss row inc.proto →
      PeerSynIrs row' inc'.proto ∧ OurSynIss row' inc'.proto) : AwaitedSyns row' inc' :=
  fun st act aw => keep (old (state ▸ st) (passive ▸ act) (marker ▸ aw))

theorem reopenedSettled_of_not_synRecv {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    ReopenedSettled row := fun st => absurd st h

theorem reopenedSettled_of_not_from_tw {row : conn.Conn Bf Rn} (h : row.reopen.from_tw = false) :
    ReopenedSettled row := fun _ ftw => by rw [h] at ftw; cases ftw

theorem reopenedSettled_of_not_awaited {row : conn.Conn Bf Rn}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : ReopenedSettled row := fun _ _ => h

/-- A step that keeps the state, the reopened marker and the crossing marker. -/
theorem reopenedSettled_of_same {row row' : conn.Conn Bf Rn} (old : ReopenedSettled row)
    (state : row'.state = row.state) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing) :
    ReopenedSettled row' := by
  intro st ftw
  rw [marker]
  exact old (state ▸ st) (fromTw ▸ ftw)

/-! ## `awaited_fresh` -/

theorem awaitedFresh_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedFresh row inc := fun st => absurd st h

theorem awaitedFresh_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedFresh row inc :=
  fun _ _ aw => absurd aw h

theorem awaitedFresh_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : AwaitedFresh row inc := fun _ act => by
  rw [h] at act; cases act

/-- A step that keeps the state, the marker, the Timestamps option and offer,
Last.ACK.sent, RCV.NXT, IRS and the timestamp byte count, does not move the
clock back, and keeps what the log says of data sent, timestamp state and our
SYNs. -/
theorem awaitedFresh_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedFresh row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (recvNext : row'.recv.next = row.recv.next) (recvIrs : row'.recv.irs = row.recv.irs)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (clock : row.now.val ≤ row'.now.val)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (bytes : ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t)
    (ts : tsState inc'.agreed inc'.proto = tsState inc.agreed inc.proto)
    (ours : ourSyns inc'.proto = ourSyns inc.proto) : AwaitedFresh row' inc' := by
  intro st act aw off on
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := old (state ▸ st) (passive ▸ act) (marker ▸ aw)
    (stamps ▸ off) (offer ▸ on)
  refine ⟨by rw [lastAck, recvNext]; exact h1, by rw [recvNext, recvIrs]; exact h2,
    fun t => by rw [bytes]; exact h3 t, by rw [tsBytes]; exact h4, ?_, by rw [ts]; exact h6,
    by rw [ours]; exact h7⟩
  rw [tsBytesAt]; omega

/-! ## `awaited_quiet` -/

theorem awaitedQuiet_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedQuiet row inc := fun st => absurd st h

theorem awaitedQuiet_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedQuiet row inc :=
  fun _ _ aw => absurd aw h

theorem awaitedQuiet_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : AwaitedQuiet row inc := fun _ act => by
  rw [h] at act; cases act

/-- A step that keeps the state, the marker, the open's side, the owed ECN-Echo
and whether the log sent ECT. -/
theorem awaitedQuiet_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedQuiet row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (ect : ectEver inc'.proto = ectEver inc.proto) : AwaitedQuiet row' inc' := by
  intro st act aw
  obtain ⟨h1, h2⟩ := old (state ▸ st) (passive ▸ act) (marker ▸ aw)
  exact ⟨by rw [ece]; exact h1, by rw [ect]; exact h2⟩

/-- `no_kept_fin` gives no kept peer FIN (`keptPeerFin = none`). -/
theorem keptPeerFin_none_of_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SynSentFresh row inc) : keptPeerFin row = none := by
  rw [keptPeerFin_none_iff]
  exact fun ⟨_, k⟩ => h.no_kept_fin k

/-- A step that keeps the state, the send sequence and the receive window edges keeps
`unsent_wnd`. -/
theorem unsentWnd_of_same {row row' : conn.Conn Bf Rn} (old : UnsentWnd row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge) :
    UnsentWnd row' := by
  intro st hmax
  rw [send] at hmax
  rw [next, edge]
  exact old (state ▸ st) hmax

/-- A step that keeps the state, the send sequence and the crossing marker keeps
`unsent_crossing`. -/
theorem unsentCrossing_of_same {row row' : conn.Conn Bf Rn} (old : UnsentCrossing row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing) :
    UnsentCrossing row' := by
  intro st hmax
  rw [send] at hmax
  rw [marker]
  exact old (state ▸ st) hmax

/-- A row that is not SYN-RECEIVED, or has sent its SYN,ACK, has the two unsent
clauses. -/
theorem unsent_of_not {row : conn.Conn Bf Rn}
    (h : row.state ≠ .SynReceived ∨ row.send.max ≠ row.send.iss) :
    UnsentWnd row ∧ UnsentCrossing row := by
  refine ⟨fun st hmax => ?_, fun st hmax => ?_⟩ <;>
    rcases h with h | h <;> first | exact absurd st h | exact absurd hmax h

/-- The producer at the step that makes a SYN-RECEIVED row with nothing sent
(`start_sending`, then `offer_syn_window`): an unscaled window and no awaited
crossing. -/
theorem unsent_of_fields {row : conn.Conn Bf Rn}
    (wnd : row.recv.edge.val - row.recv.next.val ≤ 65535)
    (marker : row.incarnation.send_cold.crossing ≠ .Awaited) :
    UnsentWnd row ∧ UnsentCrossing row :=
  ⟨fun _ _ => wnd, fun _ _ => marker⟩


end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.recvFinState_of_same
#print axioms TcpLayerTopRowReads.fastUnaLe_of_kept
#print axioms TcpLayerTopRowReads.synAckAck_of_mono
#print axioms TcpLayerTopRowReads.synAckAck_of_same
#print axioms TcpLayerTopRowReads.synAckAck_of_owed
#print axioms TcpLayerTopRowReads.synAckAck_of_step
#print axioms TcpLayerTopRowReads.synAckAck_of_noRx
#print axioms TcpLayerTopRowReads.synAckAck_of_synced
#print axioms TcpLayerTopRowReads.synAckAck_of_sent
#print axioms TcpLayerTopRowReads.seatReads_of_same
#print axioms TcpLayerTopRowReads.seatReads_of_armed
#print axioms TcpLayerTopRowReads.seatReads_of_not_four
#print axioms TcpLayerTopRowReads.isnDuePassive_of_same
#print axioms TcpLayerTopRowReads.synRecvUnheld_of_same
#print axioms TcpLayerTopRowReads.synRecvFresh_of_same
#print axioms TcpLayerTopRowReads.synRecvFresh_of_kept
#print axioms TcpLayerTopRowReads.rtoArmed_of_mono
#print axioms TcpLayerTopRowReads.rtoArmed_of_same
#print axioms TcpLayerTopRowReads.rtoArmed_of_deadline_val
#print axioms TcpLayerTopRowReads.awaitedOpen_of_same
#print axioms TcpLayerTopRowReads.awaitedLogOk_of_eq
#print axioms TcpLayerTopRowReads.awaitedLogOk_append
#print axioms TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads
#print axioms TcpLayerTopRowReads.awaitedFresh_of_same
#print axioms TcpLayerTopRowReads.unsentWnd_of_same
#print axioms TcpLayerTopRowReads.unsentCrossing_of_same
#print axioms TcpLayerTopRowReads.unsent_of_not
#print axioms TcpLayerTopRowReads.unsent_of_fields
#print axioms TcpLayerTopRowReads.noKeptFin_of_far
#print axioms TcpLayerTopRowReads.noKeptFin_of_empty
#print axioms TcpLayerTopRowReads.synSent_of_same
#print axioms TcpLayerTopRowReads.recoverIss_of_same
#print axioms TcpLayerTopRowReads.handoffSent_of_same
#print axioms TcpLayerTopRowReads.ourSynIss_of_send
#print axioms TcpLayerTopRowReads.keptPeerFin_none_of_synSent
#print axioms TcpLayerTopRowReads.probeSync_of_same
#print axioms TcpLayerTopRowReads.crossingTaken_of_same
#print axioms TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn
#print axioms TcpLayerTopRowReads.crossingAwaited_of_same
#print axioms TcpLayerTopRowReads.ecnMayMark_append
#print axioms TcpLayerTopRowReads.awaitedSyns_of_same
#print axioms TcpLayerTopRowReads.peerSynIrs_of_same
#print axioms TcpLayerTopRowReads.ourSynIss_of_same
#print axioms TcpLayerTopRowReads.reopenedSettled_of_same
#print axioms TcpLayerTopRowReads.finAckOwed_of_tw
#print axioms TcpLayerTopRowReads.finAckOwed_of_far
#print axioms TcpLayerTopRowReads.finAckOwed_of_owed
#print axioms TcpLayerTopRowReads.finAckOwed_of_not_fin
#print axioms TcpLayerTopRowReads.finAckOwed_of_mono
#print axioms TcpLayerTopRowReads.finAckOwed_of_same
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_le
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_mono
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_same
#print axioms TcpLayerTopRowReads.synUnseen_of_tw
#print axioms TcpLayerTopRowReads.synUnseen_of_probe_false
#print axioms TcpLayerTopRowReads.synUnseen_of_same
#print axioms TcpLayerTopRowReads.synackHead_of_tw
#print axioms TcpLayerTopRowReads.synackHead_of_head
#print axioms TcpLayerTopRowReads.synackHead_of_log
#print axioms TcpLayerTopRowReads.synackHead_of_noRx
#print axioms TcpLayerTopRowReads.synackHead_of_synced
#print axioms TcpLayerTopRowReads.closingNoText_of_not_closing
#print axioms TcpLayerTopRowReads.closingNoText_of_empty
#print axioms TcpLayerTopRowReads.closingNoText_of_mono
#print axioms TcpLayerTopRowReads.closingNoText_of_same
#print axioms TcpLayerTopRowReads.closingNoText_of_arrive
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_not
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_not_timeout
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_past
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_le
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_same
#print axioms TcpLayerTopRowReads.mssPos_of_pos
#print axioms TcpLayerTopRowReads.mssPos_of_kept
#print axioms TcpLayerTopRowReads.mssPos_of_same

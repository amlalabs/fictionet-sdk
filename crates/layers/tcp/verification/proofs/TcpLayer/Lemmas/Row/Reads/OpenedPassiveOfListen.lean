import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowReads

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
* a SYN-RECEIVED row whose SYN or SYN,ACK was retransmitted on the wire
  has a window of at most one SMSS (`syn_recv_lost`, `SynRecvLost`,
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
  ts_bytes_zero : row.send_cold.ts_bytes.val = 0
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

/-- An actively opened SYN-RECEIVED row awaiting the crossing SYN,ACK has the log's two
initial SYNs as its own (RFC 9293 section 3.10.7.3, SYN-SENT fourth check: IRS is the
peer's SEG.SEQ; our SYN went with ISS). -/
def AwaitedSyns {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited → PeerSynIrs row inc.proto ∧ OurSynIss row inc.proto

/-- While a SYN-RECEIVED row keeps ECN on, the peer has not refused it (RFC 3168 section
6.1.1.1), also before our first SYN,ACK has gone. -/
def EcnUnrefused {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → row.agreed.ecn = .On → TcpProtoSpec.ecnRefused inc.proto = false

/-- The row reads kept outside `RowMatchesInc` for the row `row` against its
last log `inc`. -/
structure RowReads (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ka_off_probes  : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8
  tw_probes_zero : row.state = .TimeWait → row.probes_unanswered = 0#u8
  ecn_off_quiet  : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false
  ecn_may_mark   : HasFourTuple row.state → row.state ≠ .SynSent → EcnMayMarkReady row → row.agreed.ecn = conn.Ecn.On →
                     TcpProtoSpec.ecnMayMark inc.proto = true
  ecn_unrefused  : EcnUnrefused row inc
  tw_no_handoff  : row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None
  challenge_sync : HasFourTuple row.state → row.challenge.window_ms.val ≤ row.now.val ∧
                     ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
                       TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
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
  first_syn_ack : FirstSynAckOwed row inc
  closing_tw_early : ClosingTwEarly row

section
variable {Bf Rn : Type}

theorem ecnUnrefused_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : EcnUnrefused row inc) (state : row'.state = row.state)
    (ecn : row'.agreed.ecn = row.agreed.ecn)
    (kept : TcpProtoSpec.ecnRefused inc.proto = false → TcpProtoSpec.ecnRefused inc'.proto = false) :
    EcnUnrefused row' inc' :=
  fun received on => kept (old (state ▸ received) (ecn ▸ on))

theorem ecnUnrefused_of_off {row : conn.Conn Bf Rn} {inc : Inc Msg} (off : row.agreed.ecn = .Off) :
    EcnUnrefused row inc := fun _ on => nomatch off.symm.trans on

/-- A step that keeps the state and appends to a log past the peer's SYN. -/
theorem synackHead_of_synced {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (state : row'.state = row.state) (agreed : inc'.agreed = inc.agreed)
    (x : TcpProtoSpec.Rx) (proto : inc'.proto = inc.proto ++ [.received x])
    (hps : (TcpProtoSpec.peerSyn inc.proto).isSome = true)
    (ordinary : x.d.action = .replyAck → TcpProtoSpec.passiveSynRetry inc.agreed inc.proto x = false) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := by
  intro four ntw
  unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
  rw [agreed, proto]
  exact TcpLayerTopRowSynUnacked.head_snoc_received_synced hps ordinary (old (state ▸ four) (state ▸ ntw))

/-- A step that appends to a log past the peer's SYN, keeps the state and the
send sequence, and clears no owed ACK. -/
theorem synAckAck_of_synced {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (agreed : inc'.agreed = inc.agreed)
    (x : TcpProtoSpec.Rx) (proto : inc'.proto = inc.proto ++ [.received x])
    (hps : (TcpProtoSpec.peerSyn inc.proto).isSome = true)
    (ordinary : x.d.action = .replyAck → TcpProtoSpec.passiveSynRetry inc.agreed inc.proto x = false)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una)
    (first : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack)
    (source : row.state = .SynReceived → row.send.max ≠ row.send.iss →
      x.d.action = .replyAck ∨ ((x.d.action = .dropSilent ∨ x.d.action = .replyRst) ∧
        (row'.ack_owed = true → row.ack_owed = true))) :
    SynAckAckOwed row' inc' := by
  apply synAckAck_of_step old state (fun h => by
    rw [agreed, proto] at h
    exact TcpLayerTopRowSynUnacked.mem_snoc_received_synced hps ordinary h) max iss ack una first
  intro received past flag
  rw [agreed, proto, ResetProgress.owedReplies_append]
  rcases source received past with answer | ⟨action, preserved⟩
  · left
    exact ⟨x.d.rcvNxt, by simp [Replies.owedStep_replyAck _ answer, ordinary answer]⟩
  · right
    refine ⟨preserved flag, fun n member => ?_⟩
    have stable := settleOwed_of_not_process (a := inc.agreed) (p := inc.proto) (x := x)
      (owedReplies inc.agreed inc.proto) (by rcases action with drop | reset <;> simp_all)
    rcases action with drop | reset
    · simpa [TcpProtoSpec.owedStep, demandedReply, drop, stable] using member
    · simp [TcpProtoSpec.owedStep, demandedReply, reset, stable, queueDemand, member]

/-- A repeated passive SYN rewinds only the send cursor. Its queued SYN,ACK
shares the old queue, so any standalone ACK already owed keeps its origin. -/
theorem passiveRetryReplies {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : TcpProtoSpec.Rx}
    (old : RowReads deviceMtu row inc) (received : row.state = .SynReceived)
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto ++ [.received x])
    (answer : x.d.action = .replyAck) (retry : passiveSynRetry inc.agreed inc.proto x = true)
    (prior : (ourSyns inc.proto).any (·.isSynAck) = true) (noFin : ourFinSeq inc.proto = none) :
    TcpLayerTopRowSynUnacked.SynAckOwedHead inc' ∧
      SynAckAckOwed (TcpEffect.passiveSynRetryRow row) inc' := by
  have four : HasFourTuple row.state := by rw [received]; trivial
  constructor
  · unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [agreed, proto]
    exact TcpLayerTopRowSynUnacked.head_snoc_received
      (fun _ _ => ⟨noFin, fun first => Bool.noConfusion (prior.symm.trans first)⟩)
      (old.synack_head four (fun tw => nomatch received.symm.trans tw))
  · intro state una
    constructor
    · intro _ marker
      have first := ((old.first_syn_ack four).2 marker).2 state una
      exact Bool.noConfusion (prior.symm.trans first)
    · intro past gone sr flag
      obtain ⟨n, member⟩ := (old.synack_ack state una).2 past gone sr flag
      refine ⟨n, ?_⟩
      rw [agreed, proto, ResetProgress.owedReplies_append]
      simp [Replies.owedStep_replyAck _ answer, retry, member]

/-- The cursor rewind satisfies a newly owed SYN,ACK. Earlier ordinary replies
still refer to the same ACK flag and receive window. -/
theorem passiveRetryOwedSync
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : TcpProtoSpec.Rx} (old : RowMatchesInc deviceMtu lwB lwE l nm row inc) (una : row.send.una = row.send.iss)
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto ++ [.received x])
    (answer : x.d.action = .replyAck) (retry : passiveSynRetry inc.agreed inc.proto x = true) :
    TcpLayerTopFrame.Fld.owed_sync.holds deviceMtu lwB lwE l' nm (TcpEffect.passiveSynRetryRow row) inc' := by
  intro four q member
  rw [agreed, proto, ResetProgress.owedReplies_append] at member
  rw [Replies.owedStep_replyAck _ answer, ite_eq_left retry] at member
  rcases mem_queueDemand.mp member with previous | rfl
  · rcases old.owed_sync four q previous with bare | ⟨_, _, _, _, _, past⟩ | ⟨rfl, _⟩
    · exact .inl bare
    · rw [una] at past
      exact (Nat.lt_irrefl _ past).elim
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-- A LISTEN row was opened passively: its log is listening, so its last OPEN was
passive (`RowMatchesInc.listen_sync`, `settings_sync`). -/
theorem opened_passive_of_listen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hlis : row.state = .Listen) :
    row.opened = conn.Opened.Passive := by
  have hlis_tr : listening (entries inc.log) = true := (hm.listen_sync hlis).2.1
  have hop_pass : openedPassively (entries inc.log) = true := by
    have h1 := hlis_tr
    unfold listening at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    unfold openedPassively
    exact beq_iff_eq.mpr h1.1.1.1
  have h0 := hm.settings_sync.2.2.2.2.2.2.2.2.2
  rw [hop_pass] at h0
  cases ho : row.opened with
  | Passive => rfl
  | Active => rw [ho] at h0; cases h0

/-- **The FIN-WAIT-1 row of a simultaneous open whose SYN is not yet acknowledged**
(SND.UNA = ISS) without window scaling has send shift zero: the agreement at the
crossing SYN set them together (RFC 7323 section 2.2), and nothing after changes
them apart. -/
theorem finWait1_una_iss_send_shift_off_of_reads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : RowReads deviceMtu row inc) (fw1 : row.state = .FinWait1)
    (_una : row.send.una = row.send.iss) (off : row.agreed.scaling = .Off) :
    row.agreed.send_shift.val = 0 :=
  reads.shift_off (by rw [fw1]; trivial) (by rw [fw1]; exact conn.State.noConfusion) off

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

/-! ## `awaited_syns` and `reopened_settled` -/

theorem awaitedSyns_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedSyns row inc := fun st => absurd st h

theorem awaitedSyns_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedSyns row inc :=
  fun _ _ aw => absurd aw h

/-- The two initial SYNs read as the row's (the SYN-SENT crossing step). -/
theorem awaitedSyns_of_syns {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (peer : PeerSynIrs row inc.proto) (ours : OurSynIss row inc.proto) : AwaitedSyns row inc :=
  fun _ _ _ => ⟨peer, ours⟩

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

end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.passiveRetryOwedSync
#print axioms TcpLayerTopRowReads.passiveRetryReplies
#print axioms TcpLayerTopRowReads.synAckAck_of_synced
#print axioms TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads
#print axioms TcpLayerTopRowReads.synSent_of_same
#print axioms TcpLayerTopRowReads.ourSynIss_of_send
#print axioms TcpLayerTopRowReads.probeSync_of_same
#print axioms TcpLayerTopRowReads.awaitedSyns_of_same
#print axioms TcpLayerTopRowReads.ourSynIss_of_same
#print axioms TcpLayerTopRowReads.synackHead_of_synced

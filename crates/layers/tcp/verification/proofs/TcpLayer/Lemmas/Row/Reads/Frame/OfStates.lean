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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Part RowAgree)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowReads

/-! # The frame theorem for `RowReads` (`TcpLayerTopRowReadsFrame`)

`RowReads row inc` (`TcpLayerTopRowReads`) is a structure of clauses, each a
fact of a live row and its record's last log. A step that changes a row or its
log re-proves the structure; most clauses read nothing the step changed. This
module lets a step prove only the clauses it touches, as `rowMatchesInc_frame`
(`TcpLayerTopFrame`) does for `RowMatchesInc`:

* `Clause`: one constructor per field of `RowReads`, named as the field;
  `Clause.holds`: each field's statement, word for word; `rowReads_iff`:
  `RowReads` holds exactly when every clause holds (Lean checks both
  directions against the structure, so a field added to `RowReads` breaks this
  module until it gets its constructor here).
* What each clause reads of the row: `Clause.rowReads` (the parts `Part` of
  `TcpLayerTopFrameReads`, with `Part.Same`) and `Clause.xReads` (`XPart`: the
  row fields that no field of `RowMatchesInc` reads, and the ECN flags one at a
  time where `Part.ecnState` groups them). `Part` itself is not extended:
  producers of `RowMatchesInc` case on it.
* What each clause reads of the log: `Clause.logReads`, groups of log
  observers `RObs` (`TcpLayerTopRowReadsLog`).
* `Clause.frame`: a clause holds after a step that keeps every part and group
  it reads. `Clause.offIn` / `Clause.off_holds`: a clause guarded by a state
  holds of a row in another state.
* `RowReads.frame`: the new row reads from the old ones, a proof that every
  part outside `changed` / `changedX` is kept, a proof that every group in
  `kept` is kept, the states `sts` the new row may be in, and a proof of only
  the clauses `Clause.Touched` leaves that are not vacuous in all of `sts`.

Use: `refine RowReads.frame old [parts] hparts [xparts] hxparts [groups] hgroups
[states] hstate ?_`, then `reads_rest`, which leaves one goal per touched
clause, named by the clause (`case fin_ack_owed => ...`). `parts_same` and
`xparts_same` prove `hparts` / `hxparts` for a row built with `{ row with ... }`
from the fields' definitional equalities (the clock from a hypothesis).
-/

/-! ## The clauses -/

/-- A field of `RowReads`. -/
inductive Clause where
  | ka_off_probes | tw_probes_zero | ecn_off_quiet | ecn_may_mark | ecn_unrefused
  | tw_no_handoff
  | challenge_sync | syn_sent | probe_sync | crossing_taken | crossing_awaited
  | unsent_wnd | unsent_crossing | awaited_syns | reopened_settled | fin_ack_owed
  | awaited_fresh | synrecv_max | awaited_open | awaited_quiet | syn_unseen
  | synack_head | shift_off | closing_no_text | synack_ack | seat_reads | isn_chosen
  | syn_recv_fresh | rto_armed | syn_recv_lost | fw1_syn_cong | recv_fin_state | fin_past_iss | fast_una_le
  | cwnd_le_largest | iss_guard | isn_due_passive | syn_sent_timeout | mss_pos
  | fast_recover_lt_ru
  | syn_recv_unheld | syn_timers_quiet | timer_resend_cursor | cwnd_floor | first_syn_ack
  | closing_tw_early
  deriving DecidableEq, Repr

section
variable {Bf Rn : Type}

/-- Each field's statement, word for word as in `RowReads`. -/
def Clause.holds (deviceMtu : Aeneas.Std.U32) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Clause → Prop
  | .ka_off_probes =>
    HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8
  | .tw_probes_zero => row.state = .TimeWait → row.probes_unanswered = 0#u8
  | .ecn_off_quiet =>
    HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false
  | .ecn_may_mark =>
    HasFourTuple row.state → row.state ≠ .SynSent → EcnMayMarkReady row →
      row.agreed.ecn = conn.Ecn.On → TcpProtoSpec.ecnMayMark inc.proto = true
  | .ecn_unrefused => EcnUnrefused row inc
  | .tw_no_handoff => row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None
  | .challenge_sync =>
    HasFourTuple row.state → row.challenge.window_ms.val ≤ row.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
          (entries inc.log) row.challenge.window_ms.val
  | .syn_sent => row.state = .SynSent → SynSentFresh row inc
  | .probe_sync => TcpLayerTopDataGeneralGoProcProbe.ProbeSync row inc
  | .crossing_taken => CrossingTaken row inc
  | .crossing_awaited => CrossingAwaited row inc
  | .unsent_wnd => UnsentWnd row
  | .unsent_crossing => UnsentCrossing row
  | .awaited_syns => AwaitedSyns row inc
  | .reopened_settled => ReopenedSettled row
  | .fin_ack_owed => FinAckOwed row
  | .awaited_fresh => AwaitedFresh row inc
  | .synrecv_max => SynRecvMaxLe row
  | .awaited_open => AwaitedOpen row inc
  | .awaited_quiet => AwaitedQuiet row inc
  | .syn_unseen => row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row
  | .synack_head =>
    HasFourTuple row.state → row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc
  | .shift_off => ShiftOff row
  | .closing_no_text => ClosingNoText row
  | .synack_ack => SynAckAckOwed row inc
  | .seat_reads => SeatReads row inc
  | .isn_chosen => IsnChosen row inc
  | .syn_recv_fresh => SynRecvFresh row
  | .rto_armed => RtoArmed row
  | .syn_recv_lost => SynRecvLost row inc
  | .fw1_syn_cong => Fw1SynCong row inc
  | .recv_fin_state => RecvFinState row
  | .fin_past_iss => FinPastIss row
  | .fast_una_le => FastUnaLe row
  | .cwnd_le_largest => CwndLeLargest row
  | .iss_guard => IssGuard row
  | .isn_due_passive => IsnDuePassive row
  | .syn_sent_timeout => SynSentTimeoutCwnd row
  | .mss_pos => MssPos row
  | .fast_recover_lt_ru => FastRecoverLtRu row
  | .syn_recv_unheld => SynRecvUnheld row
  | .syn_timers_quiet => SynTimersQuiet row
  | .timer_resend_cursor => TimeoutResendCursor row
  | .cwnd_floor => CwndFloor row
  | .first_syn_ack => FirstSynAckOwed row inc
  | .closing_tw_early => ClosingTwEarly row

/-- `RowReads` holds exactly when every clause holds. -/
theorem rowReads_iff (row : conn.Conn Bf Rn) (inc : Inc Msg) :
    RowReads deviceMtu row inc ↔ ∀ c : Clause, c.holds deviceMtu row inc := by
  constructor
  · intro h c
    cases c
    exacts [h.ka_off_probes, h.tw_probes_zero, h.ecn_off_quiet, h.ecn_may_mark,
      h.ecn_unrefused, h.tw_no_handoff,
      h.challenge_sync, h.syn_sent, h.probe_sync, h.crossing_taken, h.crossing_awaited,
      h.unsent_wnd, h.unsent_crossing, h.awaited_syns, h.reopened_settled, h.fin_ack_owed,
      h.awaited_fresh, h.synrecv_max, h.awaited_open, h.awaited_quiet, h.syn_unseen,
      h.synack_head, h.shift_off, h.closing_no_text, h.synack_ack, h.seat_reads, h.isn_chosen,
      h.syn_recv_fresh, h.rto_armed, h.syn_recv_lost, h.fw1_syn_cong, h.recv_fin_state,
      h.fin_past_iss, h.fast_una_le, h.cwnd_le_largest, h.iss_guard, h.isn_due_passive,
      h.syn_sent_timeout, h.mss_pos, h.fast_recover_lt_ru,
      h.syn_recv_unheld, h.syn_timers_quiet, h.timer_resend_cursor, h.cwnd_floor,
      h.first_syn_ack, h.closing_tw_early]
  · intro h
    exact ⟨h .ka_off_probes, h .tw_probes_zero, h .ecn_off_quiet, h .ecn_may_mark,
      h .ecn_unrefused, h .tw_no_handoff, h .challenge_sync, h .syn_sent, h .probe_sync, h .crossing_taken,
      h .crossing_awaited, h .unsent_wnd, h .unsent_crossing, h .awaited_syns,
      h .reopened_settled, h .fin_ack_owed, h .awaited_fresh, h .synrecv_max, h .awaited_open,
      h .awaited_quiet, h .syn_unseen, h .synack_head, h .shift_off, h .closing_no_text,
      h .synack_ack, h .seat_reads, h .isn_chosen, h .syn_recv_fresh, h .rto_armed, h .syn_recv_lost,
      h .fw1_syn_cong, h .recv_fin_state, h .fin_past_iss, h .fast_una_le, h .cwnd_le_largest,
      h .iss_guard, h .isn_due_passive, h .syn_sent_timeout, h .mss_pos, h .fast_recover_lt_ru,
      h .syn_recv_unheld, h .syn_timers_quiet,
      h .timer_resend_cursor, h .cwnd_floor, h .first_syn_ack, h .closing_tw_early⟩

/-- A clause of the row reads. -/
theorem RowReads.clause {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : RowReads deviceMtu row inc)
    (c : Clause) : c.holds deviceMtu row inc :=
  (rowReads_iff row inc).mp h c

/-- The row reads from their clauses. -/
theorem RowReads.ofClauses {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ c : Clause, c.holds deviceMtu row inc) : RowReads deviceMtu row inc :=
  (rowReads_iff row inc).mpr h

end

/-! ## What each clause reads of the row -/

/-- A row field read by some clause of `RowReads` and not a `Part`: read by no
field of `RowMatchesInc`, or (the ECN flags) grouped there in `Part.ecnState`. -/
inductive XPart where
  | firstHandoff | challenge | probeSeen | isn | activeTsOffer | eceOwed | ecnHold | reducedUntil
  | persist | resend | timerResent | limitedCredit | firstSynAck | isnChosenAt
  deriving DecidableEq, Repr

/-- `row'` keeps part `p` of `row`. -/
def XPart.Same {Bf Rn : Type} : XPart → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .firstHandoff, r, r' => r'.retrans.first_handoff = r.retrans.first_handoff
  | .challenge, r, r' => r'.challenge = r.challenge
  | .probeSeen, r, r' => r'.retrans.probe_seen = r.retrans.probe_seen
  | .isn, r, r' => r'.isn = r.isn
  | .activeTsOffer, r, r' => r'.send_cold.active_ts_offer = r.send_cold.active_ts_offer
  | .eceOwed, r, r' => r'.ecn.ece_owed = r.ecn.ece_owed
  | .ecnHold, r, r' => r'.ecn.timer_hold = r.ecn.timer_hold
  | .reducedUntil, r, r' => r'.ecn.reduced_until = r.ecn.reduced_until
  | .persist, r, r' => r'.timers.persist = r.timers.persist
  | .resend, r, r' => r'.incarnation.resend = r.incarnation.resend
  | .timerResent, r, r' =>
    r'.send_cold.rxt = r.send_cold.rxt ∧ r'.send_cold.timer_resent = r.send_cold.timer_resent
  | .limitedCredit, r, r' => r'.send_cold.limited_credit = r.send_cold.limited_credit
  | .firstSynAck, r, r' => r'.send_cold.first_syn_ack = r.send_cold.first_syn_ack
  | .isnChosenAt, r, r' => r'.incarnation.isn_chosen_at = r.incarnation.isn_chosen_at

/-- Every part in `ps` is kept from `row` to `row'`. -/
def XAgree {Bf Rn : Type} (ps : List XPart) (row row' : conn.Conn Bf Rn) : Prop :=
  ∀ p ∈ ps, p.Same row row'

theorem XPart.same_refl {Bf Rn : Type} (p : XPart) (row : conn.Conn Bf Rn) : p.Same row row := by
  cases p <;> first | exact rfl | exact ⟨rfl, rfl⟩

/-- The `Part`s clause `c` reads. -/
def Clause.rowReads : Clause → List Part
  | .ka_off_probes => [.state, .keepAliveMs, .probesUnanswered]
  | .tw_probes_zero => [.state, .probesUnanswered]
  | .ecn_off_quiet => [.state, .agreed]
  | .ecn_may_mark => [.state, .sendIss, .sendMax, .agreed]
  | .ecn_unrefused => [.state, .agreed]
  | .tw_no_handoff => [.state]
  | .challenge_sync => [.state, .now]
  | .syn_sent =>
    [.state, .timersAck, .recvUnack, .recvColdUrgent, .recvNext, .recvEdge, .recvColdFin,
      .sendColdTs, .now, .sendColdLoss, .agreed, .retransState, .sendIss, .sendMax,
      .opened, .congestion, .sendNext]
  | .probe_sync => [.state, .probeAnswered]
  | .crossing_taken | .crossing_awaited => [.state, .crossing]
  | .unsent_wnd => [.state, .sendMax, .sendIss, .recvEdge, .recvNext]
  | .unsent_crossing => [.state, .sendMax, .sendIss, .crossing]
  | .awaited_syns => [.state, .crossing, .recvIrs, .sendIss, .sendMax]
  | .reopened_settled => [.state, .reopenFromTw, .crossing]
  | .fin_ack_owed => [.state, .recvFin, .timersAck, .ackOwed]
  | .awaited_fresh =>
    [.state, .crossing, .agreed, .offerTs, .lastAckSent, .recvNext, .recvIrs, .sendColdTs, .now]
  | .synrecv_max => [.state, .sendIss, .sendMax]
  | .awaited_open => [.state, .crossing, .agreed]
  | .awaited_quiet => [.state, .crossing]
  | .syn_unseen => [.state, .sendIss, .sendUna]
  | .synack_head => [.state]
  | .shift_off => [.state, .agreed]
  | .closing_no_text => [.state, .sendUna, .sendIss, .sendBuffer]
  | .synack_ack => [.state, .sendUna, .sendIss, .sendMax, .ackOwed]
  | .seat_reads => [.state, .sendMax, .sendIss, .congestion]
  | .isn_chosen => [.state, .sendMax, .sendIss, .reopenFromTw, .now]
  | .syn_recv_fresh => [.state, .congestion, .agreed, .sendColdLoss, .recvColdFin, .sendIss,
      .sendMax]
  | .rto_armed => [.state, .sendUna, .sendMax, .timersRetransmit, .rtt, .now]
  | .syn_recv_lost => [.state, .congestion, .sendIss, .sendMax]
  | .fw1_syn_cong => [.state, .sendUna, .sendIss, .congestion, .agreed, .sendColdLoss]
  | .recv_fin_state => [.state, .recvFin]
  | .fin_past_iss => [.state, .sendFin, .sendIss, .sendMax]
  | .fast_una_le => [.state, .congestion, .sendUna]
  | .cwnd_le_largest => [.state, .congestion]
  | .iss_guard => [.state, .sendUna, .sendIss, .congestion, .sendMax, .sendFin]
  | .isn_due_passive => [.state, .sendMax, .sendIss, .opened, .reopenFromTw]
  | .syn_sent_timeout => [.state, .congestion, .sendUna, .sendIss]
  | .mss_pos => [.state, .congestion]
  | .fast_recover_lt_ru => [.state, .agreed, .congestion]
  | .syn_recv_unheld => [.state]
  | .syn_timers_quiet => [.state, .timersAck, .probesUnanswered]
  | .timer_resend_cursor => [.state, .congestion, .sendUna, .sendIss, .sendNext]
  | .cwnd_floor => [.state, .congestion, .sendUna, .sendIss]
  | .first_syn_ack => [.state, .sendUna, .sendIss, .sendMax]
  | .closing_tw_early => [.state, .recvEarly]

/-- The `XPart`s clause `c` reads. -/
def Clause.xReads : Clause → List XPart
  | .ecn_off_quiet | .awaited_quiet => [.eceOwed]
  | .tw_no_handoff => [.firstHandoff]
  | .challenge_sync => [.challenge]
  | .syn_sent => [.firstHandoff, .activeTsOffer, .eceOwed, .ecnHold, .limitedCredit]
  | .probe_sync | .syn_unseen => [.probeSeen]
  | .seat_reads => [.isn, .firstHandoff, .reducedUntil, .ecnHold]
  | .isn_chosen => [.isn, .isnChosenAt]
  | .isn_due_passive | .syn_recv_fresh => [.isn]
  | .syn_recv_unheld => [.ecnHold]
  | .syn_timers_quiet => [.persist]
  | .rto_armed => [.ecnHold]
  | .iss_guard => [.ecnHold, .reducedUntil]
  | .fast_recover_lt_ru => [.reducedUntil]
  | .timer_resend_cursor => [.resend, .timerResent]
  | .first_syn_ack | .synack_ack => [.firstSynAck]
  | _ => []

/-- The groups clause `c` reads. -/
def Clause.logReads : Clause → List RObs
  | .ecn_may_mark => [.ecnMark]
  | .ecn_unrefused => [.ecnRefused]
  | .challenge_sync => [.challenge]
  | .syn_sent => [.owed, .bytes, .ourSyn]
  | .probe_sync => [.probes]
  | .crossing_taken => [.syns]
  | .crossing_awaited => [.syns, .crossingAck]
  | .awaited_syns => [.syns, .peerIrs, .ourSyn]
  | .awaited_fresh => [.syns, .bytes, .ts]
  | .awaited_open => [.awaitedLog]
  | .awaited_quiet => [.syns, .ect]
  | .synack_head => [.synHead]
  | .synack_ack => [.owed]
  | .seat_reads => [.reduction]
  | .isn_chosen => [.created]
  | .syn_recv_lost => [.syns, .lost]
  | .fw1_syn_cong => [.lost]
  | .first_syn_ack => [.syns]
  | _ => []

/-! ## Clauses that say nothing in a state -/

/-- Clause `c` says nothing while the row is in state `s` (every statement of
it is guarded by other states). -/
def Clause.offIn : Clause → conn.State → Bool
  | .ka_off_probes, s | .ecn_off_quiet, s | .challenge_sync, s
  | .rto_armed, s | .fin_past_iss, s | .fast_una_le, s | .cwnd_le_largest, s | .mss_pos, s
  | .fast_recover_lt_ru, s | .timer_resend_cursor, s | .cwnd_floor, s =>
    match s with | .Closed | .Listen => true | _ => false
  | .ecn_may_mark, s | .shift_off, s => match s with | .Closed | .Listen | .SynSent => true | _ => false
  | .tw_probes_zero, s | .tw_no_handoff, s => match s with | .TimeWait => false | _ => true
  | .syn_sent, s | .syn_sent_timeout, s => match s with | .SynSent => false | _ => true
  | .crossing_taken, s | .crossing_awaited, s | .unsent_wnd, s | .unsent_crossing, s
  | .awaited_syns, s | .reopened_settled, s | .awaited_fresh, s | .synrecv_max, s
  | .awaited_open, s | .awaited_quiet, s | .syn_recv_fresh, s | .syn_recv_lost, s
  | .isn_due_passive, s | .syn_recv_unheld, s | .ecn_unrefused, s =>
    match s with | .SynReceived => false | _ => true
  | .fin_ack_owed, s | .syn_unseen, s | .synack_head, s | .probe_sync, s =>
    match s with | .Closed | .Listen | .TimeWait => true | _ => false
  | .closing_no_text, s => match s with | .Closing => false | _ => true
  | .synack_ack, s => match s with | .SynReceived | .FinWait1 | .Closing => false | _ => true
  | .seat_reads, s | .isn_chosen, s | .syn_timers_quiet, s =>
    match s with | .SynSent | .SynReceived => false | _ => true
  | .fw1_syn_cong, s => match s with | .FinWait1 | .Closing => false | _ => true
  | .recv_fin_state, s => match s with | .CloseWait | .FinWait1 => false | _ => true
  | .iss_guard, s | .first_syn_ack, s =>
    match s with | .SynSent | .SynReceived | .FinWait1 | .Closing => false | _ => true
  | .closing_tw_early, s => match s with | .Closing | .TimeWait => false | _ => true

/-- A clause that says nothing in the row's state holds. -/
theorem Clause.off_holds {Bf Rn : Type} (c : Clause) {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : c.offIn row.state = true) : c.holds deviceMtu row inc := by
  cases c <;> cases hs : row.state <;> rw [hs] at h <;> simp [Clause.offIn] at h <;>
    simp [Clause.holds, EcnUnrefused, CrossingTaken, CrossingAwaited, UnsentWnd, UnsentCrossing, AwaitedSyns,
      ReopenedSettled, FinAckOwed, AwaitedFresh, SynRecvMaxLe, AwaitedOpen, AwaitedQuiet,
      TcpLayerTopRowSynUnacked.SynUnackedUnseen, ShiftOff, ClosingNoText, SynAckAckOwed,
      SynUnackedState, SeatReads, IsnChosen, SynRecvFresh, RtoArmed, SynRecvLost, Fw1SynCong, RecvFinState,
      FinPastIss,
      FastUnaLe, CwndLeLargest, IssGuard, IsnDuePassive, SynSentTimeoutCwnd, MssPos, FastRecoverLtRu,
      SynRecvUnheld, SynTimersQuiet, TimeoutResendCursor, CwndFloor, FirstSynAckOwed, ClosingTwEarly,
      TcpLayerTopDataGeneralGoProcProbe.ProbeSync, HasFourTuple, hs]

/-! ## The frame theorem -/

/-- Clause `c` reads a part in `changed` or `changedX`, or a group not in `kept`. -/
def Clause.Touched (changed : List Part) (changedX : List XPart) (kept : List RObs) (c : Clause) :
    Bool :=
  c.rowReads.any (fun p => decide (p ∈ changed)) || c.xReads.any (fun p => decide (p ∈ changedX)) ||
    c.logReads.any (fun o => decide (o ∉ kept))

theorem Clause.untouched {c : Clause} {changed : List Part} {changedX : List XPart}
    {kept : List RObs} (h : c.Touched changed changedX kept = false) :
    (∀ p ∈ c.rowReads, p ∉ changed) ∧ (∀ p ∈ c.xReads, p ∉ changedX) ∧
      (∀ o ∈ c.logReads, o ∈ kept) := by
  simp only [Clause.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact ⟨fun p hp hc => h.1.1 p hp hc, fun p hp hc => h.1.2 p hp hc,
    fun o ho => Classical.byContradiction fun hn => h.2 o ho hn⟩

/-- A row without a four-tuple (CLOSED or LISTEN) has every row read: every clause is guarded
by a four-tuple state. -/
theorem RowReads.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowReads deviceMtu row inc :=
  RowReads.ofClauses fun c => c.off_holds (by
    cases hs : row.state <;> rw [hs] at h <;> simp [HasFourTuple] at h <;> cases c <;> rfl)

/-- The row reads of a row in one of the states `sts`, from a proof of only the
clauses not vacuous in every state of `sts`: for a step that makes a new row or
moves the row to another state, when the old row's reads carry nothing. -/
theorem RowReads.of_states {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (sts : List conn.State) (hst : row'.state ∈ sts)
    (h : ∀ c : Clause, sts.all c.offIn = false → c.holds deviceMtu row' inc') : RowReads deviceMtu row' inc' := by
  refine RowReads.ofClauses fun c => ?_
  cases hoff : sts.all c.offIn with
  | true => exact c.off_holds (List.all_eq_true.mp hoff _ hst)
  | false => exact h c hoff

/-- Every state, for `RowReads.frame`'s `sts` when the new row's state is not
known. -/
def allStates : List conn.State :=
  [.Closed, .Listen, .SynSent, .SynReceived, .Established, .FinWait1, .FinWait2, .CloseWait,
    .Closing, .LastAck, .TimeWait]

theorem mem_allStates (s : conn.State) : s ∈ allStates := by
  cases s <;> simp [allStates]

/-- A row known to be in state `t`. -/
theorem state_mem_single {s t : conn.State} (h : s = t) : s ∈ [t] := by
  rw [h]; exact List.mem_singleton_self t

/-- The synchronized states past SYN-RECEIVED other than TIME-WAIT. -/
def syncedStates : List conn.State :=
  [.Established, .FinWait1, .FinWait2, .CloseWait, .Closing, .LastAck]

theorem mem_syncedStates {s : conn.State} (h1 : s ≠ .Closed) (h2 : s ≠ .TimeWait)
    (h3 : s ≠ .Listen) (h4 : s ≠ .SynReceived) (h5 : s ≠ .SynSent) : s ∈ syncedStates := by
  cases s <;> simp_all [syncedStates]

theorem mem_syncedStates_of_four {s : conn.State} (four : HasFourTuple s) (h2 : s ≠ .TimeWait)
    (h4 : s ≠ .SynReceived) (h5 : s ≠ .SynSent) : s ∈ syncedStates := by
  cases s <;> simp_all [syncedStates, HasFourTuple]

/-- The row parts no clause reads. A step may list them in `changed` without
proving anything about them: no clause is touched by them. -/
def unreadParts : List Part :=
  [.ends, .bound, .ecnEnabled, .ecnState, .sendWindow, .sendWl, .sendMaxWindow,
    .recvBuffer, .recvUrgent, .recvColdTs, .sendColdUrgent, .rxAckWindow, .tsRecent,
    .nagle, .ccAlgorithm, .retransLimits, .userTimeoutMs, .reportsEnabled, .tos, .hopLimit, .cubic,
    .repair, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed, .retrySince, .karn,
    .settingsRead, .resend, .probes, .recvColdLast, .orphaned, .ended, .listenerPort]

end TcpLayerTopRowReads

/-- After `refine RowReads.frame ... ?_`: one goal per touched clause that is
not vacuous in every listed state, the others closed by evaluation. -/
macro "reads_rest" : tactic =>
  `(tactic| (intro c hc hoff; cases c <;>
    first
    | exact absurd hc (by decide)
    | exact absurd hoff (by decide)
    | (clear hc hoff; dsimp only [TcpLayerTopRowReads.Clause.holds])))

/-- After `refine RowReads.of_states ... ?_`: one goal per clause that is not
vacuous in every listed state. -/
macro "states_rest" : tactic =>
  `(tactic| (intro c hoff; cases c <;>
    first
    | exact absurd hoff (by decide)
    | (clear hoff; dsimp only [TcpLayerTopRowReads.Clause.holds])))

/-- `∀ p, p ∉ changed → p.Same row row'` for a row whose untouched parts are
definitionally those of `row` (`{ row with ... }`), the clock from a hypothesis
`row.now.val ≤ row'.now.val` in scope. -/
macro "parts_same" : tactic =>
  `(tactic| (intro p hp; cases p <;> first
    | exact False.elim (hp (by decide))
    | exact rfl
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, id⟩
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact Nat.le_refl _
    | assumption))

/-- `∀ p, p ∉ changedX → p.Same row row'` for a row whose untouched `XPart`s are
definitionally those of `row`. -/
macro "xparts_same" : tactic =>
  `(tactic| (intro p hp; cases p <;> first
    | exact False.elim (hp (by decide))
    | exact rfl
    | exact ⟨rfl, rfl⟩
    | assumption))

/-- `∀ p, p ∉ changed → p.Same row row'` from a hypothesis stating it, or from
equations between the fields of `row'` and of `row` (rewritten by `simp only`). -/
syntax "parts_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| parts_by [$hs,*]) =>
    `(tactic| (intro p hp; cases p <;> first
      | exact False.elim (hp (by decide))
      | assumption
      | (simp only [TcpLayerTopFrame.Part.Same, TcpLayerTopInv.probeFields, and_self, imp_self, Nat.le_refl, $hs,*]; done)
      | exact rfl))

/-- `∀ p, p ∉ changedX → p.Same row row'` from equations between the fields of
`row'` and of `row`. -/
syntax "xparts_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| xparts_by [$hs,*]) =>
    `(tactic| (intro p hp; cases p <;> first
      | exact False.elim (hp (by decide))
      | assumption
      | (simp only [TcpLayerTopRowReads.XPart.Same, and_self, $hs,*]; done)
      | exact rfl
      | exact ⟨rfl, rfl⟩))

#print axioms TcpLayerTopRowReads.rowReads_iff
#print axioms TcpLayerTopRowReads.Clause.off_holds
#print axioms TcpLayerTopRowReads.RowReads.of_states
#print axioms TcpLayerTopRowReads.RowReads.of_not_four

import TcpLayerTopRowReads
import TcpLayerTopFrame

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
  observers `RObs`; `RObs.Kept o inc inc'` says a step from log `inc` to
  `inc'` keeps group `o`.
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Part RowAgree)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowReads

/-! ## The clauses -/

/-- A field of `RowReads`. -/
inductive Clause where
  | ka_off_probes | tw_probes_zero | ecn_off_quiet | ecn_may_mark | tw_no_handoff
  | challenge_sync | syn_sent | probe_sync | crossing_taken | crossing_awaited
  | unsent_wnd | unsent_crossing | awaited_syns | reopened_settled | fin_ack_owed
  | awaited_fresh | synrecv_max | awaited_open | awaited_quiet | syn_unseen
  | synack_head | shift_off | closing_no_text | synack_ack | seat_reads
  | syn_recv_fresh | rto_armed | syn_recv_lost | fw1_syn_cong | recv_fin_state | fin_past_iss | fast_una_le
  | cwnd_le_largest | iss_guard | isn_due_passive | syn_sent_timeout | mss_pos
  | fast_recover_lt_ru
  | syn_recv_unheld | syn_timers_quiet | timer_resend_cursor | cwnd_floor
  deriving DecidableEq, Repr

section
variable {Bf Rn : Type}

/-- Each field's statement, word for word as in `RowReads`. -/
def Clause.holds (row : conn.Conn Bf Rn) (inc : Inc Msg) : Clause → Prop
  | .ka_off_probes =>
    HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8
  | .tw_probes_zero => row.state = .TimeWait → row.probes_unanswered = 0#u8
  | .ecn_off_quiet =>
    HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false
  | .ecn_may_mark =>
    HasFourTuple row.state → row.state ≠ .SynSent → EcnMayMarkReady row →
      row.agreed.ecn = conn.Ecn.On → TcpProtoSpec.ecnMayMark inc.proto = true
  | .tw_no_handoff => row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None
  | .challenge_sync =>
    HasFourTuple row.state → row.challenge.window_ms.val ≤ row.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
          (entries inc.log) row.challenge.window_ms.val
  | .syn_sent => row.state = .SynSent → SynSentFresh row inc
  | .probe_sync =>
    HasFourTuple row.state →
      (row.retrans.probe_seen = true ↔
        ((withPrefix inc.proto).any fun pe => match pe.2 with
          | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
      (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true)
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

/-- `RowReads` holds exactly when every clause holds. -/
theorem rowReads_iff (row : conn.Conn Bf Rn) (inc : Inc Msg) :
    RowReads row inc ↔ ∀ c : Clause, c.holds row inc := by
  constructor
  · intro h c
    cases c
    exacts [h.ka_off_probes, h.tw_probes_zero, h.ecn_off_quiet, h.ecn_may_mark, h.tw_no_handoff,
      h.challenge_sync, h.syn_sent, h.probe_sync, h.crossing_taken, h.crossing_awaited,
      h.unsent_wnd, h.unsent_crossing, h.awaited_syns, h.reopened_settled, h.fin_ack_owed,
      h.awaited_fresh, h.synrecv_max, h.awaited_open, h.awaited_quiet, h.syn_unseen,
      h.synack_head, h.shift_off, h.closing_no_text, h.synack_ack, h.seat_reads,
      h.syn_recv_fresh, h.rto_armed, h.syn_recv_lost, h.fw1_syn_cong, h.recv_fin_state,
      h.fin_past_iss, h.fast_una_le, h.cwnd_le_largest, h.iss_guard, h.isn_due_passive,
      h.syn_sent_timeout, h.mss_pos, h.fast_recover_lt_ru,
      h.syn_recv_unheld, h.syn_timers_quiet, h.timer_resend_cursor, h.cwnd_floor]
  · intro h
    exact ⟨h .ka_off_probes, h .tw_probes_zero, h .ecn_off_quiet, h .ecn_may_mark,
      h .tw_no_handoff, h .challenge_sync, h .syn_sent, h .probe_sync, h .crossing_taken,
      h .crossing_awaited, h .unsent_wnd, h .unsent_crossing, h .awaited_syns,
      h .reopened_settled, h .fin_ack_owed, h .awaited_fresh, h .synrecv_max, h .awaited_open,
      h .awaited_quiet, h .syn_unseen, h .synack_head, h .shift_off, h .closing_no_text,
      h .synack_ack, h .seat_reads, h .syn_recv_fresh, h .rto_armed, h .syn_recv_lost,
      h .fw1_syn_cong, h .recv_fin_state, h .fin_past_iss, h .fast_una_le, h .cwnd_le_largest,
      h .iss_guard, h .isn_due_passive, h .syn_sent_timeout, h .mss_pos, h .fast_recover_lt_ru,
      h .syn_recv_unheld, h .syn_timers_quiet,
      h .timer_resend_cursor, h .cwnd_floor⟩

/-- A clause of the row reads. -/
theorem RowReads.clause {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : RowReads row inc)
    (c : Clause) : c.holds row inc :=
  (rowReads_iff row inc).mp h c

/-- The row reads from their clauses. -/
theorem RowReads.ofClauses {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ c : Clause, c.holds row inc) : RowReads row inc :=
  (rowReads_iff row inc).mpr h

end

/-! ## What each clause reads of the row -/

/-- A row field read by some clause of `RowReads` and not a `Part`: read by no
field of `RowMatchesInc`, or (the ECN flags) grouped there in `Part.ecnState`. -/
inductive XPart where
  | firstHandoff | challenge | probeSeen | isn | activeTsOffer | eceOwed | ecnHold | reducedUntil
  | persist | resend | timerResentEnd | probeAt | limitedCredit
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
  | .timerResentEnd, r, r' => r'.send_cold.timer_resent_end = r.send_cold.timer_resent_end
  | .probeAt, r, r' => r'.retrans.probe_at = r.retrans.probe_at
  | .limitedCredit, r, r' => r'.send_cold.limited_credit = r.send_cold.limited_credit

/-- Every part in `ps` is kept from `row` to `row'`. -/
def XAgree {Bf Rn : Type} (ps : List XPart) (row row' : conn.Conn Bf Rn) : Prop :=
  ∀ p ∈ ps, p.Same row row'

theorem XPart.same_refl {Bf Rn : Type} (p : XPart) (row : conn.Conn Bf Rn) : p.Same row row := by
  cases p <;> exact rfl

/-- The `Part`s clause `c` reads. -/
def Clause.rowReads : Clause → List Part
  | .ka_off_probes => [.state, .keepAliveMs, .probesUnanswered]
  | .tw_probes_zero => [.state, .probesUnanswered]
  | .ecn_off_quiet => [.state, .agreed]
  | .ecn_may_mark => [.state, .sendIss, .sendMax, .agreed]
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
  | .syn_recv_fresh => [.state, .congestion, .agreed, .sendColdLoss, .recvColdFin, .sendIss,
      .sendMax]
  | .rto_armed => [.state, .sendUna, .sendMax, .timersRetransmit, .rtt, .now]
  | .syn_recv_lost => [.state, .congestion, .sendNext, .sendIss, .sendMax]
  | .fw1_syn_cong => [.state, .sendUna, .sendIss, .congestion, .agreed, .sendColdLoss, .sendNext]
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
  | .timer_resend_cursor => [.state, .congestion, .sendUna, .sendNext, .sendMax]
  | .cwnd_floor => [.state, .congestion, .sendUna, .sendIss]

/-- The `XPart`s clause `c` reads. -/
def Clause.xReads : Clause → List XPart
  | .ecn_off_quiet | .awaited_quiet => [.eceOwed]
  | .tw_no_handoff => [.firstHandoff]
  | .challenge_sync => [.challenge]
  | .syn_sent => [.firstHandoff, .activeTsOffer, .eceOwed, .ecnHold, .limitedCredit]
  | .probe_sync | .syn_unseen => [.probeSeen]
  | .seat_reads => [.isn, .firstHandoff, .reducedUntil, .ecnHold]
  | .isn_due_passive | .syn_recv_fresh => [.isn]
  | .syn_recv_unheld => [.ecnHold]
  | .syn_timers_quiet => [.persist]
  | .rto_armed => [.ecnHold]
  | .iss_guard => [.ecnHold, .reducedUntil]
  | .fast_recover_lt_ru => [.reducedUntil]
  | .timer_resend_cursor => [.resend, .timerResentEnd]
  | .cwnd_floor => [.probeAt]
  | _ => []

/-! ## What each clause reads of the log -/

/-- A group of log observers read by clauses of `RowReads`. -/
inductive RObs where
  | owed | bytes | syns | ts | ecnMark | challenge | probes | ourSyn | peerIrs | crossingAck
  | awaitedLog | ect | synHead | reduction | lost
  deriving DecidableEq, Repr

/-- The step from the log `inc` to the log `inc'` keeps group `o`: the
observers are unchanged, or (for the monotone ones) what the clauses read of
them stays true. -/
def RObs.Kept (inc inc' : Inc Msg) : RObs → Prop
  | .owed => owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto
  | .bytes => ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t
  | .syns =>
    ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
      passiveOpen inc'.proto = passiveOpen inc.proto
  | .ts => tsState inc'.agreed inc'.proto = tsState inc.agreed inc.proto
  | .ecnMark => TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true
  | .challenge =>
    ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat),
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
          (entries inc.log) w ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc'.agreed
          (entries inc'.log) w
  | .probes => effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto
  | .ourSyn => ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc'.proto
  | .peerIrs => ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc'.proto
  | .crossingAck => crossingAckSeen inc'.proto = crossingAckSeen inc.proto
  | .awaitedLog => AwaitedLogOk inc.proto → AwaitedLogOk inc'.proto
  | .ect => ectEver inc'.proto = ectEver inc.proto
  | .synHead => TcpLayerTopRowSynUnacked.SynAckOwedHead inc → TcpLayerTopRowSynUnacked.SynAckOwedHead inc'
  | .reduction =>
    lastReductionOffset inc.agreed (entries inc.log) = none →
      lastReductionOffset inc'.agreed (entries inc'.log) = none
  | .lost => synLost inc'.proto = synLost inc.proto

/-- Every group is kept by a log and itself. -/
theorem RObs.kept_refl (o : RObs) (inc : Inc Msg) : o.Kept inc inc := by
  cases o
  case owed => exact rfl
  case bytes => show ∀ t, bytesSent inc.proto t = bytesSent inc.proto t; exact fun _ => rfl
  case syns => exact ⟨rfl, rfl, rfl⟩
  case ts => exact rfl
  case ecnMark => exact id
  case challenge =>
    show ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat), _ ≤ _
    exact fun _ _ _ => Nat.le_refl _
  case probes => exact rfl
  case ourSyn =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc.proto
    exact fun _ _ _ h => h
  case peerIrs =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc.proto
    exact fun _ _ _ h => h
  case crossingAck => exact rfl
  case awaitedLog => exact id
  case ect => exact rfl
  case synHead => exact id
  case reduction => exact id
  case lost => exact rfl

/-- A step that leaves the log as it was keeps every group. -/
theorem RObs.kept_of_eq {inc inc' : Inc Msg} (e : inc' = inc) (os : List RObs) :
    ∀ o ∈ os, o.Kept inc inc' := by
  intro o _
  rw [e]
  exact o.kept_refl inc

/-- No group is claimed kept (a step that proves every clause reading the log). -/
theorem RObs.kept_nil {inc inc' : Inc Msg} : ∀ o ∈ ([] : List RObs), o.Kept inc inc' :=
  fun _ h => absurd h List.not_mem_nil

/-- Every group. -/
def RObs.all : List RObs :=
  [.owed, .bytes, .syns, .ts, .ecnMark, .challenge, .probes, .ourSyn, .peerIrs, .crossingAck,
    .awaitedLog, .ect, .synHead, .reduction, .lost]

/-- The groups that read only the Agreed and the protocol events. -/
def RObs.protoGroups : List RObs :=
  [.owed, .bytes, .syns, .ts, .ecnMark, .probes, .ourSyn, .peerIrs, .crossingAck, .awaitedLog,
    .ect, .synHead, .lost]

/-- A step that keeps the Agreed and the protocol events keeps every group
reading only those. -/
theorem RObs.kept_of_proto {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (hp : inc'.proto = inc.proto) : ∀ o ∈ RObs.protoGroups, o.Kept inc inc' := by
  intro o ho
  cases o
  case owed => show owedReplies inc'.agreed inc'.proto = _; rw [hag, hp]
  case bytes => show ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t; intro t; rw [hp]
  case syns =>
    show ourSyns inc'.proto = _ ∧ peerSyns inc'.proto = _ ∧ passiveOpen inc'.proto = _
    rw [hp]; exact ⟨rfl, rfl, rfl⟩
  case ts => show tsState inc'.agreed inc'.proto = _; rw [hag, hp]
  case ecnMark => show _ → TcpProtoSpec.ecnMayMark inc'.proto = true; rw [hp]; exact id
  case challenge => exact absurd ho (by decide)
  case probes => show effProbeAny inc'.agreed inc'.proto = _; rw [hag, hp]
  case ourSyn =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc'.proto
    rw [hp]; exact fun _ _ _ h => h
  case peerIrs =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc'.proto
    rw [hp]; exact fun _ _ _ h => h
  case crossingAck => show crossingAckSeen inc'.proto = _; rw [hp]
  case awaitedLog => show _ → AwaitedLogOk inc'.proto; rw [hp]; exact id
  case ect => show ectEver inc'.proto = _; rw [hp]
  case synHead =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto →
      TcpLayerTopRowSynUnacked.SynAckHeadLog inc'.agreed inc'.proto
    rw [hag, hp]; exact id
  case reduction => exact absurd ho (by decide)
  case lost => show synLost inc'.proto = _; rw [hp]

/-- Appending entries to the log keeps the challenge ACK counts. -/
theorem RObs.challenge_of_append {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es) :
    RObs.challenge.Kept inc inc' := by
  show ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat), _ ≤ _
  intro rb key w
  rw [hag, hlog]
  exact TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ es _

/-- Appending entries that record no reduction keeps a log with no reduction. -/
theorem RObs.reduction_of_append {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, NoRedEntry e) : RObs.reduction.Kept inc inc' := by
  show lastReductionOffset inc.agreed (entries inc.log) = none →
    lastReductionOffset inc'.agreed (entries inc'.log) = none
  intro h
  rw [hag, hlog]
  exact lastReductionOffset_append_noRed _ _ es h quiet

/-- A step that appends entries with no protocol event and no reduction (a
timer or call entry) keeps every group. -/
theorem RObs.kept_of_quiet {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es)
    (hp : inc'.proto = inc.proto) (quiet : ∀ e ∈ es, NoRedEntry e) :
    ∀ o ∈ RObs.all, o.Kept inc inc' := by
  intro o _
  cases o
  case challenge => exact RObs.challenge_of_append hag es hlog
  case reduction => exact RObs.reduction_of_append hag es hlog quiet
  all_goals exact RObs.kept_of_proto hag hp _ (by decide)

/-- A step that appends one protocol event that sends nothing, receives
nothing and closes nothing (`Quiet`, and not `.closed`, which clears the
owed replies), keeping the Agreed, keeps every group reading only those. -/
theorem RObs.kept_of_quietEv {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed) {ev : Event}
    (hp : inc'.proto = inc.proto ++ [ev]) (hq : TcpProtoSpec.Progress.Quiet ev)
    (hnc : ∀ t r, ev ≠ .closed t r) : ∀ o ∈ RObs.protoGroups, o.Kept inc inc' := by
  have hrx : rxs inc'.proto = rxs inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.rxs_quiet hq _
  have htx : txs inc'.proto = txs inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.txs_quiet hq _
  have hos : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.ourSyns_quiet hq _
  have hps : peerSyns inc'.proto = peerSyns inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.peerSyns_quiet hq _
  intro o ho
  cases o
  case owed =>
    show owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto
    rw [hag, hp]
    unfold owedReplies
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
    cases ev
    all_goals first
      | rfl
      | (simp [TcpProtoSpec.Progress.Quiet, TcpProtoSpec.Progress.txOrClose, Event.rx?] at hq; done)
      | exact absurd rfl (hnc _ _)
  case bytes =>
    show ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t
    intro t
    rw [hp, TcpProtoSpec.Progress.bytesSent_quiet hq]
  case syns =>
    show ourSyns inc'.proto = _ ∧ peerSyns inc'.proto = _ ∧ passiveOpen inc'.proto = _
    refine ⟨hos, hps, ?_⟩
    unfold passiveOpen
    rw [hp, TcpProtoSpec.Progress.peerSyn_quiet hq]
  case ts =>
    show tsState inc'.agreed inc'.proto = tsState inc.agreed inc.proto
    rw [hag, hp]
    unfold tsState
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
    cases ev
    all_goals first
      | rfl
      | (simp [TcpProtoSpec.Progress.Quiet, TcpProtoSpec.Progress.txOrClose, Event.rx?] at hq)
  case ecnMark =>
    show TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true
    unfold TcpProtoSpec.ecnMayMark
    rw [htx, hps]
    exact id
  case challenge => exact absurd ho (by decide)
  case probes =>
    show effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto
    rw [hag, hp]
    unfold effProbeAny
    rw [TcpProtoSpec.Progress.withPrefix_append, List.any_append]
    cases ev
    all_goals first
      | (simp; done)
      | (simp [TcpProtoSpec.Progress.Quiet, TcpProtoSpec.Progress.txOrClose, Event.rx?] at hq)
  case ourSyn =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc'.proto
    exact fun _ _ _ h => ourSynIss_of_same h rfl rfl htx
  case peerIrs =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc'.proto
    exact fun _ _ _ h => peerSynIrs_of_same h rfl hrx
  case crossingAck =>
    show crossingAckSeen inc'.proto = _
    rw [hp]
    exact TcpProtoSpec.Progress.crossingAckSeen_quiet hq _
  case awaitedLog => exact awaitedLogOk_of_eq hrx htx
  case ect =>
    show ectEver inc'.proto = _
    unfold ectEver
    rw [htx]
  case synHead =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto →
      TcpLayerTopRowSynUnacked.SynAckHeadLog inc'.agreed inc'.proto
    rw [hag, hp]
    exact TcpLayerTopRowSynUnacked.head_snoc_noRx hq.2
  case reduction => exact absurd ho (by decide)
  case lost =>
    show synLost inc'.proto = _
    exact synLost_congr hos hrx

/-- The groups clause `c` reads. -/
def Clause.logReads : Clause → List RObs
  | .ecn_may_mark => [.ecnMark]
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
  | .syn_recv_lost | .fw1_syn_cong => [.syns, .lost]
  | _ => []

/-! ## Each clause across a step -/

section
variable {Bf Rn : Type}

/-- A clause holds after a step that keeps every part and group of log
observers it reads. -/
theorem Clause.frame (c : Clause) {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hs : RowAgree c.rowReads row row') (hx : XAgree c.xReads row row')
    (hk : ∀ o ∈ c.logReads, o.Kept inc inc') (h : c.holds row inc) : c.holds row' inc' := by
  cases c
  case ka_off_probes =>
    exact kaOffProbes_of_same h (hs .state (by decide)) (hs .keepAliveMs (by decide))
      (hs .probesUnanswered (by decide))
  case tw_probes_zero =>
    exact twProbesZero_of_same h (hs .state (by decide)) (hs .probesUnanswered (by decide))
  case ecn_off_quiet =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact ecnOffQuiet_of_same h (hs .state (by decide)) (by rw [eag]) (hx .eceOwed (by decide))
  case ecn_may_mark =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact ecnMayMark_of_mono h (hs .state (by decide)) (by rw [eag])
      (ecnMayMarkReady_of_same (hs .state (by decide)) (hs .sendIss (by decide))
        (hs .sendMax (by decide)))
      (hk .ecnMark (by decide))
  case tw_no_handoff =>
    exact twNoHandoff_of_same h (hs .state (by decide)) (hx .firstHandoff (by decide))
  case challenge_sync =>
    have st : row'.state = row.state := hs .state (by decide)
    have enow : row.now.val ≤ row'.now.val := hs .now (by decide)
    have ech : row'.challenge = row.challenge := hx .challenge (by decide)
    have kc : ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat),
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
            (entries inc.log) w ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc'.agreed
            (entries inc'.log) w := hk .challenge (by decide)
    dsimp only [Clause.holds] at h ⊢
    intro four
    obtain ⟨hw, hc⟩ := h (by rw [← st]; exact four)
    rw [ech]
    exact ⟨Nat.le_trans hw enow, fun rb key => Nat.le_trans (hc rb key) (kc rb key _)⟩
  case syn_sent =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have ehand : row'.retrans.first_handoff = row.retrans.first_handoff :=
      hx .firstHandoff (by decide)
    have eats : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer :=
      hx .activeTsOffer (by decide)
    have kowed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto :=
      hk .owed (by decide)
    have kbytes : ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t := hk .bytes (by decide)
    have kour : ∀ (B E : Type) (r : conn.Conn B E), OurSynIss r inc.proto → OurSynIss r inc'.proto :=
      hk .ourSyn (by decide)
    have enext : row'.send.next = row.send.next := hs .sendNext (by decide)
    exact synSent_of_same h (fun h0 => by rw [hx .limitedCredit (by decide)]; exact h0)
      (fun h0 => by rw [eiss, emax, enext, econg]; exact h0)
      (hs .state (by decide)) (hs .timersAck (by decide))
      (hs .recvUnack (by decide)) (hs .recvColdUrgent (by decide)).1 (hs .recvNext (by decide))
      (hs .recvEdge (by decide)) (hs .recvColdFin (by decide))
      (fun h0 => by rw [kowed]; exact h0)
      (hs .sendColdTs (by decide)).1 (hs .sendColdTs (by decide)).2 (hs .now (by decide))
      (hs .sendColdLoss (by decide)).2.2.2.2.2.2
      (hx .eceOwed (by decide)) (hx .ecnHold (by decide))
      (fun h0 t => by rw [kbytes t]; exact h0 t)
      (by rw [eag]) (hs .retransState (by decide)).2.1
      (fun h0 => ourSynIss_of_same (kour _ _ row h0) eiss emax rfl)
      (by rw [eag]) (hs .opened (by decide))
      (fun h0 => by rw [econg, eiss]; exact h0)
      (fun h0 => by rw [eiss, emax, ehand]; exact h0)
      (fun h0 => by rw [econg]; exact h0)
      (fun _ h0 => by rw [emax, eiss, eats]; exact h0)
  case probe_sync =>
    exact probeSync_of_same h (hs .state (by decide)) (hx .probeSeen (by decide))
      (hs .probeAnswered (by decide)) (hk .probes (by decide))
  case crossing_taken =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact crossingTaken_of_same h (hs .state (by decide)) (hs .crossing (by decide))
      (by rw [ks.1]) (by rw [ks.2.1]; exact id)
  case crossing_awaited =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    have kca : crossingAckSeen inc'.proto = crossingAckSeen inc.proto := hk .crossingAck (by decide)
    exact crossingAwaited_of_same h (hs .state (by decide)) (hs .crossing (by decide)) ks.2.2
      (by rw [ks.2.1, kca]; exact id)
  case unsent_wnd =>
    have st : row'.state = row.state := hs .state (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have enext : row'.recv.next = row.recv.next := hs .recvNext (by decide)
    have eedge : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide)
    intro sr hmax
    rw [enext, eedge]
    rw [emax, eiss] at hmax
    exact h (by rw [← st]; exact sr) hmax
  case unsent_crossing =>
    have st : row'.state = row.state := hs .state (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have ecr : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing :=
      hs .crossing (by decide)
    intro sr hmax
    rw [ecr]
    rw [emax, eiss] at hmax
    exact h (by rw [← st]; exact sr) hmax
  case awaited_syns =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    have kpeer : ∀ (B E : Type) (r : conn.Conn B E), PeerSynIrs r inc.proto →
        PeerSynIrs r inc'.proto := hk .peerIrs (by decide)
    have kour : ∀ (B E : Type) (r : conn.Conn B E), OurSynIss r inc.proto →
        OurSynIss r inc'.proto := hk .ourSyn (by decide)
    exact awaitedSyns_of_same h (hs .state (by decide)) (hs .crossing (by decide)) ks.2.2
      (fun hpo => ⟨peerSynIrs_of_same (kpeer _ _ row hpo.1) (hs .recvIrs (by decide)) rfl,
        ourSynIss_of_same (kour _ _ row hpo.2) (hs .sendIss (by decide))
          (hs .sendMax (by decide)) rfl⟩)
  case reopened_settled =>
    exact reopenedSettled_of_same h (hs .state (by decide)) (hs .reopenFromTw (by decide))
      (hs .crossing (by decide))
  case fin_ack_owed =>
    have eow : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
    exact finAckOwed_of_same h (hs .state (by decide)) (hs .recvFin (by decide))
      (hs .timersAck (by decide)) (fun h0 => by rw [eow]; exact h0)
  case awaited_fresh =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact awaitedFresh_of_same h (hs .state (by decide)) (hs .crossing (by decide)) (by rw [eag])
      (hs .offerTs (by decide)) (hs .lastAckSent (by decide)) (hs .recvNext (by decide))
      (hs .recvIrs (by decide)) (hs .sendColdTs (by decide)).1 (hs .sendColdTs (by decide)).2
      (hs .now (by decide)) ks.2.2 (hk .bytes (by decide)) (hk .ts (by decide)) ks.1
  case synrecv_max =>
    exact synRecvMaxLe_of_same h (hs .state (by decide)) (hs .sendIss (by decide))
      (hs .sendMax (by decide))
  case awaited_open =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact awaitedOpen_of_same h (hs .state (by decide)) (hs .crossing (by decide)) (by rw [eag])
      (by rw [eag]) (hk .awaitedLog (by decide))
  case awaited_quiet =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact awaitedQuiet_of_same h (hs .state (by decide)) (hs .crossing (by decide)) ks.2.2
      (hx .eceOwed (by decide)) (hk .ect (by decide))
  case syn_unseen =>
    exact synUnseen_of_same h (hs .state (by decide)) (hs .sendIss (by decide))
      (hs .sendUna (by decide)) (hx .probeSeen (by decide))
  case synack_head =>
    have st : row'.state = row.state := hs .state (by decide)
    have khead : TcpLayerTopRowSynUnacked.SynAckOwedHead inc →
        TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := hk .synHead (by decide)
    dsimp only [Clause.holds] at h ⊢
    intro four ntw
    exact khead (h (by rw [← st]; exact four) (by rw [← st]; exact ntw))
  case shift_off =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact shiftOff_of_same h (hs .state (by decide)) (by rw [eag]) (by rw [eag])
  case closing_no_text =>
    have ebuf : row'.send_buffer = row.send_buffer := hs .sendBuffer (by decide)
    exact closingNoText_of_same h (hs .state (by decide)) (hs .sendUna (by decide))
      (hs .sendIss (by decide)) (by rw [ebuf])
  case synack_ack =>
    have st : row'.state = row.state := hs .state (by decide)
    have euna : row'.send.una = row.send.una := hs .sendUna (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have eow : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
    have kowed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto :=
      hk .owed (by decide)
    intro sus hu howed
    rw [euna, eiss] at hu
    rw [kowed] at howed
    rw [emax, eiss, eow]
    exact h (by rw [← st]; exact sus) hu howed
  case seat_reads =>
    have st : row'.state = row.state := hs .state (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have ered : row'.ecn.reduced_until = row.ecn.reduced_until := hx .reducedUntil (by decide)
    have ehold : row'.ecn.timer_hold = row.ecn.timer_hold := hx .ecnHold (by decide)
    have eisn : row'.isn = row.isn := hx .isn (by decide)
    have ehand : row'.retrans.first_handoff = row.retrans.first_handoff :=
      hx .firstHandoff (by decide)
    have kred : lastReductionOffset inc.agreed (entries inc.log) = none →
        lastReductionOffset inc'.agreed (entries inc'.log) = none := hk .reduction (by decide)
    intro sts hmax hisn
    rw [emax, eiss] at hmax
    rw [eisn] at hisn
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    obtain ⟨r1, r2, r3, r4, r5⟩ := h (by rw [← st]; exact sts) hmax hisn
    refine ⟨by rw [ered]; exact r1, by rw [ehand]; exact r2, by rw [ehold]; exact r3, kred r4,
      by rw [econg]; exact r5⟩
  case syn_recv_fresh =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have eisn : row'.isn = row.isn := hx .isn (by decide)
    exact synRecvFresh_of_same h (hs .state (by decide)) (by rw [econg]) (by rw [eag])
      (by rw [econg]) (hs .sendColdLoss (by decide)).2.2.2.2.2.2 (by rw [econg])
      (hs .recvColdFin (by decide)) (fun old hm hd => by
        rw [eiss, emax] at hm; rw [eisn] at hd; rw [econg, eiss]; exact old hm hd)
  case rto_armed =>
    have ertt : row'.rtt = row.rtt := hs .rtt (by decide)
    exact rtoArmed_of_same h (hs .state (by decide)) (hx .ecnHold (by decide))
      (hs .sendUna (by decide)) (hs .sendMax (by decide)) (hs .timersRetransmit (by decide))
      (by rw [ertt]) (hs .now (by decide))
  case syn_recv_lost =>
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact synRecvLost_of_same h (hs .state (by decide)) (by rw [econg]) (by rw [econg])
      (hs .sendNext (by decide)) (hs .sendIss (by decide)) (hs .sendMax (by decide))
      (hk .lost (by decide)) (by rw [ks.1])
  case fw1_syn_cong =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact fw1SynCong_of_same h (hs .state (by decide)) (hs .sendUna (by decide))
      (hs .sendIss (by decide)) (by rw [econg]) (by rw [eag]) (by rw [econg])
      (hs .sendColdLoss (by decide)).2.2.2.2.2.2 (by rw [econg]) (hs .sendNext (by decide))
      (hk .lost (by decide)) (by rw [ks.1])
  case recv_fin_state =>
    exact recvFinState_of_same h (hs .state (by decide)) (hs .recvFin (by decide))
  case fin_past_iss =>
    have st : row'.state = row.state := hs .state (by decide)
    exact finPastIss_of_same h (fun f => st ▸ f) (hs .sendFin (by decide)) (hs .sendIss (by decide))
      (hs .sendMax (by decide))
  case fast_una_le =>
    exact fastUnaLe_of_same h (hs .state (by decide)) (hs .congestion (by decide))
      (hs .sendUna (by decide))
  case cwnd_le_largest =>
    exact cwndLeLargest_of_same h (hs .state (by decide)) (hs .congestion (by decide))
  case iss_guard =>
    exact issGuard_of_same h (hs .state (by decide)) (hs .sendUna (by decide))
      (hs .sendIss (by decide)) (hx .ecnHold (by decide)) (hs .congestion (by decide))
      (hs .sendMax (by decide)) (hs .sendFin (by decide)) (hx .reducedUntil (by decide))
  case isn_due_passive =>
    exact isnDuePassive_of_same h (hs .state (by decide)) (hs .sendMax (by decide))
      (hs .sendIss (by decide)) (hx .isn (by decide)) (hs .opened (by decide))
      (hs .reopenFromTw (by decide))
  case syn_sent_timeout =>
    exact synSentTimeoutCwnd_of_same h (hs .state (by decide)) (hs .congestion (by decide))
      (hs .sendUna (by decide)) (hs .sendIss (by decide))
  case mss_pos =>
    exact mssPos_of_same h (hs .state (by decide)) (hs .congestion (by decide))
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_same h (hs .state (by decide)) (hs .agreed (by decide))
      (hs .congestion (by decide)) (hx .reducedUntil (by decide))
  case syn_recv_unheld =>
    exact synRecvUnheld_of_same h (hs .state (by decide)) (hx .ecnHold (by decide))
  case syn_timers_quiet =>
    exact synTimersQuiet_of_same h (hs .state (by decide)) (hs .timersAck (by decide))
      (hx .persist (by decide)) (hs .probesUnanswered (by decide))
  case timer_resend_cursor =>
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    exact timeoutResendCursor_of_kept h (fun f => (hs .state (by decide)) ▸ f) (by rw [econg])
      (hs .sendUna (by decide)) (hs .sendNext (by decide)) (hs .sendMax (by decide))
      (hx .resend (by decide)) (hx .timerResentEnd (by decide))
  case cwnd_floor =>
    exact cwndFloor_of_same h (hs .state (by decide)) (hs .congestion (by decide))
      (hs .sendUna (by decide)) (hs .sendIss (by decide)) (hx .probeAt (by decide))

end

/-! ## Clauses that say nothing in a state -/

/-- Clause `c` says nothing while the row is in state `s` (every statement of
it is guarded by other states). -/
def Clause.offIn : Clause → conn.State → Bool
  | .ka_off_probes, s | .ecn_off_quiet, s | .challenge_sync, s | .probe_sync, s
  | .rto_armed, s | .fin_past_iss, s | .fast_una_le, s | .cwnd_le_largest, s | .mss_pos, s
  | .fast_recover_lt_ru, s | .timer_resend_cursor, s | .cwnd_floor, s =>
    match s with | .Closed | .Listen => true | _ => false
  | .ecn_may_mark, s | .shift_off, s => match s with | .Closed | .Listen | .SynSent => true | _ => false
  | .tw_probes_zero, s | .tw_no_handoff, s => match s with | .TimeWait => false | _ => true
  | .syn_sent, s | .syn_sent_timeout, s => match s with | .SynSent => false | _ => true
  | .crossing_taken, s | .crossing_awaited, s | .unsent_wnd, s | .unsent_crossing, s
  | .awaited_syns, s | .reopened_settled, s | .awaited_fresh, s | .synrecv_max, s
  | .awaited_open, s | .awaited_quiet, s | .syn_recv_fresh, s | .syn_recv_lost, s
  | .isn_due_passive, s | .syn_recv_unheld, s =>
    match s with | .SynReceived => false | _ => true
  | .fin_ack_owed, s | .syn_unseen, s | .synack_head, s =>
    match s with | .Closed | .Listen | .TimeWait => true | _ => false
  | .closing_no_text, s => match s with | .Closing => false | _ => true
  | .synack_ack, s => match s with | .SynReceived | .FinWait1 | .Closing => false | _ => true
  | .seat_reads, s | .syn_timers_quiet, s =>
    match s with | .SynSent | .SynReceived => false | _ => true
  | .fw1_syn_cong, s => match s with | .FinWait1 | .Closing => false | _ => true
  | .recv_fin_state, s => match s with | .CloseWait | .FinWait1 => false | _ => true
  | .iss_guard, s => match s with | .SynSent | .SynReceived | .FinWait1 | .Closing => false | _ => true

/-- A clause that says nothing in the row's state holds. -/
theorem Clause.off_holds {Bf Rn : Type} (c : Clause) {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : c.offIn row.state = true) : c.holds row inc := by
  cases c <;> cases hs : row.state <;> rw [hs] at h <;> simp [Clause.offIn] at h <;>
    simp [Clause.holds, CrossingTaken, CrossingAwaited, UnsentWnd, UnsentCrossing, AwaitedSyns,
      ReopenedSettled, FinAckOwed, AwaitedFresh, SynRecvMaxLe, AwaitedOpen, AwaitedQuiet,
      TcpLayerTopRowSynUnacked.SynUnackedUnseen, ShiftOff, ClosingNoText, SynAckAckOwed,
      SynUnackedState, SeatReads, SynRecvFresh, RtoArmed, SynRecvLost, Fw1SynCong, RecvFinState,
      FinPastIss,
      FastUnaLe, CwndLeLargest, IssGuard, IsnDuePassive, SynSentTimeoutCwnd, MssPos, FastRecoverLtRu,
      SynRecvUnheld, SynTimersQuiet, TimeoutResendCursor, CwndFloor,
      HasFourTuple, hs]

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

/-- The frame theorem: a step that changes only the row parts in `changed` and
`changedX` and keeps the groups of log observers in `kept`, to a row in one of
the states `sts`, keeps every clause that reads none of them; the step proves
the touched clauses that are not vacuous in every state of `sts`. -/
theorem RowReads.frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowReads row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (changedX : List XPart) (hrowX : ∀ p, p ∉ changedX → p.Same row row')
    (kept : List RObs) (hlog : ∀ o ∈ kept, o.Kept inc inc')
    (sts : List conn.State) (hst : row'.state ∈ sts)
    (hrest : ∀ c : Clause, c.Touched changed changedX kept = true →
      sts.all c.offIn = false → c.holds row' inc') :
    RowReads row' inc' := by
  refine RowReads.ofClauses fun c => ?_
  cases ht : c.Touched changed changedX kept with
  | true =>
    cases hoff : sts.all c.offIn with
    | true => exact c.off_holds (List.all_eq_true.mp hoff _ hst)
    | false => exact hrest c ht hoff
  | false =>
    obtain ⟨hr, hx, hl⟩ := Clause.untouched ht
    exact c.frame (fun p hp => hrow p (hr p hp)) (fun p hp => hrowX p (hx p hp))
      (fun o ho => hlog o (hl o ho)) (h.clause c)

/-- The row reads of a row in one of the states `sts`, from a proof of only the
clauses not vacuous in every state of `sts`: for a step that makes a new row or
moves the row to another state, when the old row's reads carry nothing. -/
theorem RowReads.of_states {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (sts : List conn.State) (hst : row'.state ∈ sts)
    (h : ∀ c : Clause, sts.all c.offIn = false → c.holds row' inc') : RowReads row' inc' := by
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
    .recvBuffer, .recvEarly, .recvUrgent, .recvColdTs, .sendColdUrgent, .rxAckWindow, .tsRecent,
    .nagle, .ccAlgorithm, .retransLimits, .userTimeoutMs, .reportsEnabled, .tos, .hopLimit, .cubic,
    .repair, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed, .outstandingSince, .karn,
    .settingsRead]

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
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact Nat.le_refl _
    | assumption))

/-- `∀ p, p ∉ changedX → p.Same row row'` for a row whose untouched `XPart`s are
definitionally those of `row`. -/
macro "xparts_same" : tactic =>
  `(tactic| (intro p hp; cases p <;> first
    | exact False.elim (hp (by decide))
    | exact rfl
    | assumption))

/-- `∀ p, p ∉ changed → p.Same row row'` from a hypothesis stating it, or from
equations between the fields of `row'` and of `row` (rewritten by `simp only`). -/
syntax "parts_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| parts_by [$hs,*]) =>
    `(tactic| (intro p hp; cases p <;> first
      | exact False.elim (hp (by decide))
      | assumption
      | (simp only [TcpLayerTopFrame.Part.Same, and_self, Nat.le_refl, $hs,*]; done)
      | exact rfl))

/-- `∀ p, p ∉ changedX → p.Same row row'` from equations between the fields of
`row'` and of `row`. -/
syntax "xparts_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| xparts_by [$hs,*]) =>
    `(tactic| (intro p hp; cases p <;> first
      | exact False.elim (hp (by decide))
      | assumption
      | (simp only [TcpLayerTopRowReads.XPart.Same, $hs,*]; done)
      | exact rfl))

#print axioms TcpLayerTopRowReads.rowReads_iff
#print axioms TcpLayerTopRowReads.Clause.frame
#print axioms TcpLayerTopRowReads.Clause.off_holds
#print axioms TcpLayerTopRowReads.RowReads.frame
#print axioms TcpLayerTopRowReads.RowReads.of_states
#print axioms TcpLayerTopRowReads.RObs.kept_refl
#print axioms TcpLayerTopRowReads.RObs.kept_of_quietEv

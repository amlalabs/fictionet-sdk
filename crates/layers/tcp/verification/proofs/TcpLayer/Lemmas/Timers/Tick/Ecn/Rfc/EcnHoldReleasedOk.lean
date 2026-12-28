import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Rfc.Tick.EndpointTraceUntimedSnocTimerOrAdvice
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond endpointTraceUntimed_and_noPending_snoc_aux)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickEcnRfc

/-! # Phase 4 (`TcpLayerTopTimersTickEcnRfc`): the expiry an ECN timer-hold release logs

The retransmission timer is reached on a row with nothing outstanding
(`send.una = send.max`) that holds the timer for an ECN reaction
(`ecn.timer_hold = true`). `Conn::tick` (`crates/layers/tcp/src/output.rs`) stops the timer and
clears the hold. Outside TIME-WAIT the hold stands for reactions to ECE that no
expiry has answered yet (`RowMatchesInc.ecn_sync`); the release logs that expiry,
`.timerExpired now`, for the row's record. This module shows the entry is allowed:

* `ecn_release_cond`: the RFC conditions of a non-closing expiry
  (`TimerAuxCond .timerExpired`): the user timeout is not due (`idle_due` would have closed
  the row), nothing is outstanding, so R2 is not due (RFC 9293 §3.8.3, §3.10.8), and every unanswered reaction to ECE is one
  RTO old (RFC 3168 §6.1.2), since the timer was armed at least that far after it.
* `ecn_release_trace`: the connection's endpoint log with the expiry meets the
  endpoint rules and owes nothing.
* `ecn_release_ok`: the record's last log with the expiry is correct for its pair.
-/

/-- The endpoint log of a connection log extended by one entry. -/
theorem entries_extendLast {M : Type} (c : Inc M) (e : Entry M) :
    entries (extendLast c (.entry e)).log = entries c.log ++ [e] := by
  unfold extendLast Conn.log
  dsimp only
  rw [← List.append_assoc, TcpLayerTopTimersTickRfc.entries_snoc_entry]

/-- An expiry adds nothing to the protocol log. -/
theorem proto_extendLast_timer {M : Type} (c : Inc M) (t : Nat) :
    (extendLast c (.entry (.timerExpired t))).proto = c.proto := by
  unfold Conn.proto
  rw [entries_extendLast]
  exact TcpLayerTopTimersTickRfc.proj_snoc_timerExpired _ t

/-- Every entry of an endpoint log carries the time of an event of the log. -/
theorem entry_time_mem {M : Type} : ∀ (lg : List (Ev M)) (y : Entry M), y ∈ entries lg →
    ∃ ev ∈ lg, ev.time = some y.time
  | [], _, h => by cases h
  | .entry e :: rest, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨.entry y, List.mem_cons_self, rfl⟩
    · obtain ⟨ev, hev, ht⟩ := entry_time_mem rest y h
      exact ⟨ev, List.mem_cons_of_mem _ hev, ht⟩
  | .dropped .. :: rest, y, h => by
    obtain ⟨ev, hev, ht⟩ := entry_time_mem rest y h
    exact ⟨ev, List.mem_cons_of_mem _ hev, ht⟩
  | .reset t s e :: rest, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨.reset t s e, List.mem_cons_self, rfl⟩
    · obtain ⟨ev, hev, ht⟩ := entry_time_mem rest y h
      exact ⟨ev, List.mem_cons_of_mem _ hev, ht⟩
  | .rebuilt e :: rest, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨.rebuilt y, List.mem_cons_self, rfl⟩
    · obtain ⟨ev, hev, ht⟩ := entry_time_mem rest y h
      exact ⟨ev, List.mem_cons_of_mem _ hev, ht⟩

/-- The entries of a log whose events are no later than `t` are no later than `t`. -/
theorem entries_time_le {M : Type} {lg : List (Ev M)} {t : Nat}
    (h : ∀ ev ∈ lg, ∀ ta, ev.time = some ta → ta ≤ t) : ∀ y ∈ entries lg, y.time ≤ t := by
  intro y hy
  obtain ⟨ev, hev, ht⟩ := entry_time_mem lg y hy
  exact h ev hev y.time ht

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- Nothing is outstanding in the protocol log of a row with `send.una = send.max`. -/
theorem earliestOutstanding_none {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max) :
    earliestOutstanding inc.agreed inc.proto = none := by
  have huv : row.send.una.val = row.send.max.val := congrArg UScalar.val huna
  rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss (Nat.le_of_eq huv) (by
    change row.send.max.val - row.send.una.val ≤ 1073741826
    rw [huv, Nat.sub_self]
    decide)]
  simp [huv]

/-- Every fresh one-segment ECN reaction still waiting for a timer expiry
has waited its full pacing interval at this clock. -/
def EcnPacingDeadline {M : Type} (p : RtoProfile) (a : Agreed) (tr : List (Entry M))
    (now : Nat) : Prop :=
  ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
    reducedThisWindow a (tr.take i) = false →
    ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
    (∀ j, i < j → j < tr.length → ∀ e, tr[j]? = some e →
      e.ecnHoldExpiry? = none) →
    (x.t : Rat) + rtoAtReaction p a tr i ≤ (now : Rat)

/-- The reached native hold deadline covers each outstanding ECN reaction's pacing interval. -/
theorem ecn_pacing_deadline {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    EcnPacingDeadline tcpEndpointConfig.rto inc.agreed (entries inc.log) now.val := by
  intro i r m' hget hact hece hmay hred c hc hcwnd hno
  obtain ⟨_, _, _, _, _, _, _, e9, _⟩ := hrm.ecn_sync hft
  have h := (e9 hntw i r m' hget hact hece hmay hred c hc hcwnd hno).2.1
  have hr : ((row.timers.retransmit.val : Nat) : Rat) ≤ ((now.val : Nat) : Rat) := by
    exact_mod_cast hret.1
  exact (ecnDeadline_le_of_finite hret.2 h).trans hr

/-- **The RFC conditions of the expiry.** On a row outside TIME-WAIT with no segment
waiting for its timer whose retransmission timer is reached at `now`, an expiry at `now`
meets `TimerAuxCond .timerExpired`: the user timeout and R2 need a waiting segment or a probe
that has waited too long (`probes`),
and `RowMatchesInc.ecn_sync` puts every unanswered reaction to ECE at least one RTO
before the timer. -/
theorem ecn_release_cond {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (probes : TcpLayerTopTimersUserTimeout.ProbesInTime inc.agreed (entries inc.log) now.val)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
  refine ⟨TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_waiting _ _ _ noRetryPosition probes,
    fun y hy => ?_, ?_, fun put => (nomatch (probePutOff_of_no_position noRetryPosition).symm.trans put),
    .of_no_position noRetryPosition⟩
  · rw [noRetryPosition] at hy
    cases hy
  · intro i x m _ received processed echo marked fresh c congestion slow quiet
    exact ecn_pacing_deadline hrm hft hntw hret i x m received processed echo marked fresh c congestion slow
      (fun j lo hi e found => by cases e <;> exact quiet j lo hi _ found)

/-- **The endpoint log with the expiry** meets the endpoint rules and owes nothing. -/
theorem ecn_release_trace {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (probes : TcpLayerTopTimersUserTimeout.ProbesInTime inc.agreed (entries inc.log) now.val)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    {offer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened offer handedOff (inc.own.any Ev.isRebuilt))
    (ht : ∀ y ∈ entries inc.log, y.time ≤ now.val) :
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) inc.start.isReopened offer handedOff (inc.own.any Ev.isRebuilt) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
  obtain ⟨h1, h2, _⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened now.val .timerExpired htr hrm.no_pending_obl ht
      (fun h => by cases h)
      (by
        dsimp only [TimerAuxEntry.toEntry]
        rw [TcpLayerTopTimersTickRfc.proj_snoc_timerExpired]
        exact htr.valid_trace)
      (ecn_release_cond hrm hft hntw noRetryPosition probes hret) trivial
  exact ⟨h1, h2⟩

/-- **The record's last log with the expiry is correct for its pair.** -/
theorem ecn_release_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (probes : TcpLayerTopTimersUserTimeout.ProbesInTime inc.agreed (entries inc.log) now.val)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    {offer : Nat → List (Option Bool)} {handedOff : Bool}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handedOff)
    (ht : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val) :
    (extendLast inc (.entry (.timerExpired now.val))).Ok cfgOf secret 0 tcpEndpointConfig offer handedOff ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (extendLast inc (.entry (.timerExpired now.val))).log) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
  obtain ⟨net, hnet, hown, htr⟩ := hok
  obtain ⟨htr', hno'⟩ :=
    ecn_release_trace hrm hft hntw noRetryPosition probes hret htr (entries_time_le ht)
  refine ⟨⟨net, hnet, ?_, ?_⟩, ?_⟩
  · intro e he
    change e ∈ inc.own ++ [Ev.entry (Entry.timerExpired now.val)] at he
    rcases List.mem_append.1 he with he | he
    · exact hown e he
    · rw [List.mem_singleton] at he
      subst he
      trivial
  · rw [entries_extendLast]
    exact htr'.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  · rw [entries_extendLast]; exact hno'

/-- Record release of the ECN hold while the first handoff is still deferred. -/
theorem ecn_hold_released_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {inc : Inc Msg} {now : U64}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (timeOrder : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now.val)
    (deadline : EcnPacingDeadline tcpEndpointConfig.rto inc.agreed (entries inc.log) now.val) :
    let released := extendLast inc (.entry (.ecnHoldReleased now.val))
    released.Ok cfgOf secret 0 tcpEndpointConfig offer handed ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries released.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
  dsimp only
  obtain ⟨net, hnet, own, trace⟩ := hok
  refine ⟨⟨net, hnet, ?_, ?_⟩, ?_⟩
  · intro ev member
    change ev ∈ inc.own ++ [Ev.entry (Entry.ecnHoldReleased now.val)] at member
    rcases List.mem_append.mp member with old | new
    · exact own ev old
    · obtain rfl := List.mem_singleton.mp new
      trivial
  · rw [entries_extendLast]
    refine TcpProtoSpec.EndpointTraceUntimed.cookie_eq
      (TcpLayerTopDataRfcTick.endpointTraceUntimed_snoc_timerOrAdvice
        (Or.inr (Or.inr (Or.inl ⟨now.val, rfl⟩))) trace pending (entries_time_le timeOrder) ?_ nofun)
      (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
    intro t same i x m _ received processed ece mayMark reduced c recorded oneSmss noExpiry
    simp only [Entry.ecnHoldExpiry?, Option.some.injEq] at same
    subst t
    exact deadline i x m received processed ece mayMark reduced c recorded oneSmss noExpiry
  · rw [entries_extendLast]
    exact TcpLayerTopDataReclaim.noPending_snoc_nonClosed pending rfl
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)

end

#print axioms entries_extendLast
#print axioms proto_extendLast_timer
#print axioms entries_time_le
#print axioms earliestOutstanding_none
#print axioms ecn_release_cond
#print axioms ecn_release_trace
#print axioms ecn_release_ok
#print axioms ecn_hold_released_ok

end TcpLayerTopTimersTickEcnRfc

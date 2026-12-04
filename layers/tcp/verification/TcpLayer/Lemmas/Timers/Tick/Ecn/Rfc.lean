import TcpLayer.Lemmas.Data.Reclaim
import TcpLayer.Lemmas.Data.Rfc.Tick
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Timers.Rto.Rfc
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape
import TcpLayer.Lemmas.Frame.Reads
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Handshake.Tick.Trace
/-! # Phase 4 (`TcpLayerTopTimersTickEcnRfc`): the expiry an ECN timer-hold release logs

The retransmission timer is reached on a row with nothing outstanding
(`send.una = send.max`) that holds the timer for an ECN reaction
(`ecn.timer_hold = true`). `Conn::tick` (`layers/tcp/src/output.rs`) stops the timer and
clears the hold. Outside TIME-WAIT the hold stands for reactions to ECE that no
expiry has answered yet (`RowMatchesInc.ecn_sync`); the release logs that expiry,
`.timerExpired now`, for the row's record. This module shows the entry is allowed:

* `ecn_release_cond`: the RFC conditions of a non-closing expiry
  (`TimerAuxCond .timerExpired`): nothing is outstanding, so the user timeout and R2
  are not due (RFC 9293 §3.8.3, §3.10.8), and every unanswered reaction to ECE is one
  RTO old (RFC 3168 §6.1.2), since the timer was armed at least that far after it.
* `ecn_release_trace`: the connection's endpoint log with the expiry meets the
  endpoint rules and owes nothing.
* `ecn_release_ok`: the record's last log with the expiry is correct for its pair.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond endpointTraceUntimed_and_noPending_snoc_aux)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEcnRfc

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
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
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

/-- The reached native hold deadline covers each outstanding ECN reaction's
pacing interval. An empty wire flight cannot trigger the user timeout. -/
theorem ecn_release_deadlines {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false ∧
    EcnPacingDeadline tcpEndpointConfig.rto inc.agreed (entries inc.log) now.val := by
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    earliestOutstanding_none hrm hft hiss huna
  constructor
  · unfold userTimeoutExpiredAt
    rw [heo]
    cases userTimeoutNow (entries inc.log) <;> simp
  · intro i r m' hget hact hece hmay hred c hc hcwnd hno
    obtain ⟨_, _, _, _, _, _, _, e9, _⟩ := hrm.ecn_sync hft
    have h := (e9 hntw i r m' hget hact hece hmay hred c hc hcwnd
      hno).2
    have hr : ((row.timers.retransmit.val : Nat) : Rat) ≤ ((now.val : Nat) : Rat) := by
      exact_mod_cast hret.1
    exact (ecnDeadline_le_of_finite hret.2 h).trans hr

/-- A timed observation that leaves the projected send history and deferred
handoff alone also leaves retry, RTT and SACK recovery accounting alone. -/
theorem pacing_observation_keeps_retry {M : Type} {tr : List (Entry M)}
    (p : RtoProfile) (a : Agreed) (e : Entry M) (y : UInt32) (origin : DeferredSend)
    (selected : earliestRtoPosition a tr = some y)
    (stored : deferredRtoOrigin a tr = some origin) (atOrigin : origin.seq = y)
    (quiet : match e with
      | .lowerDeferred .. | .received .. | .timerExpired .. | .rtt .. | .rttCleared .. => False
      | _ => True)
    (invisible : e.event? = none) :
    let history := tr ++ [e]
    earliestRtoPosition a history = some y ∧
    deferredRtoOrigin a history = some origin ∧
    ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
    retransmissionTimeouts a history y = retransmissionTimeouts a tr y ∧
    rtoAfter p a history = rtoAfter p a tr ∧
    sackedBlocksSinceRto a history = sackedBlocksSinceRto a tr ∧
    rtoRecoveryPoint a history = rtoRecoveryPoint a tr := by
  have sameProj := TcpLayerTopHandshakeTickTrace.proj_snoc_none tr e invisible
  have sameOrigin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
    apply TcpLayerTopTimersRtoRfc.deferredOrigin_after_plain_entry
    cases e with
    | wire event => simp [Entry.event?] at invisible
    | received _ _ | lowerDeferred _ _ _ => exact (show False from quiet).elim
    | _ => exact True.intro
  have position : earliestRtoPosition a (tr ++ [e]) = some y := by
    simpa only [earliestRtoPosition, sameProj, sameOrigin] using selected
  have noTimer : ∀ t, e ≠ .timerExpired t := by
    intro t eq
    subst e
    exact quiet
  have noReceive : ∀ x m, e ≠ .received x m := by
    intro x m eq
    subst e
    exact quiet
  have noSample : ∀ t r, e ≠ .rtt t r := by
    intro t r eq
    subst e
    exact quiet
  have noClear : ∀ t, e ≠ .rttCleared t := by
    intro t eq
    subst e
    exact quiet
  refine ⟨position, sameOrigin.trans stored, ?_, ?_,
    TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral p a tr e invisible noSample noClear noTimer,
    ?_, ?_⟩
  · simp [ordinaryRtoStallSince, sameOrigin, stored, Option.filter_some, atOrigin]
  · rw [retransmissionTimeouts_snoc_other a tr y e noTimer noReceive, position]
    simp
  · rw [sackedBlocksSinceRto_snoc]
    cases e <;> first | exact False.elim quiet | rfl
  · unfold rtoRecoveryPoint
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    cases e <;> first | exact False.elim quiet | rfl

#print axioms ecn_release_deadlines
#print axioms pacing_observation_keeps_retry

private theorem ecn_release_cond_of_no_r2 {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (noR2 : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ∀ r2, (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).2 = some r2 →
      r2ReachedAtTimeout inc.agreed (entries inc.log) y now.val r2 = true →
      probesAnswered inc.agreed inc.proto = true)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
  obtain ⟨userTimeout, ece⟩ := ecn_release_deadlines hrm hft hntw hiss huna hret
  refine ⟨userTimeout, noR2, ?_⟩
  intro i x m _ received processed echo marked fresh c congestion slow quiet
  exact ece i x m received processed echo marked fresh c congestion slow
    (fun j lo hi e found => by cases e <;> exact quiet j lo hi _ found)

/-- **The RFC conditions of the expiry.** On a row outside TIME-WAIT with nothing
outstanding whose retransmission timer is reached at `now`, an expiry at `now` meets
`TimerAuxCond .timerExpired`: the user timeout and R2 need something outstanding,
and `RowMatchesInc.ecn_sync` puts every unanswered reaction to ECE at least one RTO
before the timer. -/
theorem ecn_release_cond {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
  apply ecn_release_cond_of_no_r2 hrm hft hntw hiss huna _ hret
  intro y hy
  rw [noRetryPosition] at hy
  cases hy

private theorem deferred_data_threshold {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (synAcked : (sndState inc.agreed inc.proto).synAcked = true) :
    (thresholds tcpEndpointConfig inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
      (if row.settings.r2_ms = seq.FAR then none else
        some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) := by
  unfold thresholds
  have acked : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := synAcked
  simp only [acked, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hrm.settings_sync.2.2.1]

/-- The retained handoff below R2 logs a qualifying expiry on the original
logical clock. User timeout remains tied to physical flight. -/
theorem ecn_deferred_backoff_cond {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (synAcked : (sndState inc.agreed inc.proto).synAcked = true)
    (notSyn : row.send.una ≠ row.send.iss)
    (window : row.send.window ≠ 0#u64)
    (openWindow : zeroWindowRegime inc.agreed inc.proto = false)
    (origin : deferredRtoOrigin inc.agreed (entries inc.log) =
      some ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, false, none⟩)
    (position : earliestRtoPosition inc.agreed (entries inc.log) =
      some (UInt32.ofNat row.send.una.val))
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
        U8.max)
    (beforeR2 : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit row now)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
  apply ecn_release_cond_of_no_r2 hrm hft hntw hiss huna _ hret
  intro y selected r2 limit reached
  have pos := Option.some.inj (selected.symm.trans position)
  subst y
  rw [deferred_data_threshold hrm synAcked] at limit
  by_cases far : row.settings.r2_ms = seq.FAR
  · rw [ite_eq_left far] at limit
    cases limit
  · rw [ite_eq_right far] at limit
    obtain rfl := Option.some.inj limit
    rw [TcpLayerTopTimersRtoRfc.deferred_data_r2_readback row inc.agreed (entries inc.log) now
      row.settings.r2_ms.val window openWindow origin position finite count] at reached
    have hit := of_decide_eq_true reached
    have nonFar : row.settings.r2_ms.val < seq.FAR.val := by
      have bound := row.settings.r2_ms.hBounds
      have neq : row.settings.r2_ms.val ≠ seq.FAR.val := fun eq => far (UScalar.eq_of_val_eq eq)
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at neq ⊢
      dsimp only [UScalar.max, UScalarTy.numBits] at bound
      omega
    have threshold : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
    apply (beforeR2 ?_).elim
    unfold TcpLayerTopTimersTickRtoShape.RtoR2Hit
    simp only [notSyn, decide_false, Bool.not_false, Bool.true_and,
      beq_false_of_ne window, Bool.false_eq_true, ↓reduceIte]
    exact ⟨finite, by rw [threshold]; exact hit.1, nonFar, by omega,
      fun answered => window answered.2.1⟩

#print axioms ecn_deferred_backoff_cond

/-- A retained ordinary handoff reaching native R2 justifies a timeout
close on the same counted history and original handoff clock. -/
theorem ecn_deferred_r2_close_cond {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now : U64}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (notTw : row.state ≠ .TimeWait)
    (issUna : row.send.iss.val ≤ row.send.una.val) (empty : row.send.una = row.send.max)
    (synAcked : (sndState inc.agreed inc.proto).synAcked = true)
    (notSyn : row.send.una ≠ row.send.iss)
    (window : row.send.window ≠ 0#u64)
    (openWindow : zeroWindowRegime inc.agreed inc.proto = false)
    (origin : deferredRtoOrigin inc.agreed (entries inc.log) =
      some ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, false, none⟩)
    (position : earliestRtoPosition inc.agreed (entries inc.log) =
      some (UInt32.ofNat row.send.una.val))
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
        U8.max)
    (clockOrder : row.retrans.retry_since.val ≤ now.val)
    (hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit row now)
    (due : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log)
      now.val .r2Timeout := by
  obtain ⟨userTimeout, ece⟩ := ecn_release_deadlines matched four notTw issUna empty due
  have native := hit
  unfold TcpLayerTopTimersTickRtoShape.RtoR2Hit at native
  simp only [notSyn, decide_false, Bool.not_false, Bool.true_and,
    beq_false_of_ne window, Bool.false_eq_true, ↓reduceIte] at native
  obtain ⟨finite, threshold, limit, elapsed, _⟩ := native
  have notFar : row.settings.r2_ms ≠ seq.FAR := by
    intro far
    rw [far] at limit
    exact (Nat.lt_irrefl _ limit)
  have nativeR1 : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  rw [nativeR1] at threshold
  have dueR2 := TcpLayerTopTimersRtoRfc.deferred_data_r2_readback row inc.agreed (entries inc.log) now
    row.settings.r2_ms.val window openWindow origin position finite count
  have reached : reached inc.agreed (entries inc.log ++ [.timerExpired now.val])
      (UInt32.ofNat row.send.una.val) now.val (.timeoutsAndElapsed 4 row.settings.r2_ms.val) = true :=
    dueR2.trans (decide_eq_true ⟨threshold, by omega⟩)
  have noAnswer : probesAnswered inc.agreed inc.proto = false := by
    cases answered : probesAnswered inc.agreed inc.proto
    · rfl
    · exact (window (((matched.alive_sync four).2.2.1 notTw).mpr answered).1).elim
  have afterSyn : awaitingSynAck inc.agreed inc.proto = false := by
    unfold awaitingSynAck
    simp only [synAcked, Bool.not_true, Bool.and_false]
  refine ⟨userTimeout, ⟨_, _, noAnswer, position,
    (deferred_data_threshold matched synAcked).trans (ite_eq_right notFar), reached, ?_⟩, ?_⟩
  · change awaitingSynAck inc.agreed inc.proto = true → _
    simp only [afterSyn, Bool.false_eq_true, false_implies]
  · intro i x m received processed echo marked fresh c congestion slow quiet
    exact ece i x m received processed echo marked fresh c congestion slow
      (fun j lo hi e found => by cases e <;> exact quiet j lo hi _ found)

#print axioms ecn_deferred_r2_close_cond

/-- Endpoint events from a retained open-window retry with no wire flight. -/
def deferredBackoffEntries {B E : Type} (row : conn.Conn B E) (now : U64) : List (Entry Msg) :=
  let advice := decide (3 ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount row).val)
  let report := advice && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  TcpLayerTopTimersRtoRfc.rtoBackoffEntries now.val none false advice report

theorem mem_deferredBackoffEntries {B E : Type} {row : conn.Conn B E} {now : U64}
    {e : Entry Msg} (member : e ∈ deferredBackoffEntries row now) :
    e = .timerExpired now.val ∨ e = .negativeAdvice now.val ∨
      e = .report now.val .excessiveRetransmission := by
  let advice : Bool := decide (3 ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount row).val)
  let report : Bool := advice && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  change e ∈ [.timerExpired now.val] ++ (if advice then [.negativeAdvice now.val] else []) ++
    (if report then [.report now.val .excessiveRetransmission] else []) at member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with (rfl | advised) | reported
  · exact Or.inl rfl
  · split at advised
    · exact Or.inr (Or.inl (List.mem_singleton.mp advised))
    · simp at advised
  · split at reported
    · exact Or.inr (Or.inr (List.mem_singleton.mp reported))
    · simp at reported

/-- A counted retry without wire flight leaves the congestion variables alone.
Its endpoint log contains the expiry and any advice or report newly queued by it. -/
theorem ecn_deferred_backoff_trace {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {now : U64}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (notTw : row.state ≠ .TimeWait) (window : row.send.window ≠ 0#u64)
    (position : earliestRtoPosition inc.agreed (entries inc.log) =
      some (UInt32.ofNat row.send.una.val))
    (count : (TcpLayerTopTimersTickRto.rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (cond : TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired)
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (times : ∀ e ∈ entries inc.log, e.time ≤ now.val) :
    let history := entries inc.log ++ deferredBackoffEntries row now
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed history inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed history inc.start.isReopened ∧
    TcpLayerTopTimersAuxRfc.NotInRxOrLossReaction history := by
  dsimp only [deferredBackoffEntries]
  refine TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc cfgOf secret net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened now.val none false _ _ trace pending times
    (fun impossible => by cases impossible) cond (fun _ impossible => by cases impossible) ?_
  intro report
  simp only [Bool.and_eq_true] at report
  have threshold : (thresholds tcpEndpointConfig inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val)).1 = .timeouts 3 := by
    unfold thresholds
    dsimp only
    split <;> rfl
  have timely := of_decide_eq_true report.1.1
  rw [count] at timely
  refine ⟨_, 3, position, threshold, timely.trans (Nat.min_le_left _ _), ?_⟩
  change probesAnswered inc.agreed inc.proto = false
  cases answered : probesAnswered inc.agreed inc.proto
  · rfl
  · exact (window (((matched.alive_sync four).2.2.1 notTw).mpr answered).1).elim

#print axioms ecn_deferred_backoff_trace

/-- The selected incarnation remains valid when the retained retry appends its
actual expiry, advice, and report entries. -/
theorem ecn_deferred_backoff_ok {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now : U64}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (notTw : row.state ≠ .TimeWait) (window : row.send.window ≠ 0#u64)
    (position : earliestRtoPosition inc.agreed (entries inc.log) =
      some (UInt32.ofNat row.send.una.val))
    (count : (TcpLayerTopTimersTickRto.rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (cond : ∀ net, network inc.pair = some net →
      TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired)
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (times : ∀ e ∈ inc.log, ∀ t, e.time = some t → t ≤ now.val) :
    let after := Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)
    after.Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig after.agreed (entries after.log)
      after.start.isReopened ∧ after.proto = inc.proto := by
  dsimp only
  obtain ⟨net, netEq, own, trace⟩ := valid
  obtain ⟨trace', noPending, _⟩ := ecn_deferred_backoff_trace matched four notTw window position count
    (cond net netEq) trace matched.no_pending_obl (entries_time_le times)
  have log : entries (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).log =
      entries inc.log ++ deferredBackoffEntries row now := by
    rw [appendOwn_entries]
    congr 1
    generalize deferredBackoffEntries row now = es
    induction es with
    | nil => rfl
    | cons _ _ ih => simp [entries, ih]
  refine ⟨⟨net, netEq, ?_, ?_⟩, ?_, ?_⟩
  · intro ev occurs
    change ev ∈ inc.own ++ (deferredBackoffEntries row now).map Ev.entry at occurs
    rcases List.mem_append.1 occurs with previous | inserted
    · exact own ev previous
    · obtain ⟨e, member, rfl⟩ := List.mem_map.1 inserted
      rcases mem_deferredBackoffEntries member with rfl | rfl | rfl <;> trivial
  · rw [log]
    exact trace'
  · rw [log]
    exact noPending
  · change proj (entries (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).log) =
      inc.proto
    rw [log]
    exact TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries _ _ _ _ _ _

#print axioms ecn_deferred_backoff_ok

/-- The retained retry updates the selected host record and leaves the
other records unchanged. The timer and report events stay on that record. -/
theorem host_reads_deferred_backoff {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {pre : List (Inc Msg)} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {nm : Nat} {now : U64}
    (reads : HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog l) cs)
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [inc])
    (times : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ now.val)
    (live : ended inc.proto = false)
    (valid : (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).Ok
      cfgOf secret 0 tcpEndpointConfig)
    (proto : (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).proto =
      inc.proto) :
    let es := deferredBackoffEntries row now
    HostReads cfgOf secret 0 tcpEndpointConfig
      (toHostLog (l ++ es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc (es.map Ev.entry)) := by
  dsimp only
  rw [toHostLog_append, TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
  refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
    (deferredBackoffEntries row now) times ?_ ?_ ?_ ?_ valid
  · intro e member
    rcases mem_deferredBackoffEntries member with rfl | rfl | rfl <;> rfl
  · intro e member
    rcases mem_deferredBackoffEntries member with rfl | rfl | rfl <;> trivial
  · intro t member
    rcases mem_deferredBackoffEntries member with impossible | impossible | impossible <;>
      cases impossible
  · intro endedAfter
    change ended (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).proto =
      true at endedAfter
    rw [proto, live] at endedAfter
    cases endedAfter

#print axioms host_reads_deferred_backoff

/-- **The endpoint log with the expiry** meets the endpoint rules and owes nothing. -/
theorem ecn_release_trace {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (ht : ∀ y ∈ entries inc.log, y.time ≤ now.val) :
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) inc.start.isReopened := by
  obtain ⟨h1, h2, _⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened now.val .timerExpired htr hrm.no_pending_obl ht
      (fun h => by cases h)
      (by
        dsimp only [TimerAuxEntry.toEntry]
        rw [TcpLayerTopTimersTickRfc.proj_snoc_timerExpired]
        exact htr.2.2.2.2.1)
      (ecn_release_cond hrm hft hntw hiss huna noRetryPosition hret) trivial
  exact ⟨h1, h2⟩

/-- **The record's last log with the expiry is correct for its pair.** -/
theorem ecn_release_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (ht : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val) :
    (extendLast inc (.entry (.timerExpired now.val))).Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (extendLast inc (.entry (.timerExpired now.val))).log) inc.start.isReopened := by
  obtain ⟨net, hnet, hown, htr⟩ := hok
  obtain ⟨htr', hno'⟩ :=
    ecn_release_trace hrm hft hntw hiss huna noRetryPosition hret htr (entries_time_le ht)
  refine ⟨⟨net, hnet, ?_, ?_⟩, ?_⟩
  · intro e he
    change e ∈ inc.own ++ [Ev.entry (Entry.timerExpired now.val)] at he
    rcases List.mem_append.1 he with he | he
    · exact hown e he
    · rw [List.mem_singleton] at he
      subst he
      trivial
  · rw [entries_extendLast]; exact htr'
  · rw [entries_extendLast]; exact hno'

/-- Record release of the ECN hold while the first handoff is still deferred. -/
theorem ecn_hold_released_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {inc : Inc Msg} {now : U64}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (timeOrder : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now.val)
    (deadline : EcnPacingDeadline tcpEndpointConfig.rto inc.agreed (entries inc.log) now.val) :
    let released := extendLast inc (.entry (.ecnHoldReleased now.val))
    released.Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries released.log) inc.start.isReopened := by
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
    refine TcpLayerTopDataRfcTick.endpointTraceUntimed_snoc_timerOrAdvice
      (Or.inr (Or.inr ⟨now.val, rfl⟩)) trace pending (entries_time_le timeOrder) ?_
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

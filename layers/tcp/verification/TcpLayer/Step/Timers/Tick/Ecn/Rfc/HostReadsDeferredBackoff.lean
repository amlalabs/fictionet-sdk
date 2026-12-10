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
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond endpointTraceUntimed_and_noPending_snoc_aux)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEcnRfc

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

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

#print axioms pacing_observation_keeps_retry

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
      rw [seq.FAR_val] at neq ⊢
      dsimp only [UScalar.max, UScalarTy.numBits] at bound
      omega
    have threshold : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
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
  have nativeR1 : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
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
      inc.start.isReopened (fun _ => []) false (inc.own.any Ev.isRebuilt))
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (times : ∀ e ∈ entries inc.log, e.time ≤ now.val) :
    let history := entries inc.log ++ deferredBackoffEntries row now
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed history inc.start.isReopened
      (fun _ => []) false (inc.own.any Ev.isRebuilt) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed history inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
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
      after.start.isReopened (after.own.any Ev.isRebuilt) ∧ after.proto = inc.proto := by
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
    exact trace'.cookie_eq (TcpLayerCookie.any_isRebuilt_append fun e member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl).symm
  · rw [log]
    exact (by exact_flag noPending)
  · change proj (entries (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).log) =
      inc.proto
    rw [log]
    exact TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries _ _ _ _ _ _

#print axioms ecn_deferred_backoff_ok

/-- The retained retry updates the selected host record and leaves the
other records unchanged. The timer and report events stay on that record.
The extended log meets the connection's rules under the host readings of
`inc` before the tick (`valid`). -/
theorem host_reads_deferred_backoff {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {pre : List (Inc Msg)} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {nm : Nat} {now : U64}
    (reads : HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [inc])
    (times : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ now.val)
    (live : ended inc.proto = false)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (valid : (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).Ok
      cfgOf secret 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc))
    (proto : (Inc.appendOwn inc ((deferredBackoffEntries row now).map Ev.entry)).proto =
      inc.proto) :
    let es := deferredBackoffEntries row now
    HostReads cfgOf secret 0 tcpEndpointConfig
      (toHostLog (l ++ es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc (es.map Ev.entry)) cookies := by
  dsimp only
  rw [toHostLog_append, TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
  refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
    (deferredBackoffEntries row now) times ?_ ?_ ?_ ?_ complete ?_ valid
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
  · intro u member
    rcases mem_deferredBackoffEntries member with impossible | impossible | impossible <;>
      cases impossible

#print axioms host_reads_deferred_backoff

end
end TcpLayerTopTimersTickEcnRfc

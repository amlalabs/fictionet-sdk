import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.TimeoutCount
import TcpLayer.Lemmas.Timers.Tick.Row.ExpiryAfterSend
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.WaitsAgree
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # The recovery facts of a row say which segment it waits for (`WaitsAgree`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickDeferredReceipt

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowRecovery

variable {Bf Rn Secret : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}

/-- The log is in the zero-window regime just when the row counts its wait from a probe. -/
private theorem zeroWindowRegime_iff (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (issUna : row.send.iss.val ≤ row.send.una.val)
    (unaMax : row.send.una.val ≤ row.send.max.val)
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff cookie) :
    zeroWindowRegime inc.agreed (proj (entries inc.log)) = true ↔
      row.send.window = 0#u64 ∧ row.send.iss.val < row.send.una.val := by
  by_cases syn : row.send.una = row.send.iss
  · have unacked : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
      rcases unaMax.lt_or_eq with sent | all
      · exact (matched.synAcked_false_iff four issUna sent).mpr syn
      · exact (synAcked_false_iff_una_eq_iss matched four issUna (UScalar.eq_of_val_eq all) trace).mpr syn
    simp [zeroWindowRegime, unacked, syn]
  · have acked : row.send.iss.val < row.send.una.val :=
      issUna.lt_of_ne fun same => syn (UScalar.eq_of_val_eq same.symm)
    exact (zeroWindowRegime_iff_window_zero matched four open_ issUna unaMax syn).trans (and_iff_left acked).symm

theorem RowRecovery.waits {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {matches_ : Prop} (recovery : RowRecovery row inc) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws matches_ row)
    (finPast : TcpLayerTopRowReads.FinPastIss row)
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff cookie) :
    TcpLayerTopTimersTickRow.WaitsAgree row inc := by
  have issUna := wf.iss_le_una
  have unaMax := wf.una_le_next.trans wf.next_le_max
  have empty := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna unaMax (span_of_room wf.send_room)
  have handoff := (recovery.deferred_origin four).non_live_no_handoff
  have still : ¬ TcpLayerTopTimersTickRow.SegmentWaits row →
      earliestRtoPosition inc.agreed (entries inc.log) = none := by
    intro idle
    obtain ⟨sent, held⟩ := not_or.mp idle
    have quiet : row.retrans.first_handoff = .None := by
      cases handoff : row.retrans.first_handoff with
      | None => rfl
      | Deferred => exact absurd handoff held
    rw [ite_eq_right sent] at empty
    unfold earliestRtoPosition
    rw [(recovery.handoff_sync four (UScalar.eq_of_val_eq (by omega))).2 quiet,
      show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from empty]
    rfl
  have outside : TcpLayerTopTimersTickRow.SegmentWaits row → row.state ≠ .TimeWait := fun waiting closing => by
    rcases waiting with sent | put
    · exact sent.ne (congrArg UScalar.val (matched.tw_una_max closing))
    · exact nomatch (handoff (.inr (.inr closing))).symm.trans put
  constructor
  · intro waiting
    have shut := zeroWindowRegime_iff matched four (outside waiting) issUna unaMax trace
    by_cases sent : row.send.una.val < row.send.max.val
    · obtain ⟨position, since, count⟩ := recovery.retrans_origin_sync four sent
      have probe := (matched.retrans_sync four sent).2.1
      refine ⟨position, ?_, count⟩
      unfold rtoStallSince TcpEffect.undeliveredSince
      grind
    · have all : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
      have put := waiting.resolve_left sent
      obtain ⟨o, origin, seq, time, position, count⟩ := (recovery.handoff_sync four all).1 put
      have probe := (recovery.deferred_origin four).idle_probe_sync four all put o origin
      refine ⟨position, ?_, count⟩
      unfold TcpEffect.undeliveredSince
      by_cases closed : row.send.window = 0#u64 ∧ row.send.iss.val < row.send.una.val
      · have acked : row.send.una ≠ row.send.iss := fun same => closed.2.ne (congrArg UScalar.val same.symm)
        have none_ : (probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 = none := by
          rw [ite_eq_right sent] at empty
          rw [← (matched.snd_sync four (closed.2.trans_le unaMax)).2.1]
          exact congrArg Prod.snd (probeTransmissions_zero_of_earliest_none _ trace.events_ok empty)
        rw [ite_eq_left ⟨acked, closed.1⟩] at probe
        rw [rtoStallSince, ite_eq_left (shut.mpr closed), rtoProbeSince, origin]
        simp only [Option.filter_some, seq, beq_self_eq_true, ↓reduceIte, Option.bind_some, none_]
        grind
      · left
        rw [rtoStallSince, ite_eq_right (closed ∘ shut.mp), ite_eq_right closed]
        simp [ordinaryRtoStallSince, origin, seq, time]
  · exact still
  · intro open_
    by_cases sent : row.send.una.val < row.send.max.val
    · rw [ite_eq_left sent] at empty
      rw [TcpLayerTopTimersUserTimeout.windowWaits_false_of_outstanding empty,
        TcpEffect.probing_of_max_ne fun same => sent.ne (congrArg UScalar.val same).symm]
    cases probing : TcpEffect.probing row with
    | true =>
      exact TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four open_ ⟨wf.una_le_next, wf.next_le_max⟩ probing
        (TcpEffect.fin_not_sent_of_probing probing (fun at' sent => (finPast four at' sent).2)
          (fun at' sent => (wf.fin_sent at' sent).2) wf.una_le_next)
    | false =>
      have next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := wf.una_le_next
      have max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := wf.next_le_max
      have flat : row.incarnation.send.max.val ≤ row.incarnation.send.una.val := Nat.le_of_not_lt sent
      exact TcpLayerTopTimersTickRow.windowWaits_false_of_not_probing matched four open_ issUna
        (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega)) probing
  · intro armed now times due
    refine ⟨TcpLayerTopTimersTickRow.expiryAfterSend_of_row matched four issUna unaMax (span_of_room wf.send_room)
      armed due, fun y since _ open_ first began => ?_⟩
    have waited : TcpLayerTopTimersTickRow.SegmentWaits row := by
      by_contra quiet
      exact nomatch first.symm.trans (still quiet)
    obtain ⟨position, start, -⟩ := if sent : row.send.una.val < row.send.max.val
      then recovery.retrans_origin_sync four sent
      else recovery.retryDeferred four (UScalar.eq_of_val_eq (by omega)) (waited.resolve_left sent)
    obtain rfl := Option.some.inj (first.symm.trans position)
    rw [rtoStallSince, ite_eq_right (by simp [open_]), start] at began
    obtain rfl := Option.some.inj began
    exact (recovery.timer_start.whole ⟨four, outside waited⟩ waited).takesTime armed due
      (TcpLayerTopTimersRtoRfc.ordinary_rto_time_le times start)

end TcpLayerTopRowRecovery

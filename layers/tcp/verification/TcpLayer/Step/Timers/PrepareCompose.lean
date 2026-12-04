import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Data.User
/-! # Phase 4 (`TcpLayerTopTimersPrepareCompose`): native offer witnesses

Two native facts about the offer of a row:

* `send_written_urgent_zero_inactive`: `SEND` of `0` bytes with `urgent = true` on a
  fresh `SynSent` row (`isn = .Due`, `send_buffer.len = 0`) leaves
  `send_cold.urgent_active = false`.
* `check_retrans_r1_r2_denies_over_r2`: once R2 has elapsed past R1,
  `check_retrans_r1_r2` denies the retransmission and sets `resend := No`.

The offer itself is composed over `TcpTopInvPlus` in
`TcpLayerTopRowsInvPlusPrepare`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowsInvPlus RecordsInv)
open TcpLayerStepClock (effNow)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickDeferredReceipt offer_due_records)
open TcpLayerTopTimersRowEmit (RowEmitInputs timer_row_emit)
open TcpLayerTopTimersRowDeferred (timerRowDeferred_live)
open TcpLayerTopTimersColdReset (timerResetColdFallback_live)
open TcpLayerTopTimersProgressWrap (prepare_owed_reset_step prepare_records_of_offers_at_prior)
open TcpLayerTopTimersBurstHost (prepare_some_spec prepare_row_payload_bound)
open TcpLayerTopTimersFinished (prepare_none_continuations)
open TcpLayerTopAssembly (Phase4Timers)
open TcpLayerTopPhases (PrepareStep phase_four_timers)
open TcpLayerScoreboard (ok_inj ok_of_spec)
open TcpLayerTopDataRing (ring_room_spec)
open TcpLayerTopDataUser (user_send_refusal_spec user_send_past_limit_spec max64_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersPrepareCompose

section NativeAuditWitnesses

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Calling `SEND` of `0` bytes with `urgent = true` on a fresh `SynSent` row
(`send_buffer.len = 0#usize`, `isn = .Due`, `send.max = send.iss`) succeeds
and leaves `send_cold.urgent_active = false`. -/
theorem send_written_urgent_zero_inactive_frame
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (hRing : RingWf lwB row.send_buffer)
    (hEmpty : row.send_buffer.len = 0#usize)
    (hFin : row.incarnation.send.fin = .None)
    (hSynSent : row.state = .SynSent)
    (hLim : row.incarnation.send.una.val + (lwB.view row.send_buffer.storage).length + 4 +
      seq.CYCLE.val < seq.LIMIT.val) :
    ∃ row', user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row') ∧
      row'.incarnation.isn = row.incarnation.isn ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.send_cold.urgent_active = false ∧
      row'.send_buffer.len = 0#usize ∧ row'.incarnation.ecn = row.incarnation.ecn := by
  obtain ⟨o, href, hnone, _⟩ := user_send_refusal_spec row
  have href0 : user.Conn.send_refusal row = ok none := by
    rw [hnone.mpr ⟨hFin, Or.inl hSynSent⟩] at href
    exact href
  obtain ⟨rm, hrm, _⟩ := ring_room_spec lwB row.send_buffer hRing
  have hnotgt : ¬ (0#usize > rm) := by
    change ¬ rm.val < (0#usize).val
    have h0 : (0#usize).val = 0 := rfl
    omega
  have hcom : ring.Ring.commit bR bM row.send_buffer 0#usize =
      ok { row.send_buffer with len := 0#usize } := by
    unfold ring.Ring.commit
    rw [lwB.as_ref, bind_ok]
    dsimp only
    have hsub : Slice.len (lwB.view row.send_buffer.storage) - row.send_buffer.len =
        ok (Slice.len (lwB.view row.send_buffer.storage)) := by
      rw [hEmpty]
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len (lwB.view row.send_buffer.storage))
        (y := 0#usize) (Nat.zero_le _))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h0 : (0#usize).val = 0 := rfl
      omega
    rw [hsub, bind_ok]
    have hadd : row.send_buffer.len + 0#usize = ok 0#usize := by
      rw [hEmpty]
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h0 : (0#usize).val = 0 := rfl
      omega
    by_cases hc : (0#usize : Usize) < Slice.len (lwB.view row.send_buffer.storage)
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hadd, bind_ok]
    · simp only [hc, ↓reduceIte, bind_ok]
      have hlen0 : Slice.len (lwB.view row.send_buffer.storage) = 0#usize := by
        apply UScalar.eq_of_val_eq
        change ¬ (0#usize).val < (Slice.len (lwB.view row.send_buffer.storage)).val at hc
        have h0 : (0#usize).val = 0 := rfl
        omega
      rw [hlen0, hadd, bind_ok]
  obtain ⟨ts, hts, _⟩ := max64_spec row.incarnation.send.una
    (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)
  let cand : conn.Conn B E :=
    { row with
      incarnation :=
        { row.incarnation with
          send_cold :=
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add ts (UScalar.cast .U64 0#usize),
              urgent_active := (0#usize > 0#usize) } },
      owes := true,
      send_buffer := { row.send_buffer with len := 0#usize } }
  obtain ⟨row', hmask, hrow'eq, _⟩ :=
    TcpLayerTopDataUser.refresh_cold_mask_spec bR bM eR eM cand
  refine ⟨row', ?_, by rw [hrow'eq], by rw [hrow'eq]; exact hSynSent, by rw [hrow'eq],
    ?_, by rw [hrow'eq], by rw [hrow'eq]⟩
  · unfold user.Conn.send_written_urgent
    rw [href0, bind_ok]
    dsimp only
    obtain ⟨pl, hpl, hplv⟩ := user_send_past_limit_spec eR eM lwB row
    rw [hplv.mpr hLim] at hpl
    rw [hpl, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrm, bind_ok]
    simp only [hnotgt, ↓reduceIte, hcom, bind_ok, lift, hts]
    rw [hmask, bind_ok]
  · rw [hrow'eq]
    exact decide_eq_false (Nat.lt_irrefl _)

/-- A zero-byte urgent send leaves the SYN-SENT urgent flag clear. -/
theorem send_written_urgent_zero_inactive
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (hRing : RingWf lwB row.send_buffer)
    (hEmpty : row.send_buffer.len = 0#usize)
    (hFin : row.incarnation.send.fin = .None)
    (hSynSent : row.state = .SynSent)
    (hLim : row.incarnation.send.una.val + (lwB.view row.send_buffer.storage).length + 4 +
      seq.CYCLE.val < seq.LIMIT.val) :
    ∃ row', user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row') ∧
      row'.incarnation.isn = row.incarnation.isn ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.send_cold.urgent_active = false := by
  obtain ⟨row', run, isn, state, send, urgent, _, _⟩ :=
    send_written_urgent_zero_inactive_frame bR bM eR eM lwB row hRing hEmpty hFin hSynSent hLim
  exact ⟨row', run, isn, state, send, urgent⟩

/-- Native witness for the denied-retransmission branch: any row whose R1 threshold has been
exceeded and whose R2 duration has elapsed (`r2 ≤ now - since`) makes
`arrive.Conn.check_retrans_r1_r2` return `false`, letting `plan_row` clear
`owes := false` (and `persist := seq.FAR`) with `send.next = send.iss`
or `seq.FAR > clk + max 1000 rto`. -/
theorem check_retrans_r1_r2_denies_over_r2
    (row : conn.Conn B E) (now : U64)
    (notZwpAns : ¬ (row.incarnation.send.una ≠ row.incarnation.send.iss ∧
      row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes))
    (sinceFin : (if (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
        (row.incarnation.send.window == 0#u64)) = true
      then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since) ≠ seq.FAR)
    (r2Fin : (if decide (row.incarnation.send.una = row.incarnation.send.iss) = true
      then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms).val < seq.FAR.val)
    (r2Due : (if decide (row.incarnation.send.una = row.incarnation.send.iss) = true
      then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms).val ≤
      now.val - (if (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
          (row.incarnation.send.window == 0#u64)) = true
        then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since).val)
    (overR1 : conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val) :
    arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now =
      ok (false, { row with incarnation.resend := conn.Resend.No }) := by
  obtain ⟨allow, row', hrun, hfalse, htrue⟩ :=
    TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec bR bM eR eM row now
  cases allow with
  | false =>
    obtain ⟨_, rfl⟩ := hfalse rfl
    exact hrun
  | true =>
    exfalso
    exact (htrue rfl).2 ⟨notZwpAns, fun z => sinceFin z.2, r2Fin, r2Due, overR1⟩

end NativeAuditWitnesses

#print axioms send_written_urgent_zero_inactive
#print axioms check_retrans_r1_r2_denies_over_r2

end TcpLayerTopTimersPrepareCompose

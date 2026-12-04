import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.Quiet
import TcpLayer.Lemmas.Timers.AuxRfc
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log
import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Row.Sack.First
/-! # Phase 4 (`TcpLayerTopTimersIdleRestart`): idle-restart (`PLAN_AGAIN`) receipt & audit

Discharges `TcpLayerTopTimersOfferRow.IdleRestartReceipt` (and the `RowsInvPlus` counterpart
`idleRestartReceipt_plus`) on the two-pass `PLAN_AGAIN` branch where `output.Conn.plan`
plans a data-bearing segment (`plan.text > 0`) and `output.Conn.restart_after_idle`
shrinks `cwnd` to `initialWindow mss`.

## What is proved

1. **Planner phase (`plan_text_pos_open_state`)**: `output.Conn.plan ... row = ok (.Segment plan)`
   with `plan.text > 0#u64` implies `HasFourTuple row.state`, `row.state ≠ .TimeWait`,
   `row.state ≠ .SynSent`, and `row.state ≠ .SynReceived`; with `RowReads.closing_no_text`,
   `established_of_open_state` gives `established inc.agreed inc.proto = true`.
2. **The restart record**: the step appends `.idleRestart s.clock.val cv`, the restart after idle
   in its own right (RFC 5681 section 4.1). `IdleRestartStepOk` holds from the native run:
   `restart_after_idle` returns `true` only for a strict drop, which both `congestion::idle_restart`
   and `cubic_idle_restart` make only when `sub0 now last_send > rto_ms` (`restart_after_idle_gap`);
   cwnd is `min (initialWindow mss) cwnd`, ssthresh and SMSS are kept (`restart_after_idle_full_frame`);
   the log's last text send is at or before `last_send` (`RowRecovery.last_send_sync`) and the
   spec's RTO is at most the native one (`RowMatchesInc.rto_sync`). The record answers no
   trigger (`Entry.isCongestion` is false on it), so a pending trigger before it is untouched.
3. **State/frame/host/invariant closure**:
   - `ValidTraceUntimed`, `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `Inc.Ok`
     when appending the record.
   - `HostReads` via `hostReads_append_tick_reopens`.
   - `RowMatchesInc` via `TcpLayerTopFrame.rowMatchesInc_frame` (`changed := [.congestion, .cubic]`),
     preserving `rowAvoidanceHistory` (`avoidance_sum_snoc_zero`) and `rowRepairHistory` (a restart
     after a repair ends its claim, as a loss or a timeout does).
   - `SlotInv`, `TcpTopRel`, `RowsInv`, `NotBeforeInv`, `DueInv`, `At`, `OnTime`
     (via `rel_of_slot_update_log` and `onTime_backoff_of_step`), plus `RecordsInv` / `RowsInvPlus`
     (via `recordsInv_after`, discharging `smssCap` unconditionally from `RowPathCong.smss_le_smssCap`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

/-! ## 1. Planner `plan.text > 0` implies established non-TimeWait state -/

section PlannerState

private theorem plan_text_zero_of_plan_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (o : Option output.Plan) (plan : output.Plan)
    (hack : output.Conn.plan_ack bR bM eR eM row = ok o)
    (hseg : output.segment_or_nothing o = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  unfold output.Conn.plan_ack at hack
  obtain ⟨b, _, hack⟩ := bind_ok_inv hack
  split at hack
  · obtain rfl := ok_inj hack
    unfold output.segment_or_nothing at hseg
    have heq := output.Planned.Segment.inj (ok_inj hseg)
    rw [← heq]
  · obtain rfl := ok_inj hack
    unfold output.segment_or_nothing at hseg
    cases ok_inj hseg

private theorem plan_text_zero_of_plan_syn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (flags : U8) (o : Option output.Plan) (plan : output.Plan)
    (hsyn : output.Conn.plan_syn bR bM eR eM row flags = ok o)
    (hseg : output.segment_or_nothing o = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  unfold output.Conn.plan_syn at hsyn
  split at hsyn
  · obtain rfl := ok_inj hsyn
    unfold output.segment_or_nothing at hseg
    have heq := output.Planned.Segment.inj (ok_inj hseg)
    rw [← heq]
  · exact plan_text_zero_of_plan_ack bR bM eR eM row o plan hsyn hseg

theorem plan_text_pos_open_state {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (hpos : plan.text > 0#u64) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧
      row.state ≠ .SynSent ∧ row.state ≠ .SynReceived := by
  have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple bR bM eR eM row plan hp
  refine ⟨four, ?_, ?_, ?_⟩
  · intro htw
    have htw' : row.incarnation.state = .TimeWait := htw
    have hrun := hp
    rw [output.Conn.plan, htw'] at hrun
    dsimp only at hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    have htxt := plan_text_zero_of_plan_ack bR bM eR eM row o plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)
  · intro hss
    have hss' : row.incarnation.state = .SynSent := hss
    have hrun := hp
    rw [output.Conn.plan, hss'] at hrun
    dsimp only at hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    have htxt := plan_text_zero_of_plan_syn bR bM eR eM row arrive.SYN o plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)
  · intro hsr
    have hsr' : row.incarnation.state = .SynReceived := hsr
    have hrun := hp
    rw [output.Conn.plan, hsr'] at hrun
    dsimp only at hrun
    unfold output.Conn.plan_syn_received at hrun
    split at hrun
    · obtain ⟨flags, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
      have htxt := plan_text_zero_of_plan_syn bR bM eR eM row flags o plan ho hseg
      rw [htxt] at hpos
      exact absurd hpos (by decide)
    · obtain ⟨⟨f, b⟩, _, hrun⟩ := bind_ok_inv hrun
      cases b with
      | true =>
        simp only [↓reduceIte] at hrun
        split at hrun
        · obtain ⟨flags, _, hrun⟩ := bind_ok_inv hrun
          have heq := output.Planned.Segment.inj (ok_inj hrun)
          have htxt : plan.text = 0#u64 := by rw [← heq]
          rw [htxt] at hpos
          exact absurd hpos (by decide)
        · obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
          have htxt := plan_text_zero_of_plan_ack bR bM eR eM _ o plan ho hseg
          rw [htxt] at hpos
          exact absurd hpos (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
        have htxt := plan_text_zero_of_plan_ack bR bM eR eM _ o plan ho hseg
        rw [htxt] at hpos
        exact absurd hpos (by decide)

private theorem seq_sub0_zero_left (y : U64) :
    seq.sub0 0#u64 y = ok 0#u64 := by
  obtain ⟨r, hr, hrv⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec 0#u64 y
  have hzero : r.val = 0 := by rw [hrv]; change 0 - y.val = 0; omega
  rw [hr]; exact congrArg ok (UScalar.eq_of_val_eq hzero)

private theorem seq_min64_zero_left (y : U64) :
    seq.min64 0#u64 y = ok 0#u64 := by
  obtain ⟨r, hr, hrv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec 0#u64 y
  have hzero : r.val = 0 := by rw [hrv]; change min 0 y.val = 0; omega
  rw [hr]; exact congrArg ok (UScalar.eq_of_val_eq hzero)

private theorem seq_min64_zero_right (x : U64) :
    seq.min64 x 0#u64 = ok 0#u64 := by
  obtain ⟨r, hr, hrv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec x 0#u64
  have hzero : r.val = 0 := by rw [hrv]; change min x.val 0 = 0; omega
  rw [hr]; exact congrArg ok (UScalar.eq_of_val_eq hzero)

private theorem plan_new_text_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (hrun : output.Conn.plan_new_text bR bM eR eM row 0#u64 0#u64 = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  unfold output.Conn.plan_new_text at hrun
  obtain ⟨fin, _, hrun⟩ := bind_ok_inv hrun
  have hf0 : decide (0#u64 > 0#u64) = false := by decide
  simp only [hf0, Bool.false_or, lift, bind_ok] at hrun
  split at hrun
  · split at hrun
    · obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      have heq := output.Planned.Segment.inj (ok_inj hrun)
      rw [← heq]
    · obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      have heq := output.Planned.Segment.inj (ok_inj hrun)
      rw [← heq]
  · obtain ⟨b, _, hrun⟩ := bind_ok_inv hrun
    simp only [hf0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨b1, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      have heq := output.Planned.Segment.inj (ok_inj hrun)
      rw [← heq]
    · obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none =>
        simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at hrun
        cases ok_inj hrun
      | some p =>
        have heq := output.Planned.Segment.inj (ok_inj hrun)
        rw [← heq]
        exact plan_text_zero_of_plan_ack bR bM eR eM row (some p) p ho rfl

private theorem plan_new_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (hempty : row.send_buffer.len = 0#usize)
    (hrun : output.Conn.plan_new bR bM eR eM row = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have hcast : UScalar.cast .U64 row.send_buffer.len = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hempty]; rfl)
  have hunsent : conn.Conn.unsent bR bM eR eM row = ok 0#u64 := by
    unfold conn.Conn.unsent
    obtain ⟨sent0, hsent0, _⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec
      row.incarnation.send.next row.incarnation.send.una
    rw [hsent0, bind_ok, hcast]
    simp only [lift, bind_ok]
    exact seq_sub0_zero_left sent0
  unfold output.Conn.plan_new at hrun
  rw [hunsent, bind_ok] at hrun
  have hf0 : decide (0#u64 > 0#u64) = false := by decide
  have hnew_tx_empty : ∀ (r0 : conn.Conn B E) (counted : Bool),
      output.Conn.plan_new_tx bR bM eR eM r0 0#u64 counted = ok (.Segment plan) →
      plan.text = 0#u64 := by
    intro r0 counted htx
    unfold output.Conn.plan_new_tx at htx
    split at htx
    · rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      simp only [hf0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
      obtain ⟨b, _, htx⟩ := bind_ok_inv htx
      split at htx
      · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
        have heq := output.Planned.Segment.inj (ok_inj htx)
        rw [← heq]
      · obtain ⟨b2, _, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
          have heq := output.Planned.Segment.inj (ok_inj htx)
          rw [← heq]
        · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
          cases o with
          | none =>
            simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at htx
            cases ok_inj htx
          | some p =>
            have heq := output.Planned.Segment.inj (ok_inj htx)
            rw [← heq]
            exact plan_text_zero_of_plan_ack bR bM eR eM r0 (some p) p ho rfl
    · obtain ⟨mss, _, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, _, htx⟩ := bind_ok_inv htx
      obtain ⟨⟨r, in_fast⟩, _, htx⟩ := bind_ok_inv htx
      obtain ⟨b, _, htx⟩ := bind_ok_inv htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      split at htx
      · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
        obtain ⟨⟨s, r1, text⟩, htr, htx⟩ := bind_ok_inv htx
        obtain ⟨_, htr2⟩ := Prod.mk.inj (ok_inj htr)
        obtain ⟨_, rfl⟩ := Prod.mk.inj htr2
        obtain ⟨fin, _, htx⟩ := bind_ok_inv htx
        simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_or, lift, bind_ok] at htx
        split at htx
        · split at htx
          · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
            split at htx <;> (have heq := output.Planned.Segment.inj (ok_inj htx); rw [← heq])
          · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
            split at htx <;> (have heq := output.Planned.Segment.inj (ok_inj htx); rw [← heq])
        · obtain ⟨b1, _, htx⟩ := bind_ok_inv htx
          simp only [hf0, show ¬(0#u64 > 0#u64) by decide, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
          obtain ⟨b2, _, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
            have heq := output.Planned.Segment.inj (ok_inj htx)
            rw [← heq]
          · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
            cases o with
            | none =>
              simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at htx
              cases ok_inj htx
            | some p =>
              have heq := output.Planned.Segment.inj (ok_inj htx)
              rw [← heq]
              exact plan_text_zero_of_plan_ack bR bM eR eM _ (some p) p ho rfl
      · obtain ⟨b1, _, htx⟩ := bind_ok_inv htx
        simp only [hf0, show ¬(0#u64 > 0#u64) by decide, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
        obtain ⟨b2, _, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
          have heq := output.Planned.Segment.inj (ok_inj htx)
          rw [← heq]
        · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
          cases o with
          | none =>
            simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at htx
            cases ok_inj htx
          | some p =>
            have heq := output.Planned.Segment.inj (ok_inj htx)
            rw [← heq]
            exact plan_text_zero_of_plan_ack bR bM eR eM _ (some p) p ho rfl
  have hnew_cold_empty : ∀ (r0 : conn.Conn B E),
      output.Conn.plan_new_cold bR bM eR eM r0 0#u64 = ok (.Segment plan) →
      plan.text = 0#u64 := by
    intro r0 hcold
    unfold output.Conn.plan_new_cold at hcold
    obtain ⟨olt, holt, hcold⟩ := bind_ok_inv hcold
    have holt_none : olt = none := by
      unfold output.Conn.plan_limited_transmit at holt
      obtain ⟨fl, _, holt⟩ := bind_ok_inv holt
      split at holt
      · exact (ok_inj holt).symm
      · obtain ⟨i, _, holt⟩ := bind_ok_inv holt
        obtain ⟨i1, hi1, holt⟩ := bind_ok_inv holt
        rw [seq_min64_zero_left] at hi1
        obtain rfl := ok_inj hi1
        obtain ⟨i2, _, holt⟩ := bind_ok_inv holt
        obtain ⟨text, htxt, holt⟩ := bind_ok_inv holt
        rw [seq_min64_zero_left] at htxt
        obtain rfl := ok_inj htxt
        obtain ⟨lim, _, holt⟩ := bind_ok_inv holt
        obtain ⟨i5, _, holt⟩ := bind_ok_inv holt
        obtain ⟨limit, _, holt⟩ := bind_ok_inv holt
        obtain ⟨i6, _, holt⟩ := bind_ok_inv holt
        have h0eq : decide (0#u64 = 0#u64) = true := by decide
        simp only [h0eq, Bool.true_or, ↓reduceIte] at holt
        exact (ok_inj holt).symm
    subst holt_none
    obtain ⟨i, _, hcold⟩ := bind_ok_inv hcold
    split at hcold
    · unfold output.Conn.plan_new_initial at hcold
      obtain ⟨j, _, hcold⟩ := bind_ok_inv hcold
      split at hcold
      · exact hnew_tx_empty r0 true hcold
      · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hcold
        exact plan_new_text_zero_of_empty bR bM eR eM _ plan hcold
    · exact hnew_tx_empty r0 false hcold
  simp only [↓reduceIte] at hrun
  obtain ⟨⟨f, b⟩, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨⟨ka, b1⟩, _, hrun⟩ := bind_ok_inv hrun
  cases b <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and,
    Bool.false_and, Bool.not_true, Bool.not_false, decide_true, decide_false] at hrun
  · obtain ⟨i, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i1, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i2, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · exact hnew_cold_empty _ hrun
    · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrun
      exact plan_new_text_zero_of_empty bR bM eR eM _ plan hrun
  · obtain ⟨i, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i1, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i2, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · exact hnew_cold_empty _ hrun
    · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrun
      exact plan_new_text_zero_of_empty bR bM eR eM _ plan hrun
  · obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    exact plan_text_zero_of_plan_ack bR bM eR eM _ o plan ho hseg
  · obtain ⟨i, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i1, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i2, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · exact hnew_cold_empty _ hrun
    · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrun
      exact plan_new_text_zero_of_empty bR bM eR eM _ plan hrun

private theorem plan_open_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (hempty : row.send_buffer.len = 0#usize)
    (hrun : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have hcast : UScalar.cast .U64 row.send_buffer.len = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hempty]; rfl)
  unfold output.Conn.plan_open at hrun
  split at hrun
  · obtain ⟨flags, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    exact plan_text_zero_of_plan_syn bR bM eR eM row flags o plan ho hseg
  · obtain ⟨⟨r, b⟩, _, hrun⟩ := bind_ok_inv hrun
    let source : conn.Conn B E := { row with incarnation.resend := r }
    cases b with
    | true =>
      simp only [↓reduceIte] at hrun
      exact plan_new_zero_of_empty bR bM eR eM source plan hempty hrun
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      unfold output.Conn.plan_owed at hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => exact plan_new_zero_of_empty bR bM eR eM source plan hempty hrun
      | some p =>
        dsimp only at hrun
        obtain ⟨b0, _, hrun⟩ := bind_ok_inv hrun
        split at hrun
        · obtain ⟨o1, ho1, hrun⟩ := bind_ok_inv hrun
          cases o1 with
          | none => simp only [ok.injEq, reduceCtorEq] at hrun
          | some a =>
            have heq := output.Planned.Segment.inj (ok_inj hrun)
            rw [← heq]
            exact plan_text_zero_of_plan_ack bR bM eR eM _ (some a) a ho1 rfl
        · have heq := output.Planned.Segment.inj (ok_inj hrun)
          rw [← heq]
          unfold output.Conn.plan_resend at ho
          obtain ⟨⟨rr, br⟩, _, ho⟩ := bind_ok_inv ho
          cases br with
          | true =>
            simp only [↓reduceIte] at ho
            unfold output.Conn.plan_lost at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, _, ho⟩ := bind_ok_inv ho
            simp only [uncurry_apply_pair] at ho
            split at ho
            · cases ok_inj ho
            · simp only [lift, bind_ok, hcast] at ho
              obtain ⟨i1, _, ho⟩ := bind_ok_inv ho
              obtain ⟨held, hheld, ho⟩ := bind_ok_inv ho
              rw [seq_sub0_zero_left] at hheld
              obtain rfl := ok_inj hheld
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨i3, _, ho⟩ := bind_ok_inv ho
              obtain ⟨i4, hi4, ho⟩ := bind_ok_inv ho
              rw [seq_min64_zero_right] at hi4
              obtain rfl := ok_inj hi4
              obtain ⟨i5, _, ho⟩ := bind_ok_inv ho
              obtain ⟨i6, hi6, ho⟩ := bind_ok_inv ho
              rw [seq_min64_zero_left] at hi6
              obtain rfl := ok_inj hi6
              obtain ⟨text, htxt, ho⟩ := bind_ok_inv ho
              rw [seq_min64_zero_left] at htxt
              obtain rfl := ok_inj htxt
              simp only [show decide (0#u64 = 0#u64) = true by decide, Bool.true_or, ↓reduceIte] at ho
              cases ok_inj ho
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ho
            unfold output.Conn.plan_first at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨u0, hu0, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            split at ho
            · rename_i hc
              exfalso
              obtain ⟨u1, hu1, hu1v⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM row
              have hu0' : conn.Conn.unsent bR bM eR eM row = ok u0 := hu0
              rw [hu1] at hu0'
              obtain rfl := ok_inj hu0'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hupos : 0 < u1.val := hc.1.2
              have hlen0 : row.send_buffer.len.val = 0 := by rw [hempty]; rfl
              omega
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨start, avail⟩, hav, ho⟩ := bind_ok_inv ho
            have hav0 : avail = 0#u64 := by
              split at hav
              · simp only [lift, bind_ok, hcast] at hav
                obtain ⟨i2, _, hav⟩ := bind_ok_inv hav
                obtain ⟨held, hheld, hav⟩ := bind_ok_inv hav
                rw [seq_sub0_zero_left] at hheld
                obtain rfl := ok_inj hheld
                obtain ⟨_, _, hav⟩ := bind_ok_inv hav
                obtain ⟨i4, hi4, hav⟩ := bind_ok_inv hav
                rw [seq_min64_zero_right] at hi4
                obtain rfl := ok_inj hi4
                exact (Prod.mk.inj (ok_inj hav)).2.symm
              · simp only [lift, bind_ok, hcast] at hav
                obtain ⟨i1, _, hav⟩ := bind_ok_inv hav
                obtain ⟨i3, hi3, hav⟩ := bind_ok_inv hav
                rw [seq_min64_zero_right] at hi3
                obtain rfl := ok_inj hi3
                exact (Prod.mk.inj (ok_inj hav)).2.symm
            subst hav0
            simp only [lift, bind_ok] at ho
            obtain ⟨room, _, ho⟩ := bind_ok_inv ho
            obtain ⟨i2, _, ho⟩ := bind_ok_inv ho
            obtain ⟨i3, hi3, ho⟩ := bind_ok_inv ho
            rw [seq_min64_zero_left] at hi3
            obtain rfl := ok_inj hi3
            obtain ⟨i4, hi4, ho⟩ := bind_ok_inv ho
            rw [seq_min64_zero_left] at hi4
            obtain rfl := ok_inj hi4
            obtain ⟨p', hp', ho⟩ := bind_ok_inv ho
            have hpeq : p' = p := by
              split at ho
              · cases ok_inj ho
              · exact Option.some.inj (ok_inj ho)
            subst hpeq
            unfold output.Conn.plan_again at hp'
            obtain ⟨fin, _, hp'⟩ := bind_ok_inv hp'
            have hf0 : decide (0#u64 > 0#u64) = false := by decide
            simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hp'
            split at hp'
            · rw [← ok_inj hp']
            · rw [← ok_inj hp']

theorem established_of_open_state {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {plan : output.Plan}
    (hold : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed i row)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hp : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (four : HasFourTuple row.state)
    (noTw : row.state ≠ .TimeWait)
    (noSs : row.state ≠ .SynSent)
    (noSr : row.state ≠ .SynReceived)
    (hcnt : TcpLayerTopRowReads.ClosingNoText row) :
    established inc.agreed inc.proto = true := by
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]
    cases hst : row.state with
    | Closed | Listen => rw [hst] at four; exact absurd four (by simp [HasFourTuple])
    | SynSent => exact (noSs hst).elim
    | SynReceived => exact (noSr hst).elim
    | TimeWait => exact (noTw hst).elim
    | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp [rowPhase, hst]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hft := hold.slot_wf.connected
  obtain ⟨_, hiss_una, huna_nxt, hnxt_max, _⟩ := hft four
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    by_contra hnot
    have heq_u : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases (hold.syn_una_iss_sync four).2 heq_u with h1 | h2 | h3 | h4
    · exact noSs h1
    · exact noSr h2
    · have hempty : row.send_buffer.len = 0#usize := hm.syn_unacked_no_text four heq_u h3
      have hrun := hp
      have h3' : row.incarnation.state = .FinWait1 := h3
      rw [output.Conn.plan, h3'] at hrun
      have htxt := plan_open_zero_of_empty mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hempty hrun
      rw [htxt] at hpos
      exact absurd hpos (by decide)
    · have hempty : row.send_buffer.len = 0#usize := hcnt h4 heq_u
      have hrun := hp
      have h4' : row.incarnation.state = .Closing := h4
      rw [output.Conn.plan, h4'] at hrun
      have htxt := plan_open_zero_of_empty mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hempty hrun
      rw [htxt] at hpos
      exact absurd hpos (by decide)
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  have hsynack := (hm.snd_sync four hiss_lt_max).2.2.2.1
  unfold established
  rw [hpeer, hsynack]
  simp [hiss_lt_una]

end PlannerState

/-! ## 2. Log helpers and the native restart -/

section StepFacts

private theorem takeWhile_all_true {α : Type} (p : α → Bool) (l : List α)
    (hlen : (l.takeWhile p).length = l.length) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    cases ha : p a with
    | false =>
      simp only [List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.length_cons] at hlen
      omega
    | true =>
      simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, Nat.succ_inj] at hlen
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact ih hlen x hx'

private theorem takeWhile_eq_self_of_all {α : Type} (p : α → Bool) (l : List α)
    (hall : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.takeWhile_cons, hall a (List.mem_cons_self ..)]
    simp only [↓reduceIte, List.cons.injEq, true_and]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem length_takeWhile_le_local {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases ha : p a <;> simp [List.takeWhile_cons, ha]
    omega

private theorem getElem_takeWhile_prop {α : Type} (p : α → Bool) (l : List α) {k : Nat}
    (hk : k < (l.takeWhile p).length) :
    p (l[k]'(Nat.lt_of_lt_of_le hk (length_takeWhile_le_local p l))) = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases ha : p a with
    | false => simp [List.takeWhile_cons, ha] at hk
    | true =>
      cases k with
      | zero => exact ha
      | succ k' =>
        simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons] at hk
        exact ih (by omega)

private theorem drop_takeWhile_head_false {α : Type} (p : α → Bool) (l : List α)
    {x : α} {xs : List α} (hd : l.drop (l.takeWhile p).length = x :: xs) :
    p x = false := by
  induction l with
  | nil => simp at hd
  | cons a t ih =>
    cases ha : p a with
    | false =>
      simp only [List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.drop_zero, List.cons.injEq] at hd
      rw [← hd.1]; exact ha
    | true =>
      simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, List.drop_succ_cons] at hd
      exact ih hd

private theorem lastTrigger_lt_of_eq_some {M : Type} {tr : List (Entry M)} {j : Nat} {e : Entry M}
    (h : lastTrigger tr = some (j, e)) : j < tr.length :=
  (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? h)).1

private theorem lastTrigger_isNonReaction {M : Type} {tr : List (Entry M)} {j : Nat} {e : Entry M}
    (h : lastTrigger tr = some (j, e)) : e.isReaction = false := by
  have hlt : j < tr.length := lastTrigger_lt_of_eq_some h
  have hget_j : tr[j]? = some e := lastTrigger_getElem? h
  unfold lastTrigger at h
  change (if _ < tr.length then _ else none) = some (j, e) at h
  split at h
  · rename_i hnlt
    set tw := tr.reverse.takeWhile Entry.isReaction
    cases hget_tw : tr[tr.length - 1 - tw.length]? with
    | none =>
      change Option.map (fun x => (tr.length - 1 - tw.length, x)) tr[tr.length - 1 - tw.length]? = some (j, e) at h
      rw [hget_tw] at h
      cases h
    | some y =>
      change Option.map (fun x => (tr.length - 1 - tw.length, x)) tr[tr.length - 1 - tw.length]? = some (j, e) at h
      rw [hget_tw] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hjeq, rfl⟩
      have hne : tr.reverse.drop tw.length ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp only [List.length_drop, List.length_reverse, List.length_nil] at this
        omega
      cases hdrop : tr.reverse.drop tw.length with
      | nil => exact absurd hdrop hne
      | cons x xs =>
        have hfalse := drop_takeWhile_head_false Entry.isReaction tr.reverse hdrop
        have h1 : tr.reverse[tw.length]? = some x := by
          have := congrArg List.head? hdrop
          rw [List.head?_drop] at this
          simpa using this
        have hget : tr[tr.length - 1 - tw.length]? = some x := by
          rw [List.getElem?_reverse hnlt] at h1
          simpa [Nat.sub_sub] using h1
        rw [hget_tw] at hget
        obtain rfl := Option.some.inj hget
        exact hfalse
  · cases h

private theorem lastTrigger_reactions_after {M : Type} {tr : List (Entry M)} {j : Nat} {e : Entry M}
    (h : lastTrigger tr = some (j, e)) :
    ∀ e' ∈ tr.drop (j + 1), e'.isReaction = true := by
  intro e' he'
  obtain ⟨k, hgetk⟩ := List.mem_iff_getElem?.mp he'
  have hk_drop : k < (tr.drop (j + 1)).length := (List.getElem?_eq_some_iff.mp hgetk).1
  have hjlt := lastTrigger_lt_of_eq_some h
  have htr_len : j + 1 + k < tr.length := by simp at hk_drop; omega
  unfold lastTrigger at h
  set tw := tr.reverse.takeWhile Entry.isReaction with htw_def
  change (if tw.length < tr.length then _ else none) = some (j, e) at h
  split at h
  · rename_i hnlt
    cases hget_tw : tr[tr.length - 1 - tw.length]? with
    | none =>
      change Option.map (fun x => (tr.length - 1 - tw.length, x)) tr[tr.length - 1 - tw.length]? = some (j, e) at h
      rw [hget_tw] at h
      cases h
    | some y =>
      change Option.map (fun x => (tr.length - 1 - tw.length, x)) tr[tr.length - 1 - tw.length]? = some (j, e) at h
      rw [hget_tw] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hjeq, _⟩
      have hidx_rev : tr.length - 1 - (j + 1 + k) < tw.length := by omega
      have hprop := getElem_takeWhile_prop Entry.isReaction tr.reverse hidx_rev
      have hrev_val : tr.reverse[tr.length - 1 - (j + 1 + k)]'(by simp; omega) = tr[j + 1 + k] := by
        rw [List.getElem_reverse]
        congr 1
        omega
      rw [hrev_val] at hprop
      have he'_eq : tr[j + 1 + k] = e' := by
        rw [List.getElem?_drop] at hgetk
        exact Option.some.inj (by rw [← hgetk, List.getElem?_eq_getElem htr_len])
      rwa [← he'_eq]
  · cases h

private theorem lastTrigger_eq_of_nonReaction_tail {M : Type} {tr : List (Entry M)}
    {i : Nat} {e : Entry M} (hi : i < tr.length) (hget : tr[i]? = some e)
    (hnr : e.isReaction = false) (htail : ∀ x ∈ tr.drop (i + 1), x.isReaction = true) :
    lastTrigger tr = some (i, e) := by
  have hsplit : tr = tr.take i ++ e :: tr.drop (i + 1) := by
    have h1 := (List.take_append_drop i tr).symm
    have h2 : tr.drop i = tr[i] :: tr.drop (i + 1) := List.drop_eq_getElem_cons hi
    have h3 : tr[i] = e := Option.some.inj (by rw [← hget, List.getElem?_eq_getElem hi])
    rwa [h2, h3] at h1
  have htw : tr.reverse.takeWhile Entry.isReaction = (tr.drop (i + 1)).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append]
    have hall : (tr.drop (i + 1)).reverse.takeWhile Entry.isReaction = (tr.drop (i + 1)).reverse :=
      takeWhile_eq_self_of_all Entry.isReaction _ (fun x hx => htail x (List.mem_reverse.mp hx))
    rw [hall]
    simp only [↓reduceIte, List.singleton_append, List.takeWhile_cons, hnr,
      Bool.false_eq_true, List.append_nil]
  have htw_len : (tr.reverse.takeWhile Entry.isReaction).length = tr.length - (i + 1) := by
    rw [htw, List.length_reverse, List.length_drop]
  unfold lastTrigger
  change (if hlt : (tr.reverse.takeWhile Entry.isReaction).length < tr.length then _ else none) = some (i, e)
  split
  · simp only [htw_len, show tr.length - 1 - (tr.length - (i + 1)) = i by omega, hget]; rfl
  · omega

private theorem prefixesAux_append_local {α : Type} (acc xs ys : List α) :
    prefixesAux acc (xs ++ ys) = prefixesAux acc xs ++ prefixesAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux]
    have h := ih (acc ++ [x])
    simpa [List.append_assoc] using h

private theorem mem_prefixesAux_snd {α : Type} {acc xs : List α} {pe : List α × α}
    (h : pe ∈ prefixesAux acc xs) : pe.2 ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux] at h
  | cons x xs ih =>
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hrest)

theorem cubicCaBounds_ge_of_open_ack_tail {M : Type} (a : Agreed) (tr : List (Entry M))
    {j : Nat} {x : Rx} {m : RecvMore} {pc : CongestionVars}
    (hlt : lastTrigger tr = some (j, .received x m))
    (hno_cong : (tr.drop (j + 1)).any Entry.isCongestion = false)
    (hcub : cubicOn (tr.take j) = true)
    (han : acksNew a (proj (tr.take j)) x = true)
    (hnorec : inRecovery a (tr.take j) = false)
    (hnoep : (lossEpisode a (tr.take j)).1 = none)
    (hpc : congestionNow (tr.take j) = some pc)
    (hss : pc.ssthresh < pc.cwnd) :
    pc.cwnd ≤ (cubicCaBounds a tr).1 := by
  have hjlt : j < tr.length := lastTrigger_lt_of_eq_some hlt
  have hjget : tr[j]? = some (.received x m) := lastTrigger_getElem? hlt
  have hjget' : tr[j]'hjlt = .received x m :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hjget])
  have hsplit : tr = tr.take j ++ (.received x m :: tr.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j tr]
    rw [List.drop_eq_getElem_cons hjlt, hjget']
  have htail : ∀ e ∈ tr.drop (j + 1),
      e.isCongestion = false ∧ (∀ r m', e ≠ .received r m') ∧ (∀ t, e ≠ .timerExpired t) := by
    intro e he
    have hre := lastTrigger_reactions_after hlt e he
    have hnc : e.isCongestion = false := by
      cases hc : e.isCongestion with
      | false => rfl
      | true =>
        have htrue : (tr.drop (j + 1)).any Entry.isCongestion = true :=
          List.any_eq_true.mpr ⟨e, he, hc⟩
        rw [hno_cong] at htrue
        cases htrue
    refine ⟨hnc, ?_, ?_⟩
    · intro r m' heq; subst heq; cases hre
    · intro t heq; subst heq; cases hre
  let stepFn : Nat × Nat → List (Entry M) × Entry M → Nat × Nat := fun b pe =>
    match pe.2 with
    | .received x _ =>
      match congestionNow pe.1 with
      | some pc =>
        if (cubicOn pe.1 && acksNew a (proj pe.1) x && !inRecovery a pe.1 &&
            (lossEpisode a pe.1).1.isNone && decide (pc.ssthresh < pc.cwnd)) = true then
          (max (max b.1 pc.cwnd + (pc.smss + 1) / 2)
              (max b.2 pc.cwnd +
                (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                  pc.smss + pc.cwnd - 1) / pc.cwnd),
            max b.2 pc.cwnd +
              (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                pc.smss + pc.cwnd - 1) / pc.cwnd)
        else b
      | none => b
    | .congestion _ c =>
      match congestionNow pe.1 with
      | some pc => if c.cwnd < pc.cwnd then (0, 0) else b
      | none => (0, 0)
    | .timerExpired _ =>
      if ((earliestOutstanding a (proj pe.1)).isSome && !zeroWindowRegime a (proj pe.1)) = true
      then (0, 0) else b
    | _ => b
  have hfold_tail : ∀ (xs : List (List (Entry M) × Entry M)) (b : Nat × Nat),
      (∀ pe ∈ xs, pe.2.isCongestion = false ∧
        (∀ r m', pe.2 ≠ .received r m') ∧ (∀ t, pe.2 ≠ .timerExpired t)) →
      pc.cwnd ≤ b.1 → pc.cwnd ≤ (xs.foldl stepFn b).1 := by
    intro xs
    induction xs with
    | nil => intro b _ hb; exact hb
    | cons pe rest ih =>
      intro b hxs hb
      have hpe := hxs pe (List.mem_cons_self ..)
      have hstep_eq : stepFn b pe = b := by
        dsimp only [stepFn]
        cases h2 : pe.2 with
        | received r m' => exact absurd h2 (hpe.2.1 r m')
        | congestion t c =>
          have hc : (Entry.congestion t c : Entry M).isCongestion = true := rfl
          rw [← h2, hpe.1] at hc; cases hc
        | timerExpired t => exact absurd h2 (hpe.2.2 t)
        | _ => rfl
      rw [List.foldl_cons, hstep_eq]
      exact ih b (fun pe' hpe' => hxs pe' (List.mem_cons_of_mem _ hpe')) hb
  unfold cubicCaBounds
  dsimp only
  have hfn_eq :
      (fun (b : Nat × Nat) (pe : List (Entry M) × Entry M) =>
        match pe.2 with
        | .received x _ =>
          match congestionNow pe.1 with
          | some pc =>
            if (cubicOn pe.1 && acksNew a (proj pe.1) x && !inRecovery a pe.1 &&
                (lossEpisode a pe.1).1.isNone && decide (pc.ssthresh < pc.cwnd)) = true then
              (max (max b.1 pc.cwnd + (pc.smss + 1) / 2)
                  (max b.2 pc.cwnd +
                    (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                      pc.smss + pc.cwnd - 1) / pc.cwnd),
                max b.2 pc.cwnd +
                  (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                    pc.smss + pc.cwnd - 1) / pc.cwnd)
            else b
          | none => b
        | .congestion _ c =>
          match congestionNow pe.1 with
          | some pc => if c.cwnd < pc.cwnd then (0, 0) else b
          | none => (0, 0)
        | .timerExpired _ =>
          if (earliestOutstanding a (proj pe.1)).isSome && !zeroWindowRegime a (proj pe.1) then (0, 0)
          else b
        | _ => b) = stepFn := by
    funext b pe
    rcases pe with ⟨p, e⟩
    cases e <;> rfl
  change pc.cwnd ≤ (List.foldl stepFn (0, 0) (prefixes tr)).1
  rw [hsplit]
  have hpfx : prefixes (tr.take j ++ (.received x m :: tr.drop (j + 1))) =
      prefixes (tr.take j) ++ [(tr.take j, .received x m)] ++
        prefixesAux (tr.take j ++ [.received x m]) (tr.drop (j + 1)) := by
    unfold prefixes
    rw [prefixesAux_append_local [] (tr.take j) (.received x m :: tr.drop (j + 1)),
      List.nil_append]
    simp [prefixesAux, List.append_assoc]
  rw [hpfx, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine hfold_tail _ _ (fun pe hpe => htail pe.2 (mem_prefixesAux_snd hpe)) ?_
  have hcond : (cubicOn (tr.take j) && acksNew a (proj (tr.take j)) x &&
      !inRecovery a (tr.take j) && (lossEpisode a (tr.take j)).1.isNone &&
      decide (pc.ssthresh < pc.cwnd)) = true := by
    simp [hcub, han, hnorec, hnoep, hss]
  dsimp only [stepFn]
  rw [hpc]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  omega

/-! ### Full frame theorem for `output.Conn.restart_after_idle` -/

private structure IdleRestartFullFrame {B E : Type} (row restarted : conn.Conn B E) : Prop where
  eq : restarted = { row with incarnation := { row.incarnation with
    congestion := restarted.incarnation.congestion, cc := restarted.incarnation.cc } }
  cwnd_lt : restarted.incarnation.congestion.cwnd.val < row.incarnation.congestion.cwnd.val
  cwnd_iw : restarted.incarnation.congestion.cwnd.val = initialWindow row.incarnation.congestion.mss.val
  ssthresh : restarted.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh
  mss : restarted.incarnation.congestion.mss = row.incarnation.congestion.mss
  recovery : restarted.incarnation.congestion.recovery = row.incarnation.congestion.recovery
  recover : restarted.incarnation.congestion.recover = row.incarnation.congestion.recover
  duplicate_acks : restarted.incarnation.congestion.duplicate_acks = row.incarnation.congestion.duplicate_acks
  repair : restarted.incarnation.congestion.repair = row.incarnation.congestion.repair
  round_end : restarted.incarnation.congestion.round_end = row.incarnation.congestion.round_end
  active_epoch : restarted.cc.cubic.epoch_active = true →
    row.cc.cubic.epoch_active = true ∧ row.settings.algorithm = .Reno

private theorem IdleRestartFullFrame.state {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.state = r1.state := by rw [h.eq]
private theorem IdleRestartFullFrame.ends {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ends = r1.ends := by rw [h.eq]
private theorem IdleRestartFullFrame.bound {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.bound = r1.bound := by rw [h.eq]
private theorem IdleRestartFullFrame.now {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.now = r1.now := by rw [h.eq]
private theorem IdleRestartFullFrame.reopen {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.reopen = r1.reopen := by rw [h.eq]
private theorem IdleRestartFullFrame.agreed {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.agreed = r1.agreed := by rw [h.eq]
private theorem IdleRestartFullFrame.ecn {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ecn = r1.ecn := by rw [h.eq]
private theorem IdleRestartFullFrame.send {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.send = r1.send := by rw [h.eq]
private theorem IdleRestartFullFrame.send_buffer {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.send_buffer = r1.send_buffer := by rw [h.eq]
private theorem IdleRestartFullFrame.recv {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.recv = r1.recv := by rw [h.eq]
private theorem IdleRestartFullFrame.recv_buffer {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.recv_buffer = r1.recv_buffer := by rw [h.eq]
private theorem IdleRestartFullFrame.early {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.early = r1.early := by rw [h.eq]
private theorem IdleRestartFullFrame.send_cold {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.send_cold = r1.send_cold := by rw [h.eq]
private theorem IdleRestartFullFrame.settings {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.settings = r1.settings := by rw [h.eq]
private theorem IdleRestartFullFrame.retrans {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.retrans = r1.retrans := by rw [h.eq]
private theorem IdleRestartFullFrame.user_timeout_ms {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.user_timeout_ms = r1.user_timeout_ms := by rw [h.eq]
private theorem IdleRestartFullFrame.keep_alive_ms {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_ms = r1.keep_alive_ms := by rw [h.eq]
private theorem IdleRestartFullFrame.timers {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.timers = r1.timers := by rw [h.eq]
private theorem IdleRestartFullFrame.probes_unanswered {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.probes_unanswered = r1.probes_unanswered := by rw [h.eq]
private theorem IdleRestartFullFrame.idle {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.idle = r1.idle := by rw [h.eq]
private theorem IdleRestartFullFrame.last_heard {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.last_heard = r1.last_heard := by rw [h.eq]
private theorem IdleRestartFullFrame.keep_alive_from {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_from = r1.keep_alive_from := by rw [h.eq]
private theorem IdleRestartFullFrame.last_keep_alive {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.last_keep_alive = r1.last_keep_alive := by rw [h.eq]
private theorem IdleRestartFullFrame.keep_alive_owed {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_owed = r1.keep_alive_owed := by rw [h.eq]
private theorem IdleRestartFullFrame.probe_answered {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.probe_answered = r1.probe_answered := by rw [h.eq]
private theorem IdleRestartFullFrame.outstanding_since {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.outstanding_since = r1.outstanding_since := by rw [h.eq]
private theorem IdleRestartFullFrame.rtt {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.rtt = r1.rtt := by rw [h.eq]
private theorem IdleRestartFullFrame.rtt_config {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.rtt_config = r1.rtt_config := by rw [h.eq]
private theorem IdleRestartFullFrame.keep_alive_at {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_at = r1.keep_alive_at := by rw [h.eq]
private theorem IdleRestartFullFrame.user_timeout_at {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.user_timeout_at = r1.user_timeout_at := by rw [h.eq]
private theorem IdleRestartFullFrame.generation {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.generation = r1.generation := by rw [h.eq]
private theorem IdleRestartFullFrame.owes {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.owes = r1.owes := by rw [h.eq]
private theorem IdleRestartFullFrame.reset {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.reset = r1.reset := by rw [h.eq]
private theorem IdleRestartFullFrame.reports {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.reports = r1.reports := by rw [h.eq]
private theorem IdleRestartFullFrame.cold_mask {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.cold_mask = r1.cold_mask := by rw [h.eq]
private theorem IdleRestartFullFrame.sacked {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.sacked = r1.sacked := by rw [h.eq]
private theorem IdleRestartFullFrame.ack_delay_ms {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ack_delay_ms = r1.ack_delay_ms := by rw [h.eq]
private theorem IdleRestartFullFrame.challenge {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.challenge = r1.challenge := by rw [h.eq]
private theorem IdleRestartFullFrame.ack_owed {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ack_owed = r1.ack_owed := by rw [h.eq]
private theorem IdleRestartFullFrame.tw_at_far {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.incarnation.tw_at_far = r1.incarnation.tw_at_far := by rw [h.eq]
private theorem IdleRestartFullFrame.tx_base_sum {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.incarnation.tx_base_sum = r1.incarnation.tx_base_sum := by rw [h.eq]
private theorem IdleRestartFullFrame.tx_max_len {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.incarnation.tx_max_len = r1.incarnation.tx_max_len := by rw [h.eq]
private theorem IdleRestartFullFrame.tos {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.tos = r1.tos := by rw [h.eq]
private theorem IdleRestartFullFrame.hop_limit {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.hop_limit = r1.hop_limit := by rw [h.eq]
private theorem IdleRestartFullFrame.recv_cold {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.recv_cold = r1.recv_cold := by rw [h.eq]

private theorem restart_after_idle_full_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restarted : conn.Conn B E) (now : U64)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (run : output.Conn.restart_after_idle bR bM eR eM row now = ok (true, restarted)) :
    IdleRestartFullFrame row restarted := by
  unfold output.Conn.restart_after_idle at run
  obtain ⟨idle, _, run⟩ := bind_ok_inv run
  obtain ⟨rto, _, run⟩ := bind_ok_inv run
  obtain ⟨⟨c2, cc2⟩, update, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨hred, hnxt⟩ := Prod.mk.inj (ok_inj run)
  subst hnxt
  cases halg : row.settings.algorithm with
  | Reno =>
    obtain ⟨c2', hc2', hcwnd, hss, hmss, hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto mssBound
    rw [halg, hc2', bind_ok] at update
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj update)
    have hlt : c2'.cwnd.val < row.incarnation.congestion.cwnd.val := by
      simpa [decide_eq_true_eq] using hred.symm
    have hiw : c2'.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
      rw [hcwnd] at hlt ⊢
      split at hlt
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at hlt ⊢
        omega
      · omega
    exact ⟨rfl, hlt, hiw, hss, hmss, hrec, hrv, hda, hrp, hre, fun active => ⟨active, halg⟩⟩
  | Cubic =>
    obtain ⟨c2', cb2', hc2', hcwnd, hss, hmss, hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.cubic_idle_restart_spec row.incarnation.congestion row.incarnation.cc.cubic
        idle rto mssBound
    rw [halg, hc2', bind_ok, uncurry_apply_pair] at update
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj update)
    have hlt : c2'.cwnd.val < row.incarnation.congestion.cwnd.val := by
      simpa [decide_eq_true_eq] using hred.symm
    have hiw : c2'.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
      rw [hcwnd] at hlt ⊢
      split at hlt
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at hlt ⊢
        omega
      · omega
    have stopped : cb2'.epoch_active = false := by
      unfold congestion.cubic_idle_restart at hc2'
      split at hc2'
      · obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
        obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
        rw [← (Prod.mk.inj (ok_inj hc2')).2]
      · have before := (Prod.mk.inj (ok_inj hc2')).1
        exact ((Nat.ne_of_lt hlt) (congrArg (fun c : congestion.Congestion => c.cwnd.val) before.symm)).elim
    exact ⟨rfl, hlt, hiw, hss, hmss, hrec, hrv, hda, hrp, hre, fun active => by
      rw [stopped] at active
      cases active⟩

/-- The restart after idle lowers cwnd only after a gap longer than the RTO (RFC 5681
section 4.1): both `congestion::idle_restart` and `cubic_idle_restart` lower cwnd only when
`sub0 now last_send > rto_ms`, and `rto_ms` is the estimator's RTO capped at `FAR`. -/
theorem restart_after_idle_gap {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restarted : conn.Conn B E) (now : U64)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (run : output.Conn.restart_after_idle bR bM eR eM row now = ok (true, restarted)) :
    row.incarnation.last_send.val + row.incarnation.rtt.rto.val < now.val := by
  unfold output.Conn.restart_after_idle at run
  obtain ⟨idle, hidle, run⟩ := bind_ok_inv run
  obtain ⟨rto, hrto, run⟩ := bind_ok_inv run
  obtain ⟨⟨c2, cc2⟩, update, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨hred, _⟩ := Prod.mk.inj (ok_inj run)
  obtain ⟨idle', hidle', hidlev⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec now row.incarnation.last_send
  rw [hidle'] at hidle
  obtain rfl := ok_inj hidle
  obtain ⟨rto', hrto', hrtov⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec bR bM eR eM row
  rw [hrto'] at hrto
  obtain rfl := ok_inj hrto
  have hgap : rto'.val < idle'.val := by
    cases halg : row.settings.algorithm with
    | Reno =>
      obtain ⟨c2', hc2', hcwnd, -⟩ :=
        TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle' rto' mssBound
      rw [halg, hc2', bind_ok] at update
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj update)
      have hlt : c2'.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using hred.symm
      by_contra hng
      rw [hcwnd] at hlt
      simp [hng] at hlt
    | Cubic =>
      obtain ⟨c2', cb2', hc2', hcwnd, -⟩ :=
        TcpLayerTopTimersEmitSent.cubic_idle_restart_spec row.incarnation.congestion
          row.incarnation.cc.cubic idle' rto' mssBound
      rw [halg, hc2', bind_ok, uncurry_apply_pair] at update
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj update)
      have hlt : c2'.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using hred.symm
      by_contra hng
      rw [hcwnd] at hlt
      simp [hng] at hlt
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hnow : now.val < 2 ^ 64 := now.hBounds
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [hrtov] at hgap
  rw [hidlev] at hgap
  omega

end StepFacts

/-! ## 3. `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `HostReads` -/

open TcpLayerTopFrame

section EndpointTracePreservation

private theorem reactionEnd_le_snoc {M : Type} (tr : List (Entry M)) (e : Entry M) {j : Nat}
    (hj : j < tr.length) : reactionEnd tr j ≤ reactionEnd (tr ++ [e]) j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega)]
  suffices ∀ (xs : List (Entry M)),
      (xs.takeWhile Entry.isReaction).length ≤ ((xs ++ [e]).takeWhile Entry.isReaction).length by
    have := this (tr.drop (j + 1))
    omega
  intro xs
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases a.isReaction <;> simp [ih]

private theorem reactionEnd_snoc_reaction_cases {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hre : e.isReaction = true) {j : Nat} (hj : j < tr.length) :
    (reactionEnd tr j < tr.length ∧
      reactionEnd (tr ++ [e]) j = reactionEnd tr j) ∨
    (reactionEnd tr j = tr.length ∧
      reactionEnd (tr ++ [e]) j = tr.length + 1) := by
  have hle := TcpLayerTopDataRfc.reactionEnd_le_length tr j hj
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · left
    exact ⟨hlt, TcpLayerTopTimersAuxRfc.reactionEnd_snoc_of_lt tr e hlt⟩
  · right
    refine ⟨heq, ?_⟩
    have htw_len : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length = (tr.drop (j + 1)).length := by
      unfold reactionEnd at heq
      simp only [List.length_drop] at heq ⊢
      omega
    have htw_all : ∀ x ∈ tr.drop (j + 1), x.isReaction = true :=
      takeWhile_all_true Entry.isReaction (tr.drop (j + 1)) htw_len
    unfold reactionEnd
    dsimp only
    rw [List.drop_append_of_le_length (by omega)]
    have htw2 : (tr.drop (j + 1) ++ [e]).takeWhile Entry.isReaction = tr.drop (j + 1) ++ [e] :=
      takeWhile_eq_self_of_all Entry.isReaction _ fun x hx => by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact htw_all x hx1
        · obtain rfl := List.mem_singleton.mp hx2; exact hre
    rw [htw2]
    simp only [List.length_append, List.length_drop, List.length_singleton]
    omega

private theorem reactionEnd_lt_of_nonReaction {M : Type} (tr : List (Entry M)) {i k : Nat}
    (hi : i < k) (hk : k < tr.length) {e0 : Entry M} (hget : tr[k]? = some e0)
    (hnr : e0.isReaction = false) :
    reactionEnd tr i ≤ k ∧ reactionEnd tr i < tr.length := by
  have hle : reactionEnd tr i ≤ k := by
    by_contra hgt
    have hlt_k : k < reactionEnd tr i := Nat.lt_of_not_ge hgt
    have hk_in : k - (i + 1) < ((tr.drop (i + 1)).takeWhile Entry.isReaction).length := by
      unfold reactionEnd at hlt_k; dsimp only at hlt_k; omega
    have htrue := getElem_takeWhile_prop Entry.isReaction (tr.drop (i + 1)) hk_in
    have hval : (tr.drop (i + 1))[k - (i + 1)]'(by simp; omega) = e0 := by
      have h1 : (tr.drop (i + 1))[k - (i + 1)]? = tr[k]? := by
        rw [List.getElem?_drop]; congr 1; omega
      rw [hget] at h1
      rw [List.getElem?_eq_getElem (by simp; omega)] at h1
      exact Option.some.inj h1
    rw [hval, hnr] at htrue
    cases htrue
  exact ⟨hle, Nat.lt_of_le_of_lt hle hk⟩

private theorem foldl_max_append_ge {xs ys : List Nat} {z : Nat} :
    xs.foldl max z ≤ (xs ++ ys).foldl max z := by
  rw [List.foldl_append]
  generalize xs.foldl max z = acc
  induction ys generalizing acc with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (acc := max acc y))

private theorem maxSmssInRange_snoc_end_ge {M : Type} (tr : List (Entry M)) (e : Entry M)
    (i : Nat) (_hi : i < tr.length) :
    maxSmssInRange tr i (tr.length - 1) ≤ maxSmssInRange (tr ++ [e]) i tr.length := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.filterMap_append]
  have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr
    intro k hk
    have hklt := List.mem_range.mp hk
    have h1 : k ≤ tr.length := Nat.le_of_lt hklt
    have h2 : k ≤ tr.length - 1 := by omega
    simp [h1, h2]
  rw [hflt]
  have hfm :
      (((List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1))).filterMap
        (fun k => match ((tr ++ [e])[k]? : Option (Entry M)) with
          | some (.congestion _ c) => some c.smss | _ => none)) =
      (((List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1))).filterMap
        (fun k => match (tr[k]? : Option (Entry M)) with
          | some (.congestion _ c) => some c.smss | _ => none)) := by
    apply List.filterMap_congr
    intro k hk
    have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [List.getElem?_append_left hklt]
  have hmain := @foldl_max_append_ge
    (((List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1))).filterMap
      (fun k => match ((tr ++ [e])[k]? : Option (Entry M)) with
        | some (.congestion _ c) => some c.smss | _ => none))
    (((List.filter (fun k => decide (i < k ∧ k ≤ tr.length)) [tr.length])).filterMap
      (fun k => match ((tr ++ [e])[k]? : Option (Entry M)) with
        | some (.congestion _ c) => some c.smss | _ => none))
    0
  conv at hmain => lhs; arg 3; rw [hfm]
  exact hmain

private theorem lt_of_getElem?_snoc_ne_local {α : Type} {xs : List α} {e a : α} {k : Nat}
    (h : (xs ++ [e])[k]? = some a) (hne : e ≠ a) : k < xs.length := by
  have hlen : k < xs.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  by_contra hge
  have hkeq : k = xs.length := by omega
  subst hkeq; simp at h; exact hne h

private theorem range_filter_snoc_false_local (n : Nat) (p : Nat → Bool) (h : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, h]; simp

private theorem forall_prefixes_snoc_local {α : Type} {P : List α × α → Prop}
    {xs : List α} {e : α} (h1 : ∀ pe ∈ prefixes xs, P pe) (h2 : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [TcpLayerUser.prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

theorem endpointTraceUntimed_snoc_idleRestart
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (cv : CongestionVars)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hrestart : IdleRestartStepOk cfg.rto a tr t cv) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.idleRestart t cv]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.idleRestart t cv]) reopened := by
  let e : Entry M := .idleRestart t cv
  let tr' : List (Entry M) := tr ++ [e]
  have hproj : proj tr' = proj tr := by simp [tr', e, proj, List.filterMap_append, Entry.event?]
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr') := by
    rw [hproj]; exact htr.2.2.2.2.1
  have he_time : (Entry.idleRestart (Message := M) t cv).time = t := rfl
  have hne_sent : ∀ y n, Entry.idleRestart (Message := M) t cv ≠ .sent y n := fun _ _ h => by cases h
  have hne_recv : ∀ y n, Entry.idleRestart (Message := M) t cv ≠ .received y n := fun _ _ h => by cases h
  have hne_user : ∀ t0 c, Entry.idleRestart (Message := M) t cv ≠ .user t0 c := fun _ _ h => by cases h
  have hne_ref : ∀ t0 c er, Entry.idleRestart (Message := M) t cv ≠ .refused t0 c er := fun _ _ _ h => by cases h
  have hne_rtt : ∀ t0 r, Entry.idleRestart (Message := M) t cv ≠ .rtt t0 r := fun _ _ h => by cases h
  have hne_icmp : ∀ t0 ie, Entry.idleRestart (Message := M) t cv ≠ .icmp t0 ie := fun _ _ h => by cases h
  have hne_loss : ∀ t0 y, Entry.idleRestart (Message := M) t cv ≠ .lossDetected t0 y := fun _ _ h => by cases h
  have hne_cl : ∀ t0 c, Entry.idleRestart (Message := M) t cv ≠ .wire (.closed t0 c) := fun _ _ h => by cases h
  have hne_tim : ∀ t0, Entry.idleRestart (Message := M) t cv ≠ .timerExpired t0 := fun _ h => by cases h
  have htxs_eq : txs (proj tr') = txs (proj tr) := by rw [hproj]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by rw [hproj]
  have hre_react : e.isReaction = true := rfl
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl
      · exact hShape y h
      · trivial
    -- EntryTimesOk
    · intro i j hij u v hu hv
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hv).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hv' : v = e := Option.some.inj (by simpa [tr'] using hv.symm)
        subst hv'
        rw [List.getElem?_append_left (by omega)] at hu
        rw [he_time]; exact ht u (List.mem_of_getElem? hu)
      · rw [List.getElem?_append_left (by omega)] at hu hv
        exact hTimes i j hij u v hu hv
    -- RttClearOk, RetransmitTimingOk
    · exact forall_prefixes_snoc_local hRttClear trivial
    · exact forall_prefixes_snoc_local hRetxTim trivial
    -- TimeoutResendOk
    · intro i j t0 hij hi hne_o
      dsimp only
      intro y n hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent y n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hne_o hsack
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hlt
      rw [List.take_append_of_le_length (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] :=
        fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
      obtain ⟨k, w, o, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne_o y n hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, w, o, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne_local hk (hne_rtt tk r)
      rw [List.getElem?_append_left hklt] at hk
      obtain ⟨j, y, n, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, y, n, hjk, by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, o, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, o, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], hr,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · exact Or.inr ⟨by rwa [List.take_append_of_le_length (by omega)], hticks⟩
    -- RttPerRttOk (no `NotInRxOrLossReaction` needed: `reactionEnd tr j ≤ reactionEnd tr' j`)
    · intro i j s n r m' hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr j ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) j :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hjlt
      exact ⟨k, hik, by omega, tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · exact r1Ok_snoc_nonSend cfg a tr e hne_sent hR1
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent z n)
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss hout hsa hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hp, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
            Or.inl (by rwa [List.getElem?_append_left hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt], Or.inr ⟨?_, ?_, ?_⟩⟩
          · rw [List.take_append_of_le_length (by omega)]; exact hp
          · rw [List.take_append_of_le_length (by omega)]; exact hpo
          · rwa [List.getElem?_append_left hklt]
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti c)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      rcases hTimClose i ti c hc hi with ⟨j, te, y, r2, hir, hj, hrest⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], ?_⟩
        rw [List.take_append_of_le_length (by omega)]
        exact hrest
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_snoc_local hKeepAlive trivial
    -- CongestionRecordsOk
    · exact hCongRec.snoc_nonSend hne_sent (fun _ _ same => by cases same) (fun _ _ same => by
        cases same
        exact hrestart)
    -- CaPerRttOk (the restart is no `.congestion` record, so it adds no growth)
    · intro i j s n r m' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
      rcases reactionEnd_snoc_reaction_cases tr e hre_react hjlt with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
      · have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        dsimp only
        rw [hre_eq, TcpLayerTopHandshakeReclaim.maxSmssInRange_snoc_lt tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_false_local tr.length _ (by simp; omega)]
        refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n r m' hij hi hj hss hout)
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        rw [hre_succ]
        have hbase := hCaPerRtt i j s n r m' hij hi hj hss hout
        rw [hre_end] at hbase
        refine le_trans (le_of_eq ?_) (le_trans hbase (maxSmssInRange_snoc_end_ge tr e i hilt))
        simp only [tr', List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        have hsum_zero : ∀ (f : Nat → Nat), f tr.length = 0 →
            (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length))).map f).sum = 0 := by
          intro f hf
          by_cases hc : i < tr.length <;> simp [hc, hf]
        rw [hsum_zero _ (by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, List.take_append_of_le_length (Nat.le_refl _),
            List.take_length]), Nat.add_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr
          intro k hk
          have hklt := List.mem_range.mp hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hklt
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt]
        congr 1
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc_local hCwndBnd trivial
    -- EceTimerOk (non-reaction witness `k < tr.length` forces `reactionEnd tr i < tr.length`)
    · refine ⟨fun i r m' hi hact hece hmay hred cv0 hcv hcwnd j s n hij hj hnew => ?_,
        fun i r m' hi hact hece hmay hred cv0 hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        rw [List.take_append_of_le_length (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i r m' hi hact hece hmay hred cv0 hcv hcwnd j s n hij hj hnew
        have hlt_re := (reactionEnd_lt_of_nonReaction tr hij hjlt hj rfl).2
        have hrto := TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt cfg.rto a tr e hlt_re
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)], by rwa [hrto]⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        obtain ⟨ek, hke, hek⟩ := Option.bind_eq_some_iff.mp hk
        have hklt := lt_of_getElem?_snoc_ne_local hke (by rintro rfl; simp [Entry.ecnHoldExpiry?] at hek)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left hklt] at hke
        rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        have hlt_re := (reactionEnd_lt_of_nonReaction tr hik hklt hke (by cases ek <;> simp [Entry.ecnHoldExpiry?] at hek <;> rfl)).2
        rw [TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt cfg.rto a tr e hlt_re]
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
        exact hEceTim.2 i r m' hi hact hece hmay hred cv0 hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hest hmay hcv hred
      rw [List.take_append_of_le_length (by omega)] at hss
      obtain ⟨k, tk, cv0, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv0, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
        by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv0 pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j y n hij hj hnsyn hnd hnp => ?_,
        fun i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent y n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hcv hrec hect
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv0 pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent y n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hect hflight hprobe
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j y n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hmay hect hcv hred
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (fun h => by cases h)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [List.getElem?_append_left (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv0, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨r, m', hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv0, pc, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨r, m', by rwa [List.getElem?_append_left (by omega)], h1, h2,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun r m' hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i r m' hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 r m' hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
          by rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti cl)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
          by rwa [List.getElem?_append_left hklt]⟩
    -- UrgentReportOk (`reactionEnd tr i ≤ reactionEnd tr' i`)
    · intro i r m' hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hilt
      exact ⟨k, tk, n, hik, by omega, by rwa [List.getElem?_append_left hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc_local hSendUrg trivial
    -- WindowUpdateBackedOk
    · intro i y n hi
      dsimp only
      intro hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_sent y n)
      have hjlt : j < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hba hwu hall ⊢
      rw [List.take_append_of_le_length (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ w p0, tr[k]? = some (.sent w p0) →
          !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) :=
        fun k hjk hki w p0 hk => hmid k hjk hki w p0 (by rwa [List.getElem?_append_left (by omega)])
      exact hWinUpd i y n hi hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_snoc_local hUserState trivial
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j y n hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti ci)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j y n hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun y n hy => ?_, fun y n hy => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hs y n h
            · exact absurd h.symm (hne_sent y n)
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hr y n h
            · exact absurd h.symm (hne_recv y n)
        · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent y n)
          rw [List.getElem?_append_left hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
              w.seg.header.flags.syn = false :=
            fun k hik hkj w o hk => hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j y n hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
            fun o hjn => haddr o (by rwa [List.getElem?_append_left hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent y n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j y n hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc_local (hPush hnf) trivial
    -- IcmpOk
    · refine ⟨?_, ?_⟩
      · refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
        · have hilt := lt_of_getElem?_snoc_ne_local hi (fun h => by cases h)
          rw [List.getElem?_append_left hilt] at hi
          exact hIcmp.1 i ti ci hi
        · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_icmp ti ie)
          rw [List.getElem?_append_left hilt] at hi
          refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
          · rw [List.take_append_of_le_length (by omega)] at hinf hron
            have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
            obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
            exact ⟨t', by rwa [List.getElem?_append_left hi1]⟩
          · refine ⟨fun y n hk hrst => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_snoc_ne_local hk (hne_sent y n)
              have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              rw [List.take_append_of_le_length (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 y n hk hrst
            · have hklt := lt_of_getElem?_snoc_ne_local hk (hne_cl tk .abort)
              have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · intro i ti ie hi
        have hilt := lt_of_getElem?_snoc_ne_local hi (hne_icmp ti ie)
        rw [List.getElem?_append_left hilt] at hi
        have h0 := hIcmpPmtu i ti ie hi
        dsimp only at h0 ⊢
        rw [List.take_append_of_le_length (by omega)]
        have hno_ext : ∀ (noReduction : ∀ t' limit, tr[i + 1]? ≠ some (.wire (.pathMtuReduced t' limit))),
            ∀ t' limit, (tr ++ [Entry.idleRestart t cv])[i + 1]? ≠ some (.wire (.pathMtuReduced t' limit)) := by
          intro hnr t' limit hget
          by_cases hk : i + 1 < tr.length
          · rw [List.getElem?_append_left hk] at hget; exact hnr t' limit hget
          · have hkeq : i + 1 = tr.length := by omega
            rw [hkeq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
            cases hget
        cases hm : ie.pathMtuFeedback a (proj (tr.take i))
            (pathLimit ((cfgOf secret).pathVersion (if ie.ipv6 then .v6 else .v4)) (proj (tr.take i))) with
        | none =>
          rw [hm] at h0
          exact hno_ext h0
        | some fb =>
          rw [hm] at h0
          cases fb with
          | explicit limit =>
            have hlen : i + 1 < tr.length := (List.getElem?_eq_some_iff.mp h0).1
            rwa [List.getElem?_append_left hlen]
          | legacy current alreadyBelowQuote =>
            rcases h0 with ⟨limit, h48, hlt_c, hget⟩ | ⟨hab, hnr⟩
            · have hlen : i + 1 < tr.length := (List.getElem?_eq_some_iff.mp hget).1
              exact Or.inl ⟨limit, h48, hlt_c, by rwa [List.getElem?_append_left hlen]⟩
            · exact Or.inr ⟨hab, hno_ext hnr⟩
    -- IpFieldsOk
    · exact forall_prefixes_snoc_local hIpFields trivial
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, recoveryRoundOk_snoc_noStreamSend hLossRec.2.1 (fun s n h => by cases h),
        fun i r m' hi hrep _ => ?_, fun i r m' hi hrep k tk cv0 hrek hk hcub hmid pc hpc => ?_,
        fun i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
          reactionEnd_le_snoc tr (.idleRestart t cv) hilt
        exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
          reactionEnd_le_snoc tr (.idleRestart t cv) hilt
        exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        by_cases hklt : k < tr.length
        · rw [List.getElem?_append_left hklt] at hk
          rw [List.take_append_of_le_length (by omega)] at hcub hpc
          have hre_lt : reactionEnd tr i < tr.length := by
            have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
              reactionEnd_le_snoc tr (.idleRestart t cv) hilt
            omega
          have hre_eq := TcpLayerTopTimersAuxRfc.reactionEnd_snoc_of_lt tr e hre_lt
          rw [hre_eq] at hrek hmid
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
               | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro j hij hjk e' hj
            have h0 := hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
            cases e' with
            | congestion _ c' =>
              intro hle pc' hpc'
              exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
            | _ => exact h0
          exact hLossRec.2.2.2.1 i r m' hi hrep k tk cv0 hrek hk hcub hmid' pc hpc
        · have hkeq : k = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
          subst hkeq
          rw [List.take_append_of_le_length (le_refl _), List.take_length] at hpc
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hk
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_recv r' m'')
        have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_i_lt := (reactionEnd_lt_of_nonReaction tr hii' hi'lt hi' rfl).2
        have hre_i := TcpLayerTopTimersAuxRfc.reactionEnd_snoc_of_lt tr e hre_i_lt
        rw [hre_i] at hmid
        rcases reactionEnd_snoc_reaction_cases tr e hre_react hjlt with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
        · have hhi_lt : reactionEnd tr j - 1 < tr.length := by
            have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
            omega
          rw [hre_eq] at hmid ⊢
          rw [TcpLayerTopHandshakeReclaim.maxSmssInRange_snoc_lt tr e hhi_lt]
          simp only [tr', List.length_append, List.length_singleton]
          rw [range_filter_snoc_false_local tr.length _ (by simp; omega)]
          have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
               | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro k hik hkh e' hk
            have h0 := hmid k hik hkh e' (by rwa [List.getElem?_append_left (by omega)])
            cases e' with
            | congestion _ c' =>
              intro hle pc' hpc'
              exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
            | _ => exact h0
          refine le_trans (le_of_eq (congrArg List.sum ?_))
            (hLossRec.2.2.2.2.1 i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid')
          apply List.map_congr_left
          intro k hk
          have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
          rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
        · rw [hre_succ] at hmid ⊢
          have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
               | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro k hik hkh e' hk
            have hkle : k < tr.length := by
              have := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
              omega
            have h0 := hmid k hik (by simp [tr']; omega) e' (by rwa [List.getElem?_append_left hkle])
            cases e' with
            | congestion _ c' =>
              intro hle pc' hpc'
              exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
            | _ => exact h0
          have hbase := hLossRec.2.2.2.2.1 i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid'
          rw [hre_end] at hbase
          refine le_trans (le_of_eq ?_) (le_trans hbase (maxSmssInRange_snoc_end_ge tr e i' hi'lt))
          simp only [tr', List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          have hsum_zero : ∀ (f : Nat → Nat), f tr.length = 0 →
              (([tr.length].filter (fun k => decide (i' < k ∧ k ≤ tr.length))).map f).sum = 0 := by
            intro f hf
            by_cases hc : i' < tr.length <;> simp [hc, hf]
          rw [hsum_zero _ (by
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, List.take_append_of_le_length (Nat.le_refl _),
              List.take_length]), Nat.add_zero]
          have hflt : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr
            intro k hk
            have hklt := List.mem_range.mp hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hklt
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt]
          congr 1
          apply List.map_congr_left
          intro k hk
          have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
          rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv0, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
          reactionEnd_le_snoc tr (.idleRestart t cv) hilt
        exact ⟨k, tk, cv0, pc, hik, by omega, by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_sent s n)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hss hep hmin
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hilt ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7)
        intro s0 n0 h0
        exact absurd h0 (hne_sent s0 n0)
    -- LocalAddressOk
    · intro i j y n hij hj
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent y n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j y n hij hj
      exact ⟨fun w o hi => h1 w o (by rwa [List.getElem?_append_left hilt] at hi),
        fun w o hi => h2 w o (by rwa [List.getElem?_append_left hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro r m' hr
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with h | h
      · exact hRetRoute r m' h
      · exact absurd h.symm (hne_recv r m')
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc_local hSendData trivial
    · exact forall_prefixes_snoc_local hSendAfter trivial
    · exact forall_prefixes_snoc_local hFinAfter trivial
    · exact forall_prefixes_snoc_local hAbortCall (fun _ => trivial)
    · exact forall_prefixes_snoc_local hRecvData trivial
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .abort)
      rw [List.getElem?_append_left hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [List.getElem?_append_left (by omega)], hrec,
          by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [List.getElem?_append_left (by omega)], hhard,
          by rwa [List.take_append_of_le_length (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr,
          by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩))))
    -- RefusedOk
    · exact forall_prefixes_snoc_local hRefused trivial
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .userClose)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti .close)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
            by rwa [List.getElem?_append_left hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
            by rwa [List.getElem?_append_left hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc_local hLossDet trivial
    · exact forall_prefixes_snoc_local hSynReq trivial
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
            by rwa [List.getElem?_append_left hklt],
            fun j hij hjk y n => by rw [List.getElem?_append_left (by omega)]; exact hns j hij hjk y n⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt],
            by rwa [List.getElem?_append_left hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .timeout)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt]⟩
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne_local hi (fun h => by cases h)
      rw [List.getElem?_append_left hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, y, n, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, y, n, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hact,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | urgent n =>
        obtain ⟨j, y, o, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        have hjlt : j < tr.length := by omega
        have hre_le := reactionEnd_le_snoc tr (.idleRestart t cv) hjlt
        exact ⟨j, y, o, hji, by omega,
          by rwa [List.getElem?_append_left hjlt], hact,
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          uOff, by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], h1, h2, h3, h4,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | excessiveRetransmission =>
        rw [List.take_append_of_le_length (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hact, hrstq,
          by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
    · exact timestampOfferOk_snoc (fun x m same => (hne_sent x m same).elim)
        (fun x m same => (hne_recv x m same).elim) hTsOffer
    · exact hChallenge.snoc_nonReceive hne_recv
    · exact hIsn.snoc_nonSend hne_sent
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r m' hi hact
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i r m' hi hact; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti cl)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoClosed i ti cl hi hfin; simp only [List.length_append, List.length_singleton]; omega
    · intro i r m' hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hilt
      exact ⟨k, tk, n, hik, by omega, by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_icmp ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hep ⊢
      obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hilt
      exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i r m' hi hrep
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hilt
      exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv0, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) i :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hilt
      exact ⟨k, tk, cv0, pc, hik, by omega, by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n r m' hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr j ≤ reactionEnd (tr ++ [Entry.idleRestart t cv]) j :=
        reactionEnd_le_snoc tr (.idleRestart t cv) hjlt
      exact ⟨k, hik, by omega, tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .timeout)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt])
      · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
          by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hilt],
          by rwa [TcpLayerTopTimersUserTimeout.inResponse_append_of_lt tr [e] hklt]⟩

private theorem entries_time_le_of_ev_time_le {M : Type} {t : Nat} :
    ∀ (xs : List (Ev M)), (∀ ev ∈ xs, ∀ ta, ev.time = some ta → ta ≤ t) →
      ∀ y ∈ entries xs, y.time ≤ t := by
  intro xs hxs y hy
  induction xs with
  | nil => simp [entries] at hy
  | cons x rest ih =>
    cases x with
    | entry e =>
      simp only [entries, List.mem_cons] at hy
      rcases hy with rfl | hrest
      · exact hxs (.entry y) List.mem_cons_self y.time rfl
      · exact ih (fun ev hev => hxs ev (List.mem_cons_of_mem _ hev)) hrest
    | dropped _ _ _ => exact ih (fun ev hev => hxs ev (List.mem_cons_of_mem _ hev)) hy
    | reset tx _ _ =>
      simp only [entries, List.mem_cons] at hy
      rcases hy with rfl | hrest
      · exact hxs (.reset tx _ _) List.mem_cons_self tx rfl
      · exact ih (fun ev hev => hxs ev (List.mem_cons_of_mem _ hev)) hrest

theorem hostReads_append_idleRestart
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {pre : List (Inc Msg)}
    {inc : Inc Msg} {nm : Nat} {t : Nat} (cv : CongestionVars)
    (reads : HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog l) cs)
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [inc])
    (times : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (live : ended inc.proto = false)
    (hstep : IdleRestartStepOk tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv)
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened) :
    let eIdle : Entry Msg := .idleRestart t cv
    let inc' := Inc.appendOwn inc [Ev.entry eIdle]
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog (l ++ esIdle))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry eIdle]) ∧
    inc'.Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log) inc'.start.isReopened ∧
    inc'.proto = inc.proto := by
  dsimp only
  have hmem : inc ∈ cs nm := by rw [last]; simp
  obtain ⟨net, hnet, hown, htrace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc hmem
  have ht_entries : ∀ y ∈ entries inc.log, y.time ≤ t :=
    entries_time_le_of_ev_time_le inc.log
      (TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
        (fun x hx ta hta => times (.conn nm x) (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_snoc_idleRestart cfgOf secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t cv htrace hno
    ht_entries hstep
  have hlog : entries (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).log =
      entries inc.log ++ [.idleRestart t cv] := by
    rw [appendOwn_entries]
    simp [entries]
  have hproto : (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).toConn.log =
        (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hlog]
    simp [proj, List.filterMap_append, Entry.event?]
  have hok' : (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).Ok cfgOf secret 0 tcpEndpointConfig := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro ev hev
      change ev ∈ inc.own ++ [Ev.entry (.idleRestart t cv)] at hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hown ev h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · rw [hlog]; exact htrace'
  have hreads' : HostReads cfgOf secret 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.idleRestart t cv)]))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry (.idleRestart t cv)]) := by
    rw [toHostLog_append]
    have hcl : toHostLog [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.idleRestart t cv)] =
        ([Entry.idleRestart t cv].map (TcpLayerTopTimersTickReads.tickTag inc.pair)).map (HostEv.conn nm) :=
      TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair [.idleRestart t cv]
    rw [hcl]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
      [.idleRestart t cv] times ?_ ?_ ?_ ?_ hok'
    · intro e he; obtain rfl := List.mem_singleton.mp he; rfl
    · intro e he; obtain rfl := List.mem_singleton.mp he; trivial
    · intro t0 hmem'; obtain h := List.mem_singleton.mp hmem'; cases h
    · intro hend
      change ended (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).proto = true at hend
      rw [hproto, live] at hend
      cases hend
  exact ⟨hreads', hok', by rw [hlog]; exact hno', hproto⟩

end EndpointTracePreservation

/-! ## 4. `RowMatchesInc`, `SlotInv`, `RowsInvPlus`, and `IdleRestartReceipt` -/

section ReceiptAndPlus

private theorem entry_idleRestart_quiet (t : Nat) (cv : CongestionVars) :
    TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.idleRestart (Message := Msg) t cv) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem congestionNow_snoc_idleRestart {M : Type} (tr : List (Entry M)) (t : Nat)
    (c : CongestionVars) :
    congestionNow (tr ++ [.idleRestart t c]) = some c := by
  simp [congestionNow, List.reverse_append]

/-- A restart after idle after a repair ends the repair's claim (`rowRepairHistory` reads a
later `.idleRestart` as it reads a loss or a timeout), so the history holds after it. -/
private theorem repairHist_append_idleRestart {Bf Rn : Type}
    {restarted : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat} {cv : CongestionVars}
    (hlog : entries inc'.log = entries inc.log ++ [.idleRestart t cv]) :
    rowRepairHistory restarted inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog]
  intro i x0 m0 _ hget _ hprem
  have hiL : i < (entries inc.log).length := lt_of_getElem?_snoc_ne_local hget (fun h => by cases h)
  exact False.elim (hprem (entries inc.log).length hiL (by simp) (.idleRestart t cv)
    (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl))

private theorem dupAcks_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    dupAcks a (tr ++ [.idleRestart t cv]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem lossEpisode_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    lossEpisode a (tr ++ [.idleRestart t cv]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem rtoRecoveryPoint_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (cv : CongestionVars) :
    rtoRecoveryPoint a (tr ++ [.idleRestart t cv]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem rtoAfter_snoc_idleRestart (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) :
    rtoAfter p a (tr ++ [.idleRestart t cv]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  have hp : proj (tr ++ [Entry.idleRestart (Message := Msg) t cv]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  simp only [hp, Bool.and_assoc, Bool.and_not_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem lastSend_snoc_idleRestart (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) (y : UInt32) :
    lastSend p a (tr ++ [.idleRestart t cv]) y = lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem inRecovery_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    inRecovery a (tr ++ [.idleRestart t cv]) = inRecovery a tr := by
  unfold inRecovery
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem rtoAtReaction_snoc_idleRestart (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (t : Nat) (cv : CongestionVars) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ [.idleRestart t cv]) j = rtoAtReaction p a tr j := by
  have hre : (Entry.idleRestart (Message := Msg) t cv).isReaction = true := rfl
  rcases reactionEnd_snoc_reaction_cases tr (.idleRestart t cv) hre hj with ⟨hlt, _⟩ | ⟨hend, hsucc⟩
  · exact TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt p a tr (.idleRestart t cv) hlt
  · unfold rtoAtReaction
    rw [hsucc, hend, show tr.length + 1 = (tr ++ [Entry.idleRestart t cv]).length by simp,
      List.take_length, List.take_length]
    exact congrArg RtoState.rto (rtoAfter_snoc_idleRestart p a tr t cv)

private theorem sentOnce_snoc_idleRestart (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.idleRestart t cv]) i s ↔ sentOnce a tr i s := by
  let e : Entry Msg := .idleRestart t cv
  have hproj : ∀ k ≤ tr.length, proj ((tr ++ [e]).take k) = proj (tr.take k) := fun k hk => by
    rw [List.take_append_of_le_length hk]
  constructor
  · intro h j hj hji z m hget hss y hy hout
    have hget' : (tr ++ [e])[j]? = some (.sent z m) := by rwa [List.getElem?_append_left hj]
    have hss' : streamSend a (proj ((tr ++ [e]).take j)) z.seg = true := by
      rwa [hproj j (Nat.le_of_lt hj)]
    refine h j (by simp; omega) hji z m hget' hss' y hy (fun l hl1 hl2 => ?_)
    have hl_le : l ≤ tr.length := Nat.le_trans hl2 (max_le (Nat.le_of_lt hi) (Nat.le_of_lt hj))
    rw [hproj l hl_le]
    exact hout l hl1 hl2
  · intro h j hj hji z m hget hss y hy hout
    have hjlt : j < tr.length := lt_of_getElem?_snoc_ne_local hget (fun h0 => by cases h0)
    rw [List.getElem?_append_left hjlt] at hget
    rw [hproj j (Nat.le_of_lt hjlt)] at hss
    refine h j hjlt hji z m hget hss y hy (fun l hl1 hl2 => ?_)
    have hl_le : l ≤ tr.length := Nat.le_trans hl2 (max_le (Nat.le_of_lt hi) (Nat.le_of_lt hjlt))
    rw [← hproj l hl_le]
    exact hout l hl1 hl2

private def idleRestartChangedParts : List Part := [.congestion, .cubic]

/-- An idle restart keeps every part of the row but the congestion and CUBIC state. -/
private theorem idleRestart_unchanged {B E : Type} {row restarted : conn.Conn B E}
    (hframe : IdleRestartFullFrame row restarted) :
    ∀ p, p ∉ idleRestartChangedParts → p.Same row restarted := by
  intro p hp
  cases p
  case congestion => exact absurd (by decide : Part.congestion ∈ idleRestartChangedParts) hp
  case cubic => exact absurd (by decide : Part.cubic ∈ idleRestartChangedParts) hp
  case repair => exact hframe.repair
  all_goals
    dsimp only [Part.Same]
    try rw [hframe.eq]
    repeat (first | exact rfl | apply And.intro)

/-- An idle restart keeps every row field `RowReads` reads outside `Part`. -/
private theorem idleRestart_xsame {B E : Type} {row restarted : conn.Conn B E}
    (hframe : IdleRestartFullFrame row restarted) :
    ∀ p, p ∉ ([] : List TcpLayerTopRowReads.XPart) → p.Same row restarted := by
  intro p _
  cases p <;> (dsimp only [TcpLayerTopRowReads.XPart.Same]; rw [hframe.eq])

private def idleRestartKept : List Obs :=
  [.closures, .names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns,
   .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall,
   .pfx, .ecnF, .karnF, .pathRoom, .ackAllowance, .listenCarried, .settingsRead, .probeLatch,
   .newest]

private theorem idleRestart_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cv : CongestionVars)
    (started : phase inc.agreed inc.proto ≠ .start)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.idleRestart t cv]) inc.start.isReopened) :
    let eIdle : Entry Msg := .idleRestart t cv
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    ∀ o ∈ idleRestartKept, o.Kept nm l inc (l ++ esIdle) [Ev.entry eIdle] := by
  dsimp only
  set eIdle : Entry Msg := .idleRestart t cv
  set es : List (Entry Msg) := [eIdle]
  have hentries : entries (Inc.appendOwn inc [Ev.entry eIdle]).log = entries inc.log ++ es := by
    rw [appendOwn_entries]
    simp [entries, es]
  have hproto : (Inc.appendOwn inc [Ev.entry eIdle]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry eIdle]).toConn.log = (Inc.appendOwn inc [Ev.entry eIdle]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hentries]
    simp [es, eIdle, proj, List.filterMap_append, Entry.event?]
  have hnoOpen : ∀ ev ∈ ([Ev.entry eIdle] : List (Ev Msg)), ev.isOpen = false := by
    intro ev hev
    obtain rfl := List.mem_singleton.mp hev
    rfl
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact entry_idleRestart_quiet t cv
  have hstall_q : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨entry_idleRestart_quiet t cv,
      (fun _ _ h => by dsimp only [eIdle] at h; cases h),
      (fun _ _ h => by dsimp only [eIdle] at h; cases h),
      (fun _ _ _ h => by dsimp only [eIdle] at h; cases h)⟩
  have hlisten_q : ∀ e ∈ es, (∀ t0 c0, e ≠ Entry.user t0 c0) ∧
      (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨(fun _ _ h => by dsimp only [eIdle] at h; cases h), (fun _ hev => by cases hev)⟩
  have hnoSet : ∀ e ∈ es, e.setting = false := fun e he => by
    obtain rfl := List.mem_singleton.mp he; rfl
  have hfold_inert : ∀ {β : Type} (f : β → List (Entry Msg) × Entry Msg → β) (init : β),
      (∀ p acc, f acc (p, eIdle) = acc) →
      (prefixes (entries inc.log ++ es)).foldl f init = (prefixes (entries inc.log)).foldl f init :=
    fun f init h => TcpLayerTopTimersTickRtoRmiLog.foldl_prefixes_append_inert f init (entries inc.log) es
      (fun e he => by obtain rfl := List.mem_singleton.mp he; exact h)
  have hlast_eq : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ es) f = lastCall (entries inc.log) f := fun f => by
    simp [lastCall, es, eIdle, List.reverse_append, List.filterMap_append]
  have hany_eq : ∀ (g : Entry Msg → Bool), g eIdle = false →
      (entries inc.log ++ es).any g = (entries inc.log).any g := fun g hg => by
    simp [es, List.any_append, hg]
  have hproj_eq : proj (entries inc.log ++ es) = proj (entries inc.log) := by
    rw [TcpLayerTopDataRfc.proj_append]
    simp [es, eIdle, proj, Entry.event?]
  intro o ho
  cases o
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one trivial
  all_goals first
    | exact False.elim ((by decide : _ ∉ idleRestartKept) ho)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case probeLatch => exact id
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append]
    exact fun _ member => TcpLayerTopTimersTickLogParts.names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append,
      show [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle] =
        [eIdle].map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) from rfl,
      TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
    apply TcpLayerTopTimersTickLogParts.awaitsAt_append_conns
    intro tag member
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
    obtain rfl := List.mem_singleton.mp he
    rfl
  case live =>
    refine ⟨id, id, id, ?_, ?_⟩
    · rw [hany_eq Entry.abortCall rfl]
      exact id
    · unfold connectionLive
      rw [hany_eq Entry.openCall rfl, hproj_eq]
      exact id
  case obl => exact fun _ => obligations
  case bytesSent => exact fun _ => trivial
  case calls =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listening
      rw [hlast_eq, hproj_eq]
    · rw [appendOwn_log]
      exact TcpLayerTopTimersTickReads.listens_append_noOpen _ _ hnoOpen
    · exact hany_eq Entry.closeCall rfl
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, settingsNow, Settings.read_append,
        Settings.read_of_noSettings _ _ hnoSet, hlast_eq, and_self, trivial]
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold sendStream; simp [es, eIdle, List.filterMap_append]
    · unfold written sendStream; simp [es, eIdle, List.filterMap_append]
    · exact TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed es (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [eIdle] at h; cases h)
    · unfold receivedStream; simp [es, eIdle, List.filterMap_append]
    · unfold urgentEndOffset
      rw [show es = [eIdle] from rfl, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
      rfl
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case rto =>
    exact ⟨rtoAfter_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv,
      fun y => lastSend_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv y⟩
  case stall =>
    refine ⟨by rw [hproj_eq], fun y hout => ?_⟩
    obtain ⟨_, hstall, _, _⟩ := TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
      inc.agreed y t es (entries inc.log) hstall_q hout
    exact ⟨hstall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
        (entries inc.log) hstall_q hout, fun k hss =>
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet inc.agreed _ es y k hstall_q hout
        hss⟩
  case pfx => exact ⟨es, rfl⟩
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries, hproto] at h ⊢
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h hft
    have hsn_s : sentNew inc.agreed (entries inc.log ++ [eIdle]) = sentNew inc.agreed (entries inc.log) :=
      TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed [eIdle] (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [eIdle] at h; cases h)
    have hlro : lastReductionOffset inc.agreed (entries inc.log ++ [eIdle]) =
        lastReductionOffset inc.agreed (entries inc.log) := by
      unfold lastReductionOffset
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hred_imp : reducedThisWindow inc.agreed (entries inc.log) = true →
        reducedThisWindow inc.agreed (entries inc.log ++ [eIdle]) = true := by
      intro hred
      unfold reducedThisWindow at hred ⊢
      rw [hproj_eq, hsn_s, hlro]
      exact hred
    refine ⟨e1, e2, e3, e4, e5, e6, fun hred => hred_imp (e7 hred), ?_, ?_⟩
    · intro hntw i x m hi hact hece hmay hred c hc hcw hmid
      have hilt : i < (entries inc.log).length :=
        lt_of_getElem?_snoc_ne_local hi (fun h0 => by dsimp only [eIdle] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
      have hmid' : ∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
          (e'.ecnHoldExpiry? = none) :=
        fun j hij hjl e' hj => hmid j hij (by simp; omega) e' (by rwa [List.getElem?_append_left hjl])
      obtain ⟨h1, h2⟩ := e8 hntw i x m hi hact hece hmay hred c hc hcw hmid'
      refine ⟨h1, ?_⟩
      rw [rtoAtReaction_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv hilt]
      exact h2
    · rw [hlro, hsn_s]
      exact ⟨e9, e10.1, fun g off hoff => by
        rw [hlro] at hoff
        rw [hsn_s]
        exact e10.2 g off hoff⟩
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries] at h ⊢
    obtain ⟨k1, k2, k3⟩ := h hft
    refine ⟨fun ha => ?_, fun hst hna i s n hi hget hss honce y hy1 hy2 hocc => ?_,
      fun hk3a => k3 hk3a⟩
    · obtain ⟨h1, h2, i, s, n, hi, hget, hs_at, hss, honce, hocc⟩ := k1 ha
      refine ⟨h1, h2, i, s, n, by simp; omega, by rwa [List.getElem?_append_left hi], hs_at,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt hi)],
        (sentOnce_snoc_idleRestart inc.agreed (entries inc.log) t cv hi s).mpr honce, hocc⟩
    · have hilt : i < (entries inc.log).length :=
        lt_of_getElem?_snoc_ne_local hget (fun h0 => by dsimp only [eIdle] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
      have honce0 := (sentOnce_snoc_idleRestart inc.agreed (entries inc.log) t cv hilt s).mp honce
      rcases k2 hst hna i s n hilt hget hss honce0 y hy1 hy2 hocc with
        ⟨k, tk, rk, hik, hklt, hkt⟩ | ⟨k, e', hik, hklt, hke, hmat⟩
      · exact Or.inl ⟨k, tk, rk, hik, by simp; omega, by rwa [List.getElem?_append_left hklt]⟩
      · exact Or.inr ⟨k, e', hik, by simp; omega, by rwa [List.getElem?_append_left hklt],
          by rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)]⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
  case listenCarried =>
    rw [TcpLayerTopFrame.appendOwn_log]
    exact TcpLayerTopTimersTickRtoRmiLog.listenCarried_append inc.agreed es inc.log started hlisten_q
  case settingsRead =>
    exact TcpLayerTopInv.settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) es hnoSet

theorem rowMatchesInc_after_idleRestart {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s i row)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (four : HasFourTuple row.state) (noTw : row.state ≠ .TimeWait)
    (noSs : row.state ≠ .SynSent) (noSr : row.state ≠ .SynReceived)
    (mssBound : row.congestion.mss.val ≤ 65535)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (true, restarted))
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.idleRestart now.val
        ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩])
      inc.start.isReopened) :
    let cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
      restarted.congestion.mss.val⟩
    let nm := slotRecordId i row
    let eIdle : Entry Msg := .idleRestart now.val cv
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    let inc' := Inc.appendOwn inc [Ev.entry eIdle]
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ esIdle) nm restarted inc' := by
  dsimp only
  set cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
    restarted.congestion.mss.val⟩
  set nm := slotRecordId i row
  set eIdle : Entry Msg := .idleRestart now.val cv
  set esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
  set inc' := Inc.appendOwn inc [Ev.entry eIdle]
  have hstarted : phase inc.agreed inc.proto ≠ .start := by
    rw [hrm.phase_eq]
    cases hst : row.state with
    | Closed | Listen => rw [hst] at four; exact absurd four (by simp [HasFourTuple])
    | SynSent => exact (noSs hst).elim
    | SynReceived => exact (noSr hst).elim
    | TimeWait => exact (noTw hst).elim
    | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp [rowPhase, hst]
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted now mssBound hrun
  have unchanged := idleRestart_unchanged hframe
  have kept := idleRestart_log_kept nm l inc now.val cv hstarted hno'
  have bounds := rowBounds_of_rowsInv hRows hslot
  refine rowMatchesInc_frame hrm bounds idleRestartChangedParts unchanged idleRestartKept kept ?_
  frame_rest
  case ack_owed_read =>
    exact ackOwedRead_of_kept hrm bounds (unchanged .state (by decide)) (unchanged .ackOwed (by decide))
      (kept _ (by decide)) (kept _ (by decide)) (by simp [entries, AckSend, eIdle])
  case listen_sync =>
    intro hlisten
    rw [unchanged .state (by decide)] at hlisten
    rw [hlisten] at four
    exact absurd four (by simp [HasFourTuple])
  case cubic_sync =>
    intro _ _ active
    obtain ⟨previous, reno⟩ := hframe.active_epoch active
    have cubic := (hrm.cubic_sync four noTw previous).2.1
    rw [reno] at cubic
    cases cubic
  case cong_sync =>
    intro _ hest'
    have hent : entries inc'.log = entries inc.log ++ [eIdle] := by
      rw [appendOwn_entries]; simp [entries, eIdle]
    have hproto : inc'.proto = inc.proto := by
      unfold Conn.proto
      rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
      rw [show entries inc'.log = entries inc.log ++ [eIdle] from hent]
      simp [eIdle, proj, List.filterMap_append, Entry.event?]
    have hagr : inc'.agreed = inc.agreed := rfl
    have hest : established inc.agreed inc.proto = true := by
      rwa [hagr, hproto] at hest'
    obtain ⟨_, hm1, hm2, hda1, hda2, hrec1, hrec2, hep, hrto,
        hhas, hlast, hcongH⟩ := hrm.cong_sync four hest
    have hmss_eq : restarted.congestion.mss = row.congestion.mss := hframe.mss
    have hrec_eq : restarted.congestion.recovery = row.congestion.recovery := hframe.recovery
    have hrecpt_eq : restarted.congestion.recover = row.congestion.recover := hframe.recover
    have hdup_eq : restarted.congestion.duplicate_acks = row.congestion.duplicate_acks := hframe.duplicate_acks
    have hre_eq : restarted.congestion.round_end = row.congestion.round_end := hframe.round_end
    have hlog_eq : entries inc'.log = entries inc.log ++ [eIdle] := hent
    have hquiet : ∀ e ∈ [eIdle], TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := fun e he => by
      obtain rfl := List.mem_singleton.mp he; exact entry_idleRestart_quiet now.val cv
    have hcn_after : congestionNow (entries inc'.log) = some cv := by
      rw [hlog_eq]; exact congestionNow_snoc_idleRestart (entries inc.log) now.val cv
    have hdup_after : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact dupAcks_snoc_idleRestart _ _ now.val cv
    have hrec_after : inRecovery inc'.agreed (entries inc'.log) = inRecovery inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact inRecovery_snoc_idleRestart _ _ now.val cv
    have hep_after : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact lossEpisode_snoc_idleRestart _ _ now.val cv
    have hrto_after : rtoRecoveryPoint inc'.agreed (entries inc'.log) = rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact rtoRecoveryPoint_snoc_idleRestart _ _ now.val cv
    refine ⟨⟨cv, hcn_after, rfl, rfl, rfl⟩,
      by rw [hframe.agreed, hmss_eq]; exact hm1,
      by rw [hframe.agreed, hframe.ends, hmss_eq]; exact hm2,
      by rw [hdup_eq, hdup_after]; exact hda1,
      fun h => by rw [hdup_eq] at h; rw [hdup_eq, hdup_after]; exact hda2 h,
      by rw [hrec_eq, hrec_after, hep_after]; exact hrec1,
      fun h => by rw [hrec_after] at h; rw [hep_after]; exact hrec2 h,
      fun ep' hep' => ?_,
      ⟨fun hne => by rw [hframe.send, hrecpt_eq]; exact hrto.1 (by rwa [hrto_after] at hne),
        fun rp hrp => by rw [hframe.send, hrecpt_eq]; exact hrto.2 rp (by rwa [hrto_after] at hrp)⟩,
      by rw [hframe.eq, hproto]; exact hhas,
      fun r hr => by rw [hframe.eq]; exact hlast r (by rwa [hproto] at hr),
      ?_⟩
    · rw [hep_after] at hep'
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hep ep' hep'
      rw [hframe.send, hframe.send_cold, hrecpt_eq, hagr, hlog_eq]
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [eIdle])
        (fun e he s n h => by
          obtain rfl := List.mem_singleton.mp he
          dsimp only [eIdle] at h
          cases h)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at hcongH ⊢
      dsimp only at hcongH ⊢
      obtain ⟨hprev, havoid, hrepH⟩ := hcongH
      refine ⟨?_, ?_, repairHist_append_idleRestart hlog_eq⟩
      · change match (lossEpisode inc'.agreed (entries inc'.log)).2 with
          | none => restarted.send_cold.prev_loss_end = 0#u64
          | some w =>
              restarted.send_cold.prev_loss_end ≠ 0#u64 ∧
              UInt32.ofNat restarted.send_cold.prev_loss_start.val = w.start ∧
              UInt32.ofNat restarted.send_cold.prev_loss_end.val = w.windowEnd ∧
              restarted.send_cold.prev_loss_start.val < restarted.send_cold.prev_loss_end.val ∧
              ((lossEpisode inc'.agreed (entries inc'.log)).1 = none →
                restarted.send.una.val < restarted.send_cold.prev_loss_end.val) ∧
              restarted.send_cold.prev_loss_end.val - restarted.send_cold.prev_loss_start.val < 2147483648 ∧
              restarted.send_cold.prev_loss_start.val - restarted.send.una.val < 2147483648 ∧
              restarted.send_cold.prev_loss_end.val - restarted.send.una.val < 2147483648
        rw [hep_after, hframe.send, hframe.send_cold]
        exact hprev
      · intro k s0 n0 hk hget hss_s y hy1 hy2 hocc hstay
        have hkL : k < (entries inc.log).length := by
          rw [hlog_eq] at hk hget
          exact lt_of_getElem?_snoc_ne_local hget (fun h => by dsimp only [eIdle] at h; cases h)
        rw [hlog_eq, List.getElem?_append_left hkL] at hget
        rw [hlog_eq, hagr, List.take_append_of_le_length (Nat.le_of_lt hkL)] at hss_s
        rw [hframe.send] at hy1 hy2
        rw [hlog_eq, hagr] at hstay
        have hcold := havoid k s0 n0 hkL hget hss_s y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        have sums := TcpLayerTopTimersTickRtoRmiLog.avoidance_sum_snoc_zero inc.agreed (entries inc.log)
          eIdle k (by dsimp only [eIdle])
        rw [hlog_eq, hagr]
        dsimp only at sums
        constructor
        · intro hre_le
          have oldBeyond : row.congestion.round_end.val ≤ y := by rwa [hre_eq] at hre_le
          refine Eq.trans ?_ (hcold.1 oldBeyond)
          convert sums using 1 <;>
            (congr 1
             apply List.map_congr_left
             intro j _
             clear havoid hcold sums hrepH hprev hhas hlast hrto hep hrm hRows hrun
             split <;> split <;> simp_all)
        · intro hre_lt
          have oldBefore : y < row.congestion.round_end.val := by rwa [hre_eq] at hre_lt
          have hmax_le : maxSmssInRange (entries inc.log) k ((entries inc.log).length - 1) ≤
              maxSmssInRange (entries inc.log ++ [eIdle]) k ((entries inc.log ++ [eIdle]).length - 1) := by
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
            exact maxSmssInRange_snoc_end_ge (entries inc.log) eIdle k hkL
          refine Nat.le_trans ?_ ((hcold.2 oldBefore).trans hmax_le)
          apply Nat.le_of_eq
          convert sums using 1 <;>
            (congr 1
             apply List.map_congr_left
             intro j _
             clear havoid hcold sums hmax_le hrepH hprev hhas hlast hrto hep hrm hRows hrun
             split <;> split <;> simp_all)

theorem slotInv_after_idleRestart {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row restarted : conn.Conn Bf Rn}
    {pre : List (Inc Msg)} {inc inc' : Inc Msg} {cv : CongestionVars}
    (hold : SlotInv laws config key cs l clk ro ao i row)
    (four : HasFourTuple row.state) (noTw : row.state ≠ .TimeWait)
    (noSs : row.state ≠ .SynSent) (noSr : row.state ≠ .SynReceived)
    (hcs : cs (slotRecordId i row) = pre ++ [inc])
    (hcs' : cs' = TcpLayerTopTimersTickReads.csAppend cs (slotRecordId i row) pre inc
      [Ev.entry (.idleRestart clk.val cv)])
    (hinc' : inc' = Inc.appendOwn inc [Ev.entry (.idleRestart clk.val cv)])
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok (true, restarted))
    (_hcv : cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i row) inc.pair (.idleRestart clk.val cv)])
      (slotRecordId i row) restarted inc')
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened) :
    SlotInv laws config key cs'
      (l ++ [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i row) inc.pair (.idleRestart clk.val cv)])
      clk ro ao i restarted := by
  have hm_bound := ((hold.connected four).congestion_wf).1
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted clk hm_bound hrun
  set nm := slotRecordId i row
  set esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.idleRestart clk.val cv)]
  have hid_eq : slotRecordId i restarted = nm := by dsimp only [nm]; unfold slotRecordId; rw [hframe.generation]
  have hgetLast : (cs' nm).getLast? = some inc' := by
    have hcsnm : cs' nm = pre ++ [inc'] := by
      rw [hcs', hinc']
      simp [TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
        TcpLayerTopFrame.Inc.appendOwn]
    rw [hcsnm, List.getLast?_concat]
  have hback : ∀ inc0, ActiveAt laws cs' (l ++ esIdle) i restarted inc0 →
      inc0 = inc' ∧ ActiveAt laws cs l i row inc := by
    intro inc0 ⟨hlive0, hlast0, hrm0⟩
    rw [hid_eq, hgetLast] at hlast0
    obtain rfl := Option.some.inj hlast0
    have hlive : row.state ≠ .Closed := fun hc => by rw [hc] at four; exact absurd four (by simp [HasFourTuple])
    have hlast : (cs nm).getLast? = some inc := by rw [hcs]; simp
    have hft := hold.slot_wf.connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, inc_old, hlast_old, hrm_old, _⟩ := hft four
    rw [hlast] at hlast_old
    obtain rfl := Option.some.inj hlast_old
    exact ⟨rfl, hlive, hlast, hrm_old⟩
  have hlog' : entries inc'.log = entries inc.log ++ [.idleRestart clk.val cv] := by
    rw [hinc', appendOwn_entries]; simp [entries]
  have hproto' : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
    rw [show entries inc'.log = entries inc.log ++ [.idleRestart clk.val cv] from hlog']
    simp [proj, List.filterMap_append, Entry.event?]
  have hagr' : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hcong_wf : CongestionWf restarted.congestion restarted.cc.cubic := by
    have hwf := (hold.connected four).congestion_wf
    exact ⟨by rw [hframe.mss]; exact hwf.1,
      by rw [hframe.recover]; exact hwf.2.1,
      by rw [hframe.recover]; exact hwf.2.2⟩
  refine
    { row_now_le := by rw [hframe.now]; exact hold.row_now_le
      row_ecn_hold_clock := hold.row_ecn_hold_clock.of_frame (by rw [hframe.state])
        (fun h => by rw [hframe.ecn] at h; exact h) (by rw [hframe.timers]) le_rfl
      row_fresh_isn := by
        rw [hframe.eq]
        exact hold.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (Nat.le_refl _)
      reports_owed_sound := fun h0 => by rw [hframe.reports]; exact hold.reports_owed_sound h0
      advice_owed_sound := fun h0 => by rw [hframe.retrans]; exact hold.advice_owed_sound h0
      cold_mask_sound := by
        obtain ⟨c1, c2⟩ := hold.cold_mask_sound
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hframe.cold_mask]; apply c1
          simpa only [coldTx, hframe.cold_mask, hframe.tos, hframe.hop_limit, hframe.state,
            hframe.ecn, hframe.agreed, hframe.recovery, hframe.send, hframe.early,
            hframe.settings, hframe.send_cold] using h
        · rw [hframe.cold_mask]; apply c2
          simpa only [coldRx, hframe.cold_mask, hframe.send_cold, hframe.recovery, hframe.sacked,
            hframe.reopen, hframe.retrans, hframe.ecn, hframe.agreed, hframe.settings,
            hframe.recv_cold] using h
      live_no_reset := fun hlive => by
        rw [hframe.reset]; exact hold.live_no_reset (by rw [← hframe.state]; exact hlive)
      live_no_close_report := fun hlive => by
        rw [hframe.reports]; exact hold.live_no_close_report (by rw [← hframe.state]; exact hlive)
      est_fin_none := fun hest => by
        rw [hframe.send]; exact hold.est_fin_none (by rw [← hframe.state]; exact hest)
      est_recv_fin := fun hest => by
        rw [hframe.recv]; exact hold.est_recv_fin (by rw [← hframe.state]; exact hest)
      rx_shift_eq := by rw [hframe.recv_buffer]; exact hold.rx_shift_eq
      retrans_limits_wf := by rw [hframe.retrans]; exact hold.retrans_limits_wf
      syn_una_iss_sync := fun hft => by
        rw [hframe.state, hframe.send]; exact hold.syn_una_iss_sync (by rw [← hframe.state]; exact hft)
      ts_offset_sync := fun hft => by
        rw [hframe.ends, hframe.send_cold]
        exact hold.ts_offset_sync (by rw [← hframe.state]; exact hft)
      receive_shift_sync := fun hft => by
        rw [hframe.state, hframe.agreed]
        exact hold.receive_shift_sync (by rw [← hframe.state]; exact hft)
      pre_sync_clean := by
        rw [hframe.state, hframe.recv, hframe.recv_buffer, hframe.send, hframe.agreed, hframe.early]
        exact hold.pre_sync_clean
      send_max_le_buf := fun hft => by
        simpa only [textStart, hframe.send, hframe.send_buffer] using
          hold.send_max_le_buf (by rw [← hframe.state]; exact hft)
      slot_wf := by
        have w1 := hold.slot_wf.recv_ring
        have w2 := hold.slot_wf.send_ring
        have w3 := hold.slot_wf.recv_storage
        have w4 := hold.slot_wf.send_storage
        have w5 := hold.slot_wf.early_rows
        have w6 := hold.slot_wf.sacked_rows
        have w7 := hold.slot_wf.sack_board
        have w8 := hold.slot_wf.early_runs
        have w9 := hold.slot_wf.ack_delay_le
        have w10 := hold.slot_wf.challenge_le
        have w11 := hold.slot_wf.keep_alive_ms_ok
        have w12 := hold.slot_wf.user_timeout_ms_ok
        have w13 := hold.slot_wf.idle_off_iff
        have w14 := hold.slot_wf.closed
        have w15 := hold.slot_wf.listener
        have w16 := hold.slot_wf.connected
        refine ⟨by rw [hframe.recv_buffer]; exact w1,
          by rw [hframe.send_buffer]; exact w2,
          by rw [hframe.recv_buffer]; exact w3,
          by rw [hframe.send_buffer]; exact w4,
          by rw [hframe.early]; exact w5,
          by rw [hframe.sacked]; exact w6,
          ?_,
          by rw [hframe.early, hframe.recv, hframe.recv_buffer]; exact w8,
          by rw [hframe.ack_delay_ms]; exact w9,
          by rw [hframe.challenge, hframe.settings]; exact w10,
          by rw [hframe.keep_alive_ms]; exact w11,
          by rw [hframe.user_timeout_ms]; exact w12,
          by rw [hframe.idle, hframe.keep_alive_ms, hframe.user_timeout_ms]; exact w13,
          fun hc => by rw [hframe.state] at hc; exact (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim,
          fun hl => by rw [hframe.state] at hl; exact (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim,
          fun hft => ?_⟩
        · simpa only [TcpLayerSackInv.SackBoardInv, hframe.sacked, hframe.send] using w7
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17, a18, a19, a20, a21, a22, a23, a24, a25, _, a27, a28, a29,
            _, _, _, gen⟩ := w16 (by rw [← hframe.state]; exact hft)
          refine ⟨by rw [hframe.send]; exact a1, by rw [hframe.send]; exact a2,
            by rw [hframe.send]; exact a3, by rw [hframe.send]; exact a4,
            by rw [hframe.send]; exact a5,
            slotSpan_of_eqs a6 hframe.send (by rw [hframe.eq]) (by rw [hframe.eq]),
            by rw [hframe.send]; exact a7, by rw [hframe.send]; exact a8,
            by rw [hframe.agreed]; exact a9, by rw [hframe.agreed]; exact a10,
            by rw [hframe.recv]; exact a11, by rw [hframe.recv]; exact a12,
            by rw [hframe.recv]; exact a13, by rw [hframe.recv]; exact a14,
            by rw [hframe.recv, hframe.agreed]; exact a15, by rw [hframe.recv]; exact a16,
            by rw [hframe.rtt_config]; exact a17, by rw [hframe.rtt]; exact a18,
            by rw [hframe.rtt]; exact a19, by rw [hframe.rtt]; exact a20,
            by rw [hframe.keep_alive_from, hframe.now]; exact a21,
            by rw [hframe.retrans, hframe.now]; exact a22,
            by rw [hframe.outstanding_since, hframe.now]; exact a23,
            by rw [hframe.last_heard, hframe.now]; exact a24,
            by simpa only [TxChecksumAndMtuOk, hframe.agreed, hframe.ends, hframe.send_cold,
              hframe.tx_base_sum, hframe.tx_max_len] using a25,
            hcong_wf,
            by simpa only [textStart, hframe.send, hframe.send_buffer] using a27,
            by rw [hframe.recv, hframe.recv_buffer]; exact a28,
            by rw [hframe.retrans, hframe.now]; exact a29,
            inc', by rw [hid_eq]; exact hgetLast, by rw [hid_eq]; exact hrm',
            by rw [hframe.generation]; exact gen⟩
      reopen_saved_sync := fun inc0 ha htw => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        obtain ⟨hst, _⟩ := hold.reopen_saved_sync inc ha_old (by rw [← hframe.reopen]; exact htw)
        exact (noSr hst).elim
      rto_floor := fun inc0 ha hf => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [hframe.timers, hframe.now, hframe.rtt] using
          hold.rto_floor inc ha_old (by rw [← hframe.timers]; exact hf)
      persist_floor := fun inc0 ha hf => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [hframe.timers, hframe.now] using
          hold.persist_floor inc ha_old (by rw [← hframe.timers]; exact hf)
      persist_at_una := fun inc0 ha => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [PersistWake, hframe.timers, hframe.send, hframe.agreed, hframe.now] using
          hold.persist_at_una inc ha_old
      time_wait_exact := fun inc0 ha htw => by
        rw [hframe.state] at htw
        exact (noTw htw).elim
      time_wait_only := fun hntw => by
        have htw_far : restarted.incarnation.tw_at_far = row.incarnation.tw_at_far := hframe.tw_at_far
        rw [hframe.timers, htw_far]
        exact hold.time_wait_only (by rw [← hframe.state]; exact hntw)
      user_timeout_valid := fun hne => by
        rw [hframe.user_timeout_ms, hframe.state, hframe.send, hframe.keep_alive_ms, hframe.probes_unanswered]
        exact hold.user_timeout_valid (by rw [← hframe.user_timeout_at]; exact hne)
      idle_positive_and_eligible := fun hne => by
        obtain ⟨h1, t_arm, h2, h3⟩ :=
          hold.idle_positive_and_eligible (by rw [← hframe.timers]; exact hne)
        refine ⟨?_, t_arm, by rw [hframe.now]; exact h2, by rw [hframe.timers]; exact h3⟩
        simpa only [IdleEligibleOrUserTimeoutActive, hframe.state, hframe.idle, hframe.keep_alive_at,
          hframe.keep_alive_owed, hframe.user_timeout_at, hframe.probe_answered, hframe.keep_alive_ms,
          hframe.user_timeout_ms, hframe.send, hframe.probes_unanswered] using h1
      idle_deadlines_exact := by
        simpa only [hframe.timers, hframe.state, hframe.rtt, hframe.probe_answered,
          hframe.keep_alive_at, hframe.user_timeout_at, hframe.keep_alive_ms, hframe.user_timeout_ms,
          hframe.keep_alive_owed, hframe.idle, keepAliveDeadline, userTimeoutDeadline, KaOwedDue,
          hframe.keep_alive_from, hframe.last_keep_alive, hframe.outstanding_since, hframe.last_heard, hframe.send,
          hframe.retrans, hframe.probes_unanswered, hframe.now] using hold.idle_deadlines_exact
      rtt_min_floor := by rw [hframe.rtt_config]; exact hold.rtt_min_floor
      timers_wake_eq := by rw [hframe.timers]; exact hold.timers_wake_eq
      owed_conn_replies := fun inc0 ha hne => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at hne
        simpa only [RowReadyOrDeferred, hframe.owes, hframe.cold_mask] using
          hold.owed_conn_replies inc ha_old hne
      active_open_syn_due := fun inc0 ha hss => by
        rw [hframe.state] at hss; exact (noSs hss).elim
      ack_deadline_armed := fun inc0 idx rx ha hget hneed hnoack => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hproto'] at hget
        rw [hagr', hproto'] at hneed hnoack
        obtain ⟨h1, h2, h3, h4⟩ := hold.ack_deadline_armed inc idx rx ha_old hget hneed
          (fun k tx hk htx => hnoack k tx hk htx)
        refine ⟨by rw [hframe.state]; exact h1, by rw [hframe.state]; exact h2,
          by rw [hframe.state]; exact h3, ?_⟩
        rcases h4 with h4a | ⟨ha1, ha2, h4b | h4c⟩ | h4d
        · exact Or.inl (by simpa only [hframe.ack_owed, hframe.owes] using h4a)
        · exact Or.inr (Or.inl ⟨by rw [hframe.ack_owed]; exact ha1,
            by rw [hframe.cold_mask]; exact ha2,
            Or.inl (by rw [hid_eq]; exact TcpLayerTopRecoverable.ackDeferredBelow_append_right h4b)⟩)
        · exact Or.inr (Or.inl ⟨by rw [hframe.ack_owed]; exact ha1,
            by rw [hframe.cold_mask]; exact ha2, Or.inr h4c⟩)
        · exact Or.inr (Or.inr (by simpa only [hframe.timers] using h4d))
      unacked_rto_armed := fun inc0 t0 ha heo => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at heo
        simpa only [hframe.send, RowReadyOrDeferred, hframe.owes, hframe.cold_mask, hframe.timers,
          hframe.rtt, RtoProgressClock, hframe.ecn] using hold.unacked_rto_armed inc t0 ha_old heo
      unacked_retransmit_armed := fun inc0 ha hlt => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [hframe.send, hframe.timers, hframe.rtt, RtoProgressClock, hframe.ecn,
          RowReadyOrDeferred, hframe.owes, hframe.cold_mask, hframe.state] using
          hold.unacked_retransmit_armed inc ha_old (by rw [← hframe.send]; exact hlt)
      zwp_armed := fun inc0 b ha hpaw hlen => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at hpaw
        simpa only [hframe.send, hframe.send_buffer, RowReadyOrDeferred, hframe.owes,
          hframe.cold_mask, hframe.timers, hframe.rtt, RtoProgressClock, hframe.ecn] using
          hold.zwp_armed inc b ha_old hpaw (by rw [← hframe.send_buffer]; exact hlen)
      fin_queued_progress := fun inc0 ha hfin => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, TcpLayerTopInv.QueuedOutputTimer,
          TcpLayerTopInv.QueuedTimerArmed, hframe.owes, hframe.cold_mask, hframe.send,
          hframe.timers, hframe.rtt, hframe.ecn] using
          hold.fin_queued_progress inc ha_old (by rw [← hframe.send]; exact hfin)
      fin_queued_ready := fun inc0 ha hfin huna hlen hfree => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, hframe.owes, hframe.cold_mask] using
          hold.fin_queued_ready inc ha_old (by rw [← hframe.send]; exact hfin)
            (by rw [← hframe.send]; exact huna) (by rw [← hframe.send_buffer]; exact hlen)
            (by rw [hframe.eq] at hfree; exact hfree)
      unsent_progress := fun inc0 ha hft hns hlen huna => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, TcpLayerTopInv.QueuedOutputTimer,
          TcpLayerTopInv.QueuedTimerArmed, hframe.owes, hframe.cold_mask, hframe.timers,
          hframe.rtt, hframe.ecn] using hold.unsent_progress inc ha_old
            (by rw [← hframe.state]; exact hft) (by rw [← hframe.state]; exact hns)
            (by rw [← hframe.send_buffer]; exact hlen) (by rw [← hframe.send]; exact huna)
      pending_reset_tracked := fun hnr => by
        rw [hframe.owes]; exact hold.pending_reset_tracked (by rw [← hframe.reset]; exact hnr)
      pending_report_pullable := fun inc0 ha hneg => by
        obtain ⟨rfl, _⟩ := hback inc0 ha
        exact (hneg hno').elim }

theorem idleRestart_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {plan : output.Plan} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s i row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (hclk : s.clock = TcpLayerStepClock.effNow s now)
    (hplan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerStepClock.effNow s now) =
        ok (true, restarted))
    (hcnt : TcpLayerTopRowReads.ClosingNoText row)
    (hsendLe : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopRowRecovery.LastSendLe row inc) :
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (TcpLayerStepClock.effNow s now).val esIdle ∧
      OnTime r l esIdle (TcpLayerStepClock.effNow s now).val
        (TcpLayerStepClock.effNow s now).val ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        ∃ cv, cs' (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++
          [Inc.appendOwn inc [Ev.entry (.idleRestart s.clock.val cv)]] ∧
          cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩) := by
  dsimp only
  obtain ⟨four, noTw, noSs, noSr⟩ := plan_text_pos_open_state
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row plan hplan hpos
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot
  have hft := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw_bnd, _, _, _,
    inc, hlast, hrm, _⟩ := hft four
  have mssBound : row.congestion.mss.val ≤ 65535 := hcw_bnd.1
  have hrun_clk : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock = ok (true, restarted) := by
    rw [hclk]; exact hrun
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted s.clock mssBound hrun_clk
  let nm := slotRecordId i row
  let cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
    restarted.congestion.mss.val⟩
  let eIdle : Entry Msg := .idleRestart s.clock.val cv
  let esIdle : List (CallsEv Msg) := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
  let xsIdle : List (Tagged Msg) := [eIdle].map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
  let pre := (cs nm).dropLast
  have hcs_eq : cs nm = pre ++ [inc] := by
    have hne : cs nm ≠ [] := fun h0 => by rw [h0] at hlast; simp at hlast
    have hdl := List.dropLast_append_getLast hne
    have hget_last : (cs nm).getLast hne = inc := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    simpa only [pre, hget_last] using hdl.symm
  let cs' := TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry eIdle]
  let inc' := Inc.appendOwn inc [Ev.entry eIdle]
  have hest := established_of_open_state hold hrm hplan hpos four noTw noSs noSr hcnt
  obtain ⟨⟨pc, hpc, hpc_cw, hpc_ss, hpc_mss⟩, _⟩ := hrm.cong_sync four hest
  have hgap := restart_after_idle_gap
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted s.clock mssBound hrun_clk
  have hrto : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
      (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync four).1
  have hstep : IdleRestartStepOk tcpEndpointConfig.rto inc.agreed (entries inc.log) s.clock.val cv := by
    refine ⟨pc, hpc, ?_, ?_, ?_, ?_⟩
    · have hlt : cv.cwnd < pc.cwnd := by rw [hpc_cw]; exact hframe.cwnd_lt
      have hiw : cv.cwnd = initialWindow pc.smss := by rw [hpc_mss]; exact hframe.cwnd_iw
      omega
    · rw [hpc_ss]; exact congrArg UScalar.val hframe.ssthresh
    · rw [hpc_mss]; exact congrArg UScalar.val hframe.mss
    · intro t0 ht0
      have hle0 : t0 ≤ row.incarnation.last_send.val := hsendLe inc hlast four t0 ht0
      have hq0 : (t0 : Rat) ≤ (row.incarnation.last_send.val : Rat) := by exact_mod_cast hle0
      have hq1 : ((row.incarnation.last_send.val + row.incarnation.rtt.rto.val : Nat) : Rat) <
          (s.clock.val : Rat) := by exact_mod_cast hgap
      push_cast at hq1
      linarith
  obtain ⟨hR', hok', hno', hproto'⟩ := hostReads_append_idleRestart cv hR hrm.in_names hcs_eq
    hRel.clock_inv.host_time_le hrm.not_ended hstep hrm.no_pending_obl
  have hno_raw : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [eIdle]) inc.start.isReopened := by
    have hent : entries (Inc.appendOwn inc [Ev.entry eIdle]).log = entries inc.log ++ [eIdle] := by
      rw [appendOwn_entries]; simp [entries]
    change NoPendingEndpointObligations tcpEndpointConfig (Inc.appendOwn inc [Ev.entry eIdle]).agreed
      (entries inc.log ++ [eIdle]) (Inc.appendOwn inc [Ev.entry eIdle]).start.isReopened
    rw [← hent]
    exact hno'
  have hrm' := rowMatchesInc_after_idleRestart hRows hslot hrm four noTw noSs noSr mssBound hrun_clk hno_raw
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s.rows i row back hmut restarted
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' i restarted :=
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
      key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
      count := sameCount,
      other := fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) j = _
        rw [readBack]; simp only [hj, ↓reduceIte]
      at_row := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) i = _
        rw [readBack]; simp }
  have hSlotInv' := slotInv_after_idleRestart hold four noTw noSs noSr hcs_eq rfl rfl hrun_clk rfl hrm' hno'
  have hlive : row.state ≠ .Closed := fun hc => by rw [hc] at four; exact absurd four (by simp [HasFourTuple])
  have hcs_ne' : ∀ n, n ≠ nm → cs' n = cs n := fun n hn => by
    simp only [cs', TcpLayerTopTimersTickReads.csAppend, hn, ↓reduceIte]
  have hcs_nm' : cs' nm = pre ++ [inc'] := by
    simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
      inc', TcpLayerTopFrame.Inc.appendOwn]
  have hcs_mem' : ∀ c ∈ cs' nm, c ∈ (cs nm).dropLast ∨ c = inc' := by
    intro c hc
    rw [hcs_nm', List.mem_append, List.mem_singleton] at hc
    exact hc
  have hnsd' : ∀ y m, (inc'.start = .reopened ∧
      inc'.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro y m ⟨h1, h2⟩
    have hcar : inc'.carried = inc.carried := rfl
    rw [hcar] at h2
    exact hRows.reopen_no_syn_data nm hrm.in_names inc (List.mem_of_getLast? hlast) y m ⟨h1, h2⟩
  have hlsc' : TcpProtoSpec.nextStart inc'.toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc'.agreed inc'.log)) = [] := by
    intro hns
    have hend_f : ended inc'.toConn.proto = false := by
      rw [hproto']; exact hrm.not_ended
    have h1 := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen inc'.toConn hns
    rw [hend_f] at h1; cases h1
  have hasw' : TcpProtoSpec.crossingSyns inc'.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro hcsy
    rw [hproto'] at hcsy ⊢
    exact hRows.all_syns_ws nm hrm.in_names inc (List.mem_of_getLast? hlast) hcsy
  obtain ⟨hRel', cs'', hR'', hRows', hnb', hdue', hcs_ne, hsFit⟩ :=
    TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (hdtw := fun _ h _ _ => by rw [hframe.eq]; exact h) hRel hslot hup id id
      hframe.generation hframe.ends hframe.bound hframe.reset hlive (Or.inl hframe.state)
      (fun _ hd => ⟨hlive, by simpa only [hframe.cold_mask] using hd⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair [eIdle])
      (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (fun e he t => by
        obtain rfl := List.mem_singleton.mp he; dsimp only [eIdle]; intro h; cases h)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared (fun e he t => by
        obtain rfl := List.mem_singleton.mp he; dsimp only [eIdle]; intro h; cases h))
      (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain rfl := List.mem_singleton.mp he; rfl)
      (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain rfl := List.mem_singleton.mp he; rfl)
      (fun e he => by obtain rfl := List.mem_singleton.mp he; exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)
      (fun st e he => by obtain rfl := List.mem_singleton.mp he; rfl)
      (fun prs hprs hnd hmem => ⟨prs, by
        unfold pendingReports at hprs ⊢
        rw [pendingReportsFrom_append, hprs, Option.bind_some]
        rfl, hnd, fun n r => by
        have hp_eq : rowPendingReports restarted = rowPendingReports row := by
          simp [rowPendingReports, hframe.reports, hframe.reset, hframe.owes, hframe.state]
        rw [hp_eq]
        constructor
        · intro hp
          by_cases hn : n = nm
          · subst hn; exact Or.inr ⟨rfl, (hmem r).mp hp⟩
          · exact Or.inl ⟨hp, hn⟩
        · rintro (⟨hp, _⟩ | ⟨hne, hr⟩)
          · exact hp
          · subst hne; exact (hmem r).mpr hr⟩)
      (by
        have hpend_old := hRel.host_queue.pending_reports_match
        obtain ⟨prs, hprs, hnd, hp2, _⟩ := hpend_old
        have hpend_row := hp2 i row hslot
        simpa [rowPendingReports, hframe.reports, hframe.reset, hframe.owes, hframe.state] using hpend_row)
      hR hRows hnb hdue
      (recordsFit := fun cs0 =>
        (∀ n, n ≠ nm → cs0 n = cs n) ∧
        cs0 nm = pre ++ [inc'])
      (fun _ => ⟨cs', inc', hR', hcs_ne', hcs_mem', hnsd', hlsc', hasw', hSlotInv',
        fun hcl => by rw [hframe.state] at hcl; exact (hlive hcl).elim,
        fun _ => hrm',
        ⟨hcs_ne', hcs_nm'⟩⟩)
  have hAt : (tcpHostForm config.receive_bytes key).At (TcpLayerStepClock.effNow s now).val esIdle := by
    intro ev hev ta hta
    obtain rfl := List.mem_singleton.mp hev
    change some s.clock.val = some ta at hta
    rw [← hclk]
    exact Option.some.inj hta.symm
  have hSlot2 : SlotSome mem s' i restarted := (TcpLayerTopTimersTickFrame.slot_cases hup hslot i restarted).2 (Or.inl ⟨rfl, rfl⟩)
  have hid_eq : slotRecordId i restarted = nm := by dsimp only [nm]; unfold slotRecordId; rw [hframe.generation]
  have hlive' : restarted.state ≠ .Closed := fun hc => by rw [hframe.state] at hc; exact hlive hc
  have hrm'' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ esIdle) nm restarted inc' := hrm'
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l esIdle
      (TcpLayerStepClock.effNow s now).val (TcpLayerStepClock.effNow s now).val := by
    rw [← hclk]
    refine TcpLayerTopCloseHelpers.onTime_of_close_abort_step
      hRel.clock_inv hR hRows hRel'.clock_inv hRel'.host_queue hR'' hRows'
      (le_refl _) (le_refl _) ⟨hslot, hlive, hlast, hrm⟩
      hcs_eq hsFit.2 hcs_ne ?_ rfl ?_ ?_ ?_
    · intro n hn
      dsimp only [esIdle] at hn
      rw [toHostLog_append,
        show [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle] =
          [eIdle].map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) from rfl,
        TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs,
        TcpLayerTopRecoverable.names_append, List.mem_append] at hn
      rcases hn with h1 | h2
      · exact h1
      · have hnm_eq := TcpLayerTopTimersTickFrameLog.names_conns h2
        subst hnm_eq
        exact hrm.in_names
    · intro j r' c ⟨hj_slot, hj_live, hj_last, hj_rm⟩
      by_cases hj : j = i
      · subst hj
        have hr_eq : r' = restarted := by
          obtain ⟨_, _, _, hr1⟩ := hj_slot
          obtain ⟨_, _, _, hr2⟩ := hSlot2
          exact Option.some.inj (ok_inj (hr1.symm.trans hr2))
        subst hr_eq
        rw [hid_eq, hsFit.2] at hj_last
        rw [List.getLast?_concat] at hj_last
        obtain rfl := Option.some.inj hj_last
        exact Or.inl ⟨rfl, rfl, ⟨[], by rw [show inc'.proto = inc.proto from hproto']; simp, by simp⟩, hid_eq⟩
      · have hne_id : slotRecordId j r' ≠ nm := fun heq => hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
        have hslot0 : SlotSome mem s j r' := by
          rcases (TcpLayerTopTimersTickFrame.slot_cases hup hslot j r').1 hj_slot with ⟨rfl, _⟩ | ⟨_, h0⟩
          · exact absurd rfl hj
          · exact h0
        rw [hcs_ne _ hne_id] at hj_last
        have hli0 := ((slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot0).slot_wf).listener
        have hft0 := ((slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot0).slot_wf).connected
        have hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r') r' c := by
          cases hst : r'.state with
          | Closed => exact (hj_live hst).elim
          | Listen =>
            obtain ⟨_, inc0, hl0, hrm0, _⟩ := hli0 hst
            rw [hj_last] at hl0
            obtain rfl := Option.some.inj hl0
            exact hrm0
          | SynSent | SynReceived | TimeWait | Established | FinWait1 | FinWait2
          | CloseWait | Closing | LastAck =>
            have h4 : HasFourTuple r'.state := by rw [hst]; trivial
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, inc0, hl0, hrm0, _⟩ := hft0 h4
            rw [hj_last] at hl0
            obtain rfl := Option.some.inj hl0
            exact hrm0
        exact Or.inr ⟨hj, hne_id, hslot0, hj_live, hj_last, hrm0⟩
    · exact Or.inl ⟨⟨[], by rw [show inc'.proto = inc.proto from hproto']; simp, by simp, by simp⟩,
        ⟨i, restarted, hSlot2, hlive', hid_eq, hrm''⟩⟩
    · intro e he t err hne
      obtain rfl := List.mem_singleton.mp he
      unfold TcpLayerTopTimersTickCloseLog.closeEv at hne
      cases hne
  exact ⟨esIdle, cs'', hRel', hR'', hRows', hnb', hdue', hAt, hOnTime, hcs_ne, fun inc0 h0 => by
    rw [hlast] at h0
    obtain rfl := Option.some.inj h0
    exact ⟨cv, hsFit.2, rfl⟩⟩

/-- The idle-restart receipt on `RowsInvPlus`: the restart record holds from
`RowReads.closing_no_text` (the row is established, `established_of_open_state`)
and `RowRecovery.last_send_sync` (the gap is measured from the log's last text
send), and `RowsInvPlus` holds on the post-state. -/
theorem idleRestartReceipt_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {plan : output.Plan} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s i row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (hclk : s.clock = TcpLayerStepClock.effNow s now)
    (hplan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerStepClock.effNow s now) =
        ok (true, restarted)) :
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (TcpLayerStepClock.effNow s now).val esIdle ∧
      OnTime r l esIdle (TcpLayerStepClock.effNow s now).val
        (TcpLayerStepClock.effNow s now).val := by
  dsimp only
  obtain ⟨four, noTw, noSs, noSr⟩ := plan_text_pos_open_state
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row plan hplan hpos
  have hRows := hPlus.rows
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot
  have hft := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw_bnd, _, _, _,
    inc, hlast, hrm, _⟩ := hft four
  obtain ⟨esIdle, cs', hRel', hR', hRows', hnb', hdue', hAt, hOnTime, hcs_ne, hcs_nm⟩ :=
    idleRestart_step now hRel hR hRows hnb hdue hslot hmut hclk hplan hpos hrun
      (hPlus.reads hslot hlast).closing_no_text
      (fun _ hlast' => (hPlus.recovery hslot hlast').last_send_sync)
  have mssBound : row.congestion.mss.val ≤ 65535 := hcw_bnd.1
  have hrun_clk : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock = ok (true, restarted) := by
    rw [hclk]; exact hrun
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted s.clock mssBound hrun_clk
  obtain ⟨cv, hcs_nm_eq, hcv_eq⟩ := hcs_nm inc hlast
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
  let nm := slotRecordId i row
  let inc' := Inc.appendOwn inc [Ev.entry (.idleRestart s.clock.val cv)]
  have hent' : entries inc'.log = entries inc.log ++ [.idleRestart s.clock.val cv] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; simp [entries]
  have hproto' : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
    rw [hent']
    simp [proj, List.filterMap_append, Entry.event?]
  have hagr' : inc'.agreed = inc.agreed := rfl
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s.rows i row back hmut restarted
  have hrecInv' : TcpLayerTopRowsInvPlus.RecordsInv laws s' cs' := by
    intro j r' hs'
    by_cases hj : j = i
    · rw [hj] at hs'
      have hread_s' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some restarted) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) i = _
        rw [readBack]; simp
      have hr_eq : r' = restarted := by
        obtain ⟨_, _, _, hr1⟩ := hs'
        exact Option.some.inj (ok_inj (hr1.symm.trans hread_s'))
      have hid_eq : slotRecordId i restarted = nm := by dsimp only [nm]; unfold slotRecordId; rw [hframe.generation]
      rw [hr_eq, hj, hid_eq, hcs_nm_eq]
      have hcs_eq : cs nm = (cs nm).dropLast ++ [inc] := by
        have hne : cs nm ≠ [] := fun h0 => by rw [h0] at hlast; simp at hlast
        have hdl := List.dropLast_append_getLast hne
        have hget_last : (cs nm).getLast hne = inc := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        simpa only [hget_last] using hdl.symm
      have hOldLast := hPlus.2 i row hslot
      change TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) row (cs nm) at hOldLast
      rw [hcs_eq] at hOldLast
      have hkept : TcpLayerTopRowsInvPlus.ReopenKept row restarted :=
        TcpLayerTopRowsInvPlus.ReopenKept.of_same hframe.state hframe.reopen (by rw [hframe.now])
      refine TcpLayerTopRowsInvPlus.LastRecords.of_snoc hOldLast hkept (fun hOldRec => ?_)
      have hquiet_rec : ∀ e ∈ [Entry.idleRestart s.clock.val cv], TcpLayerTopRowRecovery.Quiet e := fun e hm => by
        obtain rfl := List.mem_singleton.mp hm
        exact ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      refine ⟨
        TcpLayerTopRowRecovery.RowRecovery.append_quiet
          (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (by rw [hframe.state]; exact id)
            (by rw [hframe.send]) (by rw [hframe.send]) (fun q => by rw [hframe.eq] at q; exact q)
            (fun b => by rw [hframe.eq]; exact b) (by rw [hframe.send_cold])
            (fun a b => ⟨by
                show restarted.incarnation.congestion.cwnd.val ≤ restarted.incarnation.congestion.mss.val
                rw [hframe.mss]; exact Nat.le_trans (Nat.le_of_lt hframe.cwnd_lt) a,
              by
                show restarted.incarnation.congestion.recovery ≠ _
                rw [hframe.recovery]; exact b⟩)
            (TcpLayerTopRowIwCount.IwLogKept.rfl _) (by rw [hframe.state]; exact id))
          (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (by rw [hframe.state]; exact id)
            (by rw [hframe.send_cold]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) (by rw [hframe.state]; exact id))
          hOldRec.1
          (by rw [hframe.state]; exact id) (by rw [hframe.send]) (by rw [hframe.send])
          (by rw [hframe.send]) (by rw [hframe.send]) hframe.recover (by rw [hframe.send_cold])
          (by rw [hframe.retrans]) (by rw [hframe.retrans]) (by rw [hframe.retrans])
          hagr' hent' hquiet_rec (fun h => by rw [hframe.state] at h; exact h) hframe.recovery
          (fun oldKarn => TcpLayerTopRowRecovery.karnUnsampled_snoc oldKarn
            (by rw [hframe.state]; exact id) (by rw [hframe.agreed]) (by rw [hframe.eq])
            (by rw [hframe.send]) (by rw [hframe.send]) hagr' hent' (fun _ _ h => by cases h))
          (fun oldRto => TcpLayerTopRowRecovery.rtoEst_of_same oldRto
            (by rw [hframe.state]; exact id) hframe.rtt
            (by rw [hagr', hent', rtoAfter_snoc_idleRestart]))
          (fun oldLS => TcpLayerTopRowRecovery.lastSendLe_of_same oldLS
            (by rw [hframe.state]; exact id) (by rw [hframe.eq])
            (by rw [hent']; exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _ hquiet_rec))
          (fun oldOrigin => oldOrigin.append_quiet hframe.state hframe.send
            (by rw [hframe.eq]) (by rw [hframe.ecn]) (by rw [hframe.retrans])
            (by rw [hframe.retrans]) hagr' hent' hquiet_rec)
          (fun oldSince => oldSince.of_same (by rw [hframe.state]; exact id) (by rw [hframe.send])
            (by rw [hframe.send]) (by rw [hframe.retrans]) (by rw [hframe.retrans])
            (by rw [hframe.eq]))
          (fun oldCover => TcpLayerTopRowRecovery.flightCover_of_same oldCover
            (by rw [hframe.state]; exact id) hframe.send (by rw [hframe.send_cold]) hagr'
            ⟨_, hent'⟩)
          (by rw [hframe.send_cold])
          (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet o (by rw [hframe.state]; exact id)
            (by rw [hframe.state]) (by rw [hframe.send]) (by rw [hframe.send]) hframe.recovery
            hframe.recover hframe.repair (by rw [hframe.agreed]) (by rw [hframe.eq])
            (by rw [hframe.send_cold]) (by rw [hframe.send_cold]) (by rw [hframe.send_cold])
            (by rw [hframe.send_cold]) hagr' hent' hquiet_rec (fun h => by rw [hframe.eq]; exact h))
          (by rw [hframe.send]) (by rw [hframe.send_cold]) (by rw [hframe.eq])
          (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [hframe.send_cold]; simp)
          hframe.repair
          (fun _ a s => by rw [hframe.retrans] at a; rw [hframe.settings] at s; exact ⟨a, s⟩)
          (by rw [hframe.send]) (by rw [hframe.retrans]) (by rw [hframe.eq]),
        (by
          -- An idle restart changes only the congestion state and appends a quiet entry.
          refine TcpLayerTopRowReads.RowReads.frame hOldRec.2.1 idleRestartChangedParts
            (idleRestart_unchanged hframe) [] (idleRestart_xsame hframe)
            TcpLayerTopRowReads.RObs.all
            (TcpLayerTopRowReads.RObs.kept_of_quiet hagr' _ hent' hproto'
              (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil))
            TcpLayerTopRowReads.syncedStates
            (by
              rw [hframe.state]
              exact TcpLayerTopRowReads.mem_syncedStates_of_four four noTw noSr noSs) ?_
          reads_rest
          -- RFC 5681 section 4.1: the restart window is below the window before it
          case fw1_syn_cong =>
              exact TcpLayerTopRowReads.fw1SynCong_of_cut hOldRec.2.1.fw1_syn_cong hframe.state (by rw [hframe.send])
                (by rw [hframe.send]) hframe.mss (by rw [hframe.agreed]) hframe.recovery
                (by rw [hframe.send_cold]) (by rw [hframe.send]) (Nat.le_of_lt hframe.cwnd_lt)
                (fun h => Nat.le_trans (Nat.le_of_lt hframe.cwnd_lt)
                  (Nat.le_trans h (Nat.le_of_eq (congrArg UScalar.val hframe.mss.symm))))
                (by rw [hproto']) (by rw [hproto'])
          case fast_recover_lt_ru =>
              exact TcpLayerTopRowReads.fastRecoverLtRu_of_kept hOldRec.2.1.fast_recover_lt_ru
                hframe.state (by rw [hframe.agreed]) hframe.recovery hframe.recover
                (by rw [hframe.ecn])
          case fast_una_le =>
              exact TcpLayerTopRowReads.fastUnaLe_of_kept hOldRec.2.1.fast_una_le hframe.state
                hframe.recovery hframe.recover (by rw [hframe.send])
          case timer_resend_cursor =>
              exact TcpLayerTopRowReads.timeoutResendCursor_of_kept hOldRec.2.1.timer_resend_cursor
                (by rw [hframe.state]; exact id) hframe.recovery (by rw [hframe.send])
                (by rw [hframe.send]) (by rw [hframe.send]) (by rw [hframe.eq])
                (by rw [hframe.send_cold])
          case cwnd_le_largest =>
              exact TcpLayerTopRowReads.cwndLeLargest_of_lower hOldRec.2.1.cwnd_le_largest
                hframe.state (Nat.le_of_lt hframe.cwnd_lt) hframe.ssthresh
          case cwnd_floor =>
              -- RFC 5681 section 4.1: the restart window is the initial window, at least SMSS
              intro four
              obtain ⟨ss0, -, ord0⟩ := hOldRec.2.1.cwnd_floor (hframe.state ▸ four)
              have hr : restarted.retrans = row.retrans := by rw [hframe.eq]
              refine ⟨?_, fun _ => ?_, ?_⟩
              · rw [hframe.mss, hframe.ssthresh]; exact ss0
              · rw [hframe.cwnd_iw, hframe.mss]; exact TcpLayerTopRowReads.le_initialWindow _
              · rw [hr, hframe.send]; exact ord0
          case mss_pos =>
              exact TcpLayerTopRowReads.mssPos_of_kept hOldRec.2.1.mss_pos
                (fun h => hframe.state ▸ h) hframe.mss
          case iss_guard =>
              exact TcpLayerTopRowReads.issGuard_of_restart hOldRec.2.1.iss_guard hOldRec.2.1.mss_pos
                hframe.state (by rw [hframe.send]) (by rw [hframe.ecn]) (by rw [hframe.ecn]) hframe.mss
                (Or.inr hframe.cwnd_iw)),
        TcpLayerTopRowPath.RowPathCong.of_append hOldRec.2.2.1
          (TcpLayerTopRowPath.RowPathCong.same_state hframe.state)
          (by rw [hframe.ends]) (by rw [hframe.send_cold]) hframe.mss (by rw [hframe.agreed])
          hent' (fun _ hm _ _ => by obtain rfl := List.mem_singleton.mp hm; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩),
        TcpLayerTopRowSack.RowSackCong.of_quiet hOldRec.2.2.2
          (fun hft => by rw [← hframe.state]; exact hft) rfl hent' hquiet_rec
          (by rw [hframe.send]) (by rw [hframe.sacked]) (by rw [hframe.eq]) hframe.recovery
          (by rw [hframe.eq]) hframe.mss ⟩
    · have hslot0 : SlotSome mem s j r' := by
        obtain ⟨cnt', hcnt', hlt', hread'⟩ := hs'
        have hread0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r') := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) j = ok (some r') at hread'
          rw [readBack] at hread'
          simpa only [hj, ↓reduceIte] using hread'
        exact ⟨cnt', by rw [← sameCount]; exact hcnt', hlt', hread0⟩
      have hne_id : slotRecordId j r' ≠ nm := fun heq => hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
      rw [hcs_ne _ hne_id]
      exact hPlus.2 j r' hslot0
  exact ⟨esIdle, cs', hRel', hR', ⟨hRows', hrecInv'⟩, hnb', hdue', hAt, hOnTime⟩

end ReceiptAndPlus

#print axioms plan_text_pos_open_state
#print axioms established_of_open_state
#print axioms cubicCaBounds_ge_of_open_ack_tail
#print axioms restart_after_idle_gap
#print axioms endpointTraceUntimed_snoc_idleRestart
#print axioms hostReads_append_idleRestart
#print axioms rowMatchesInc_after_idleRestart
#print axioms slotInv_after_idleRestart
#print axioms idleRestart_step
#print axioms idleRestartReceipt_plus

end TcpLayerTopTimersIdleRestart

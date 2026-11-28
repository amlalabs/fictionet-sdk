import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersQuiet
import TcpLayerTopTimersAuxRfc
import TcpLayerTopTimersTickFrameLog
import TcpLayerTopTimersTickCloseLog
import TcpLayerTopTimersTickReadsEntries
import TcpLayerTopTimersTickRtoRmiLog
import TcpLayerTopRowsInvPlus
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopDataGeneralEnv

/-! # Phase 4 (`TcpLayerTopTimersIdleRestart`): idle-restart (`PLAN_AGAIN`) receipt & audit

Discharges `TcpLayerTopTimersOfferRow.IdleRestartReceipt` (and the `RowsInvPlus` counterpart
`idleRestartReceipt_plus`) on the two-pass `PLAN_AGAIN` branch where `output.Conn.plan`
plans a data-bearing segment (`plan.text > 0`) and `output.Conn.restart_after_idle`
shrinks `cwnd` to `initialWindow mss`.

## What is proved unconditionally

1. **Planner phase (`plan_text_pos_open_state`)**: `output.Conn.plan ... row = ok (.Segment plan)`
   with `plan.text > 0#u64` implies `HasFourTuple row.state`, `row.state ≠ .TimeWait`,
   `row.state ≠ .SynSent`, and `row.state ≠ .SynReceived`; together with `established_of_open_state`
   this proves `established inc.agreed inc.proto = true` unconditionally on `.Established`,
   `.FinWait1`, `.FinWait2`, `.CloseWait`, and `.LastAck`.
2. **State/frame/host/invariant closure**:
   - `ValidTraceUntimed`, `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `Inc.Ok`
     when appending `.congestion s.clock.val cv` with `cv.cwnd < pc.cwnd` (proven **without**
     `NotInRxOrLossReaction`, since lowering `cwnd` keeps `cv.cwnd - pc.cwnd = 0`).
   - `HostReads` via `hostReads_append_tick_reopens`.
   - `RowMatchesInc` via `TcpLayerTopFrame.rowMatchesInc_frame` (`changed := [.congestion]`),
     preserving `rowAvoidanceHistory` (`avoidance_sum_snoc_zero`) and `rowRepairHistory`.
   - `SlotInv`, `TcpTopRel`, `RowsInv`, `NotBeforeInv`, `DueInv`, `At`, `OnTime`
     (via `rel_of_slot_update_log` and `onTime_backoff_of_step`), plus `RecordsInv` / `RowsInvPlus`
     (via `recordsInv_after`, discharging `smssCap` unconditionally from `RowPathCong.smss_le_smssCap`).
3. **Unconditional `CongestionStepOk` arms (`congestionStepOk_of_idleRestart`)**:
   all non-empty-trace arms (`lastTrigger = none` is impossible once `established`), all already-answered
   triggers (`(tr.drop (j + 1)).any isCongestion = true`), non-Source-Quench `.icmp`, empty-flight
   `.timerExpired`, non-duplicate/open-ACK/CUBIC (including `cubicCaBounds` via
   `cubicCaBounds_ge_of_open_ack_tail`) `.received`, and inert trigger kinds.

## Exact audited gaps & formal counterexamples

`IdleRestartStepResidual` isolates the only four tail-trigger cases where `(tr.drop (j + 1)).any isCongestion = false`
and `CongestionStepOk` conflicts with `output.Conn.restart_after_idle` (plus `closing a (proj tr) = true →
established a (proj tr) = true`, because `RowMatchesInc.syn_unacked_no_text` enforces `send_buffer.len = 0`
for `.FinWait1 ∧ una = iss` but not for `.Closing ∧ una = iss`):
1. `.icmp _ ic` with `ic.sourceQuench = true`: `Endpoint.lean` requires `c.cwnd = pc.cwnd`, while
   `restart_after_idle` strictly lowers `cwnd` (`restart_after_idle_sourceQuench_ne_stepOk`).
2. `.timerExpired _` with `earliestOutstanding a (proj (tr.take j)) ≠ none` (reachable on a ZWP
   `.timerExpired` followed by `plan_new_text` 1-byte ZWP): `Endpoint.lean` requires `c.cwnd ≤ c.smss`,
   while `restart_after_idle` clamps to `initialWindow mss ≥ 2 * mss` (`restart_after_idle_zwp_timer_ne_stepOk`).
3. `.lossDetected _ _` without a following `.congestion`.
4. `.received x _` awaiting a loss-episode / recovery / fast-retransmit `.congestion`
   (or ending in a `repairs` reaction burst with `initialWindow pc.smss < pc.ssthresh`,
   refuting `rowRepairHistory`: `restart_after_idle_repair_ne_repairHistory`).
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
    · unfold output.Conn.plan_ecn_hold at htx
      obtain ⟨mss, _, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, _, htx⟩ := bind_ok_inv htx
      obtain ⟨retx_room, _, htx⟩ := bind_ok_inv htx
      simp only [hf0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
      obtain ⟨b, _, htx⟩ := bind_ok_inv htx
      split at htx
      · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
        have heq := output.Planned.Segment.inj (ok_inj htx)
        rw [← heq]
      · obtain ⟨b1, _, htx⟩ := bind_ok_inv htx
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
            exact plan_text_zero_of_plan_ack bR bM eR eM r0 (some p) p ho rfl
    · obtain ⟨mss, _, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, _, htx⟩ := bind_ok_inv htx
      obtain ⟨⟨r, in_fast⟩, _, htx⟩ := bind_ok_inv htx
      obtain ⟨b, _, htx⟩ := bind_ok_inv htx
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
    cases b with
    | true =>
      simp only [↓reduceIte] at hrun
      exact plan_new_zero_of_empty bR bM eR eM _ plan hempty hrun
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      unfold output.Conn.plan_owed at hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => exact plan_new_zero_of_empty bR bM eR eM _ plan hempty hrun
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
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨start, avail⟩, hav, ho⟩ := bind_ok_inv ho
            have hav0 : avail = 0#u64 := by
              dsimp only at hav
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := hold.slot_wf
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

/-- `established_of_open_state` on the `TcpTopRel` route, where the CLOSING half
is given: a row that is not CLOSING in the log is not CLOSING natively
(`state_sync`), so it carries `ClosingNoText`. -/
theorem established_of_open_state_of_closing {M Bf Rn Rw Ow : Type}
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
    (hnotClosing : closing inc.agreed inc.proto = true → established inc.agreed inc.proto = true) :
    established inc.agreed inc.proto = true := by
  by_cases hcl : closing inc.agreed inc.proto = true
  · exact hnotClosing hcl
  · refine established_of_open_state hold hm hp hpos four noTw noSs noSr (fun hcs _ => ?_)
    exfalso
    have hst_cl := (hm.state_sync four).2.1
    rw [hcs] at hst_cl
    exact hcl (by simpa using hst_cl.symm)

end PlannerState

/-! ## 2. `CongestionStepOk` discharge, `IdleRestartStepResidual`, and formal counterexamples -/

section StepAndCounterexamples

/-- The minimal residual side condition isolating the four endpoint-log tail-trigger
cases where an unresponded trigger `(j, e)` (`(tr.drop (j + 1)).any isCongestion = false`)
prevents `CongestionStepOk` from holding unconditionally on an idle restart
(plus `closing a (proj tr) = true → established a (proj tr) = true`, because
`RowMatchesInc.syn_unacked_no_text` records `send_buffer.len = 0` for `.FinWait1 ∧ una = iss`
but omits `.Closing ∧ una = iss`, and when `lastTrigger tr` is a repair `.received` whose
following entries are all reactions including `.congestion`, keeping `rowRepairHistory`
requires `pc.ssthresh ≤ initialWindow pc.smss`):
1. `.icmp _ ic` with `ic.sourceQuench = true` (`c.cwnd = pc.cwnd` conflicts with `cwnd < pc.cwnd`);
2. `.timerExpired _` with `earliestOutstanding ≠ none` (`c.cwnd ≤ c.smss` conflicts with `initialWindow`);
3. `.lossDetected _ _` without a following `.congestion`;
4. `.received x _` awaiting a loss-episode / recovery / fast-retransmit `.congestion`
   (or ending in a `repairs` reaction burst with `initialWindow pc.smss < pc.ssthresh`). -/
def IdleRestartTriggerResidual {Message : Type} (a : Agreed) (tr : List (Entry Message)) : Prop :=
  match lastTrigger tr with
  | none => True
  | some (j, e) =>
    if (tr.drop (j + 1)).any Entry.isCongestion then
      match e with
      | .received x _ =>
        repairs a (tr.take j) x = true →
        ∀ pc, congestionNow tr = some pc → pc.ssthresh ≤ initialWindow pc.smss
      | _ => True
    else
      match e with
      | .icmp _ ic => ic.sourceQuench = false
      | .timerExpired _ => earliestOutstanding a (proj (tr.take j)) = none
      | .lossDetected _ _ => False
      | .received x _ =>
        let pre := tr.take j
        let q := proj pre
        if acksNew a q x then
          (lossEpisode a pre).1 = none ∧ inRecovery a pre = false
        else
          !(isDuplicateAck a q x &&
            !(decide (dupAcks a (tr.take (j + 1)) ≤ 2) && !inRecovery a pre && (lossEpisode a pre).1.isNone) &&
            entersFastRecovery a pre x)
      | _ => True

/-- `IdleRestartTriggerResidual` with the CLOSING half: a CLOSING log is
established. On the `RowsInvPlus` route the CLOSING half is
`established_of_open_state` (from `RowReads.closing_no_text`), so only the
trigger part is an input there (`idleRestartReceipt_plus`). -/
def IdleRestartStepResidual {Message : Type} (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (closing a (proj tr) = true → established a (proj tr) = true) ∧
  IdleRestartTriggerResidual a tr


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

private theorem congestionNow_take_eq_of_no_cong {M : Type} (tr : List (Entry M)) {j : Nat}
    (hlt : j < tr.length) (hdrop : (tr.drop (j + 1)).any Entry.isCongestion = false)
    (hnoc : (tr[j]?).elim false (fun x => x.isCongestion) = false) :
    congestionNow (tr.take j) = congestionNow tr := by
  have hsplit : tr = tr.take j ++ tr.drop j := (List.take_append_drop j tr).symm
  have he : tr[j]? = some (tr[j]'hlt) := List.getElem?_eq_getElem hlt
  have hd : tr.drop j = tr[j] :: tr.drop (j + 1) := List.drop_eq_getElem_cons hlt
  have he_nc : (tr[j]'hlt).isCongestion = false := by
    rw [he] at hnoc; exact hnoc
  have hnone_tail : ∀ x ∈ tr[j] :: tr.drop (j + 1), x.isCongestion = false := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact he_nc
    · by_contra hne
      have ht : (tr.drop (j + 1)).any Entry.isCongestion = true :=
        List.any_eq_true.mpr ⟨x, hx', Bool.eq_true_of_not_eq_false hne⟩
      rw [hdrop] at ht; cases ht
  conv_rhs => rw [hsplit, hd]
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  have hrev_none : ((tr[j] :: tr.drop (j + 1)).reverse.filterMap
      (fun x => match x with | .congestion _ c => some c | _ => none)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [List.mem_reverse] at hx
    have hnc := hnone_tail x hx
    cases x <;> simp [Entry.isCongestion] at hnc ⊢
  congr 1
  erw [hrev_none, List.nil_append]

private theorem exists_rx_of_peerSyn_some {p : List Event} {ps : Rx}
    (hps : peerSyn p = some ps) : ∃ x, .received x ∈ p := by
  unfold peerSyn at hps
  cases h : rxs p with
  | nil => rw [h] at hps; simp at hps
  | cons x _ =>
    have hx : x ∈ rxs p := by rw [h]; simp
    obtain ⟨ev, hev, hrx⟩ := List.mem_filterMap.mp hx
    cases ev with
    | received r =>
      simp only [Event.rx?, Option.some.injEq] at hrx
      subst hrx
      exact ⟨r, hev⟩
    | _ => simp [Event.rx?] at hrx

private theorem lastTrigger_ne_none_of_mem_received {M : Type} :
    ∀ (tr : List (Entry M)) {x : Rx}, .received x ∈ proj tr → lastTrigger tr ≠ none := by
  intro tr x hx hnone
  obtain ⟨e, he, hproj⟩ := List.mem_filterMap.mp hx
  have hne : ∀ k (hk : k < tr.length), (tr[k]'hk).isReaction = true := by
    unfold lastTrigger at hnone
    set tw := tr.reverse.takeWhile Entry.isReaction with htw_def
    change (if tw.length < tr.length then _ else none) = none at hnone
    split at hnone
    · rename_i hnlt
      cases hget : tr[tr.length - 1 - tw.length]? with
      | none =>
        have hlen := (List.getElem?_eq_none_iff.mp hget)
        omega
      | some y =>
        simp [hget] at hnone
    · rename_i hge
      have hlen : tw.length = tr.length := by
        have := length_takeWhile_le_local Entry.isReaction tr.reverse
        simp only [List.length_reverse] at this
        rw [← htw_def] at this
        omega
      intro k hk
      have hidx : tr.length - 1 - k < tw.length := by omega
      have hprop := getElem_takeWhile_prop Entry.isReaction tr.reverse hidx
      have hrev_val : tr.reverse[tr.length - 1 - k]'(by simp; omega) = tr[k]'hk := by
        rw [List.getElem_reverse]; congr 1; omega
      rwa [hrev_val] at hprop
  cases e with
  | received rx m =>
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
    have hr := hne k hk
    rw [hget] at hr
    cases hr
  | wire w =>
    cases w with
    | received r =>
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
      have hr := hne k hk
      rw [hget] at hr
      cases hr
    | _ => simp [Entry.event?] at hproj
  | user _ u => cases u <;> simp [Entry.event?] at hproj
  | _ => simp [Entry.event?] at hproj

theorem lastTrigger_ne_none_of_established {M : Type} {a : Agreed} {tr : List (Entry M)}
    (hest : established a (proj tr) = true) :
    lastTrigger tr ≠ none := by
  unfold established at hest
  simp only [Bool.and_eq_true] at hest
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hest.1
  obtain ⟨x, hx⟩ := exists_rx_of_peerSyn_some hps
  exact lastTrigger_ne_none_of_mem_received tr hx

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
    | .timerExpired _ => if (earliestOutstanding a (proj pe.1)).isSome = true then (0, 0) else b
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
        | .timerExpired _ => if (earliestOutstanding a (proj pe.1)).isSome then (0, 0) else b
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

theorem congestionStepOk_of_idleRestart {M : Type} {a : Agreed} {tr : List (Entry M)}
    {pc cv : CongestionVars}
    (hest : established a (proj tr) = true)
    (hcn : congestionNow tr = some pc)
    (hlt_cw : cv.cwnd < pc.cwnd)
    (hss_eq : cv.ssthresh = pc.ssthresh)
    (hres : IdleRestartStepResidual a tr) :
    CongestionStepOk a tr (some pc) cv := by
  unfold CongestionStepOk
  cases hlt : lastTrigger tr with
  | none => exact absurd hlt (lastTrigger_ne_none_of_established hest)
  | some p =>
    rcases p with ⟨j, e⟩
    dsimp only
    by_cases hcong : (tr.drop (j + 1)).any Entry.isCongestion = true
    · simp only [hcong, ↓reduceIte]
      exact ⟨Or.inl (le_of_eq hss_eq), Nat.le_of_lt hlt_cw, le_of_eq hss_eq⟩
    · have hcongF : (tr.drop (j + 1)).any Entry.isCongestion = false :=
        Bool.eq_false_iff.mpr hcong
      simp only [hcongF, Bool.false_eq_true, ↓reduceIte]
      have hres_j := hres
      unfold IdleRestartStepResidual IdleRestartTriggerResidual at hres_j
      rw [hlt] at hres_j
      dsimp only at hres_j
      have hdrop_pre := hres_j.2
      simp only [hcongF, Bool.false_eq_true, ↓reduceIte] at hdrop_pre
      have hjget := lastTrigger_getElem? hlt
      have hjlt := lastTrigger_lt_of_eq_some hlt
      have he_nr := lastTrigger_isNonReaction hlt
      have hnoc : (tr[j]?).elim false (fun x => x.isCongestion) = false := by
        rw [hjget]
        cases heq : e <;> first | rfl | (rw [heq] at he_nr; cases he_nr)
      have hcn_pre : congestionNow (tr.take j) = some pc :=
        (congestionNow_take_eq_of_no_cong tr hjlt hcongF hnoc).trans hcn
      cases he : e with
      | received x m =>
        rw [he] at hdrop_pre
        dsimp only at hdrop_pre
        by_cases han : acksNew a (proj (tr.take j)) x = true
        · simp only [han, ↓reduceIte] at hdrop_pre
          obtain ⟨hnoep, hnorec⟩ := hdrop_pre
          refine ⟨Or.inl (le_of_eq hss_eq), ?_⟩
          simp only [han, hnoep, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hnorec]
          cases hcub : cubicOn (tr.take j) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans (Nat.le_of_lt hlt_cw) (Nat.le_add_right _ _)
          | true =>
            simp only [↓reduceIte]
            split
            · exact Nat.le_trans (Nat.le_of_lt hlt_cw) (Nat.le_add_right _ _)
            · rename_i hnot_le
              refine ⟨Nat.le_trans (Nat.le_of_lt hlt_cw) (Nat.le_add_right _ _), ?_⟩
              have hlt_ss : pc.ssthresh < pc.cwnd := Nat.lt_of_not_ge hnot_le
              have hca := cubicCaBounds_ge_of_open_ack_tail a tr (he ▸ hlt) hcongF hcub han
                hnorec hnoep hcn_pre hlt_ss
              omega
        · have hanF : acksNew a (proj (tr.take j)) x = false :=
            Bool.eq_false_iff.mpr han
          simp only [hanF, Bool.false_eq_true, ↓reduceIte] at hdrop_pre
          by_cases hdup : isDuplicateAck a (proj (tr.take j)) x = true
          · simp only [hanF, Bool.false_eq_true, ↓reduceIte, hdup]
            by_cases hstep1 :
                (dupAcks a (tr.take (j + 1)) ≤ 2 ∧
                  inRecovery a (tr.take j) = false ∧
                  (lossEpisode a (tr.take j)).1 = none)
            · have hle : dupAcks a (tr.take (j + 1)) ≤ 2 := hstep1.1
              have hrec : inRecovery a (tr.take j) = false := hstep1.2.1
              have hep : (lossEpisode a (tr.take j)).1 = none := hstep1.2.2
              refine ⟨Or.inl (le_of_eq hss_eq), ?_⟩
              simp [hle, hrec, hep, Nat.le_of_lt hlt_cw]
            · have hnot_fr : entersFastRecovery a (tr.take j) x = false := by
                by_contra hfr
                have hfrT := Bool.eq_true_of_not_eq_false hfr
                have hb1F : (decide (dupAcks a (tr.take (j + 1)) ≤ 2) &&
                      !inRecovery a (tr.take j) &&
                      (lossEpisode a (tr.take j)).1.isNone) = false := by
                  by_contra hne
                  have hT := Bool.eq_true_of_not_eq_false hne
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                    Option.isNone_iff_eq_none] at hT
                  exact hstep1 ⟨hT.1.1, hT.1.2, hT.2⟩
                simp only [hdup, hb1F, Bool.not_false, Bool.true_and, hfrT,
                  Bool.not_true, Bool.false_eq_true] at hdrop_pre
              refine ⟨Or.inl (le_of_eq hss_eq), ?_⟩
              split
              · rename_i hbad
                exact False.elim (hstep1 hbad)
              · split
                · exact ⟨Nat.le_trans (Nat.le_of_lt hlt_cw) (Nat.le_add_right _ _), le_of_eq hss_eq⟩
                · simp only [hnot_fr, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨Nat.le_of_lt hlt_cw, le_of_eq hss_eq⟩
          · have hdupF : isDuplicateAck a (proj (tr.take j)) x = false :=
              Bool.eq_false_iff.mpr hdup
            refine ⟨Or.inl (le_of_eq hss_eq), ?_⟩
            simp [hanF, hdupF, Nat.le_of_lt hlt_cw, le_of_eq hss_eq]
      | icmp _ ic =>
        rw [he] at hdrop_pre
        simp only at hdrop_pre
        refine ⟨Or.inl (le_of_eq hss_eq), ?_⟩
        simp [hdrop_pre, Nat.le_of_lt hlt_cw, le_of_eq hss_eq]
      | timerExpired _ =>
        rw [he] at hdrop_pre
        simp only at hdrop_pre
        refine ⟨Or.inl (le_of_eq hss_eq), ?_⟩
        simp [hdrop_pre, Nat.le_of_lt hlt_cw, le_of_eq hss_eq]
      | lossDetected _ _ =>
        rw [he] at hdrop_pre
        exact hdrop_pre.elim
      | _ =>
        exact ⟨Or.inl (le_of_eq hss_eq), Nat.le_of_lt hlt_cw, le_of_eq hss_eq⟩

/-! ### Full frame theorem for `output.Conn.restart_after_idle` & formal counterexamples -/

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
    exact ⟨rfl, hlt, hiw, hss, hmss, hrec, hrv, hda, hrp, hre⟩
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
    exact ⟨rfl, hlt, hiw, hss, hmss, hrec, hrv, hda, hrp, hre⟩

private theorem two_mul_le_initialWindow (m : Nat) : 2 * m ≤ initialWindow m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-- **Formal Counterexample 1 (Source Quench):**
If the last non-reaction trigger with no following `.congestion` is `.icmp ti ic`
with `ic.sourceQuench = true`, then `output.Conn.restart_after_idle ... = ok (true, restarted)`
strictly lowers `cwnd` (`restarted.congestion.cwnd.val < row.congestion.cwnd.val`),
refuting `TcpProtoSpec.CongestionStepOk` (which asks `c.cwnd = pc.cwnd`). -/
theorem restart_after_idle_sourceQuench_ne_stepOk {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restarted : conn.Conn B E) (now : U64)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (hrun : output.Conn.restart_after_idle bR bM eR eM row now = ok (true, restarted))
    {M : Type} (a : Agreed) (tr : List (Entry M)) {j ti : Nat} {ic : IcmpError M}
    {pc : CongestionVars}
    (hlt : lastTrigger tr = some (j, .icmp ti ic))
    (hno_cong : (tr.drop (j + 1)).any Entry.isCongestion = false)
    (hsq : ic.sourceQuench = true)
    (hpc : pc.cwnd = row.incarnation.congestion.cwnd.val) :
    ¬ CongestionStepOk a tr (some pc)
      ⟨restarted.incarnation.congestion.cwnd.val,
        restarted.incarnation.congestion.ssthresh.val,
        restarted.incarnation.congestion.mss.val⟩ := by
  have hframe := restart_after_idle_full_frame bR bM eR eM row restarted now mssBound hrun
  have hcw_lt : restarted.incarnation.congestion.cwnd.val < row.incarnation.congestion.cwnd.val :=
    hframe.cwnd_lt
  intro hstep
  unfold CongestionStepOk at hstep
  simp only [hlt, hno_cong, Bool.false_eq_true, ↓reduceIte, hsq] at hstep
  have hcw_eq : restarted.incarnation.congestion.cwnd.val = pc.cwnd := hstep.2.1
  omega

/-- **Formal Counterexample 2 (Zero-Window-Probe `.timerExpired`):**
If the last non-reaction trigger with no following `.congestion` is `.timerExpired ti`
with `earliestOutstanding a (proj (tr.take j)) ≠ none` (reachable on a ZWP
`retransmit_timeout` backoff, where `rtoCong = none`, followed by `plan_new_text`'s
1-byte ZWP), then `output.Conn.restart_after_idle ... = ok (true, restarted)` sets
`cwnd = initialWindow mss ≥ 2 * mss > mss` when `0 < mss ≤ 65535`, refuting
`TcpProtoSpec.CongestionStepOk` (which asks `c.cwnd ≤ c.smss`). -/
theorem restart_after_idle_zwp_timer_ne_stepOk {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restarted : conn.Conn B E) (now : U64)
    (hmss_pos : 0 < row.incarnation.congestion.mss.val)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (hrun : output.Conn.restart_after_idle bR bM eR eM row now = ok (true, restarted))
    {M : Type} (a : Agreed) (tr : List (Entry M)) {j ti : Nat}
    (pc : CongestionVars)
    (hlt : lastTrigger tr = some (j, .timerExpired ti))
    (hno_cong : (tr.drop (j + 1)).any Entry.isCongestion = false)
    (heo : earliestOutstanding a (proj (tr.take j)) ≠ none) :
    ¬ CongestionStepOk a tr (some pc)
      ⟨restarted.incarnation.congestion.cwnd.val,
        restarted.incarnation.congestion.ssthresh.val,
        restarted.incarnation.congestion.mss.val⟩ := by
  have hframe := restart_after_idle_full_frame bR bM eR eM row restarted now mssBound hrun
  have hcw_iw : restarted.incarnation.congestion.cwnd.val =
      initialWindow row.incarnation.congestion.mss.val := hframe.cwnd_iw
  have hmss_eq : restarted.incarnation.congestion.mss = row.incarnation.congestion.mss := hframe.mss
  have h2m := two_mul_le_initialWindow row.incarnation.congestion.mss.val
  intro hstep
  unfold CongestionStepOk at hstep
  simp only [hlt, hno_cong, Bool.false_eq_true, ↓reduceIte] at hstep
  have hcw_smss : restarted.incarnation.congestion.cwnd.val ≤
      restarted.incarnation.congestion.mss.val := by
    have h2 := hstep.2
    simp only [heo, ↓reduceIte] at h2
    exact h2.1
  rw [hcw_iw, hmss_eq] at hcw_smss
  omega

/-- **Formal Counterexample 3 (Open repair reaction burst):**
If `lastTrigger tr = some (j, .received x m)` with `repairs a (tr.take j) x = true` and every
following entry in `tr` is a reaction (so `reactionEnd tr j = tr.length`), AND
`restarted.congestion.cwnd.val < restarted.congestion.ssthresh.val` (`restarted.state ≠ .TimeWait`),
then appending `.congestion now cv` extends the reaction burst (`reactionEnd tr' j = tr'.length`),
refuting `rowRepairHistory restarted inc'` (`ssthresh ≤ cwnd`). -/
theorem restart_after_idle_repair_ne_repairHistory {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restarted : conn.Conn B E) (now : U64)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (hnotw : row.state ≠ .TimeWait)
    (hrun : output.Conn.restart_after_idle bR bM eR eM row now = ok (true, restarted))
    (hlt_ss : initialWindow row.incarnation.congestion.mss.val < row.incarnation.congestion.ssthresh.val)
    (inc inc' : Inc Msg) {j : Nat} {x : Rx} {m : RecvMore} {t : Nat}
    (hlog : entries inc'.log = entries inc.log ++ [.congestion t
      ⟨restarted.incarnation.congestion.cwnd.val,
        restarted.incarnation.congestion.ssthresh.val,
        restarted.incarnation.congestion.mss.val⟩])
    (hag : inc'.agreed = inc.agreed)
    (hlt : lastTrigger (entries inc.log) = some (j, .received x m))
    (hrep : repairs inc.agreed ((entries inc.log).take j) x = true) :
    ¬ rowRepairHistory restarted inc' := by
  have hframe := restart_after_idle_full_frame bR bM eR eM row restarted now mssBound hrun
  intro hrh
  unfold rowRepairHistory at hrh
  dsimp only at hrh
  rw [hlog, hag] at hrh
  set tr := entries inc.log
  set eIdle : Entry Msg := .congestion t ⟨restarted.incarnation.congestion.cwnd.val,
    restarted.incarnation.congestion.ssthresh.val, restarted.incarnation.congestion.mss.val⟩
  have hjlt := lastTrigger_lt_of_eq_some hlt
  have hjget := lastTrigger_getElem? hlt
  have htail := lastTrigger_reactions_after hlt
  have hlt_len : j < (tr ++ [eIdle]).length := by simp; omega
  have hget' : (tr ++ [eIdle])[j]? = some (.received x m) := by
    rwa [List.getElem?_append_left hjlt]
  have hrep' : repairs inc.agreed ((tr ++ [eIdle]).take j) x = true := by
    rwa [List.take_append_of_le_length (Nat.le_of_lt hjlt)]
  have hre_end : reactionEnd (tr ++ [eIdle]) j = (tr ++ [eIdle]).length := by
    unfold reactionEnd
    dsimp only
    rw [List.drop_append_of_le_length (by omega)]
    have htw : (tr.drop (j + 1) ++ [eIdle]).takeWhile Entry.isReaction =
        tr.drop (j + 1) ++ [eIdle] :=
      takeWhile_eq_self_of_all Entry.isReaction _ fun e' he' => by
        rcases List.mem_append.mp he' with h1 | h2
        · exact htail e' h1
        · obtain rfl := List.mem_singleton.mp h2; rfl
    rw [htw]
    simp only [List.length_append, List.length_drop, List.length_singleton]
    omega
  have hprem : ∀ k, j < k → k < (tr ++ [eIdle]).length → ∀ e', (tr ++ [eIdle])[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ => False
       | .congestion _ c' =>
           reactionEnd (tr ++ [eIdle]) j ≤ k →
           ∀ pc', congestionNow ((tr ++ [eIdle]).take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' hke'
    by_cases hkt_lt : k < tr.length
    · have hkt_get : tr[k]? = some e' := by rwa [List.getElem?_append_left hkt_lt] at hke'
      have hmem_drop : e' ∈ tr.drop (j + 1) := by
        have : (tr.drop (j + 1))[k - (j + 1)]? = some e' := by
          rw [List.getElem?_drop]; simpa [show j + 1 + (k - (j + 1)) = k by omega] using hkt_get
        exact List.mem_of_getElem? this
      have hre_e' := htail e' hmem_drop
      cases e' with
      | lossDetected _ _ | timerExpired _ => cases hre_e'
      | congestion _ _ => exact fun hle _ _ => by omega
      | _ => trivial
    · have hkeq : k = tr.length := by simp at hk2; omega
      subst hkeq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hke'
      obtain rfl := Option.some.inj hke'
      exact fun hle _ _ => by omega
  have hle := (hrh j x m hlt_len hget' hrep' hprem).1 (by rw [hframe.state]; exact hnotw)
  have hss_val : restarted.incarnation.congestion.ssthresh.val = row.incarnation.congestion.ssthresh.val :=
    congrArg UScalar.val hframe.ssthresh
  have hcw_eq : restarted.incarnation.congestion.cwnd.val = initialWindow row.incarnation.congestion.mss.val := hframe.cwnd_iw
  change restarted.incarnation.congestion.ssthresh.val ≤ restarted.incarnation.congestion.cwnd.val at hle
  omega

end StepAndCounterexamples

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

theorem endpointTraceUntimed_snoc_idleCongestion
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (cv : CongestionVars)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hrecord : CongestionRecordOk (cfgOf secret) net a tr cv)
    (hlt_pc : ∀ pc, congestionNow tr = some pc → cv.cwnd < pc.cwnd) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.congestion t cv]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.congestion t cv]) reopened := by
  let e : Entry M := .congestion t cv
  let tr' : List (Entry M) := tr ++ [e]
  have hproj : proj tr' = proj tr := by simp [tr', e, proj, List.filterMap_append, Entry.event?]
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr') := by
    rw [hproj]; exact htr.2.2.2.2.1
  have he_time : (Entry.congestion (Message := M) t cv).time = t := rfl
  have hne_sent : ∀ y n, Entry.congestion (Message := M) t cv ≠ .sent y n := fun _ _ h => by cases h
  have hne_recv : ∀ y n, Entry.congestion (Message := M) t cv ≠ .received y n := fun _ _ h => by cases h
  have hne_user : ∀ t0 c, Entry.congestion (Message := M) t cv ≠ .user t0 c := fun _ _ h => by cases h
  have hne_ref : ∀ t0 c er, Entry.congestion (Message := M) t cv ≠ .refused t0 c er := fun _ _ _ h => by cases h
  have hne_rtt : ∀ t0 r, Entry.congestion (Message := M) t cv ≠ .rtt t0 r := fun _ _ h => by cases h
  have hne_icmp : ∀ t0 ie, Entry.congestion (Message := M) t cv ≠ .icmp t0 ie := fun _ _ h => by cases h
  have hne_loss : ∀ t0 y, Entry.congestion (Message := M) t cv ≠ .lossDetected t0 y := fun _ _ h => by cases h
  have hne_cl : ∀ t0 c, Entry.congestion (Message := M) t cv ≠ .wire (.closed t0 c) := fun _ _ h => by cases h
  have hne_tim : ∀ t0, Entry.congestion (Message := M) t cv ≠ .timerExpired t0 := fun _ h => by cases h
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
      have hre_le : reactionEnd tr j ≤ reactionEnd (tr ++ [Entry.congestion t cv]) j :=
        reactionEnd_le_snoc tr (.congestion t cv) hjlt
      exact ⟨k, hik, by omega, tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · exact r1Ok_snoc_nonSend cfg a tr e hne_sent hR1
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent z n)
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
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
    · exact hCongRec.snoc_nonSend hne_sent (fun ti c same => by
        cases same
        exact hrecord)
    -- CaPerRttOk (no `NotInRxOrLossReaction` needed: `cv.cwnd < pc.cwnd → cv.cwnd - pc.cwnd = 0`)
    · intro i j s n r m' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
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
            List.take_length]
          cases hpc_now : congestionNow tr with
          | none => rfl
          | some pc =>
            have hlt_zero : cv.cwnd - pc.cwnd = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (hlt_pc pc hpc_now))
            simp [hlt_zero]), Nat.add_zero]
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
        have hklt := lt_of_getElem?_snoc_ne_local hk (hne_tim tk)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        have hlt_re := (reactionEnd_lt_of_nonReaction tr hik hklt hk rfl).2
        rw [TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt cfg.rto a tr e hlt_re]
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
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
        fun i ti hi hest hect j y n hij hj hnsyn hnd hnp => ?_,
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
        rw [List.take_append_of_le_length (by omega)] at hest hect
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j y n hij hj hnsyn hnd hnp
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
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
        reactionEnd_le_snoc tr (.congestion t cv) hilt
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
            ∀ t' limit, (tr ++ [Entry.congestion t cv])[i + 1]? ≠ some (.wire (.pathMtuReduced t' limit)) := by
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
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
          reactionEnd_le_snoc tr (.congestion t cv) hilt
        exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
          reactionEnd_le_snoc tr (.congestion t cv) hilt
        exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        by_cases hklt : k < tr.length
        · rw [List.getElem?_append_left hklt] at hk
          rw [List.take_append_of_le_length (by omega)] at hcub hpc
          have hre_lt : reactionEnd tr i < tr.length := by
            have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
              reactionEnd_le_snoc tr (.congestion t cv) hilt
            omega
          have hre_eq := TcpLayerTopTimersAuxRfc.reactionEnd_snoc_of_lt tr e hre_lt
          rw [hre_eq] at hrek hmid
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ => False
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
            List.getElem?_cons_zero, Option.some.injEq, Entry.congestion.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact Nat.le_trans (Nat.le_of_lt (hlt_pc pc hpc)) (Nat.le_add_right _ _)
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_recv r' m'')
        have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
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
               | .lossDetected _ _ | .timerExpired _ => False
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
               | .lossDetected _ _ | .timerExpired _ => False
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
              List.take_length]
            cases hpc_now : congestionNow tr with
            | none => rfl
            | some pc =>
              have hlt_zero : cv.cwnd - pc.cwnd = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (hlt_pc pc hpc_now))
              simp [hlt_zero]), Nat.add_zero]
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
        have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
          reactionEnd_le_snoc tr (.congestion t cv) hilt
        exact ⟨k, tk, cv0, pc, hik, by omega, by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_sent s n)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hss hep hmin
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_false_local tr.length _ (by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Bool.and_false])]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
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
        have hre_le := reactionEnd_le_snoc tr (.congestion t cv) hjlt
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
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
        reactionEnd_le_snoc tr (.congestion t cv) hilt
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
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
        reactionEnd_le_snoc tr (.congestion t cv) hilt
      exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i r m' hi hrep
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv0, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
        reactionEnd_le_snoc tr (.congestion t cv) hilt
      exact ⟨k, tk, cv0, hik, by omega, by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv0, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre_le : reactionEnd tr i ≤ reactionEnd (tr ++ [Entry.congestion t cv]) i :=
        reactionEnd_le_snoc tr (.congestion t cv) hilt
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
      have hre_le : reactionEnd tr j ≤ reactionEnd (tr ++ [Entry.congestion t cv]) j :=
        reactionEnd_le_snoc tr (.congestion t cv) hjlt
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
    (hstep : CongestionStepOk inc.agreed (entries inc.log) (congestionNow (entries inc.log)) cv)
    (hcap : ∀ net, network inc.pair = some net →
      cv.smss ≤ smssCap (cfgOf secret) net inc.agreed (entries inc.log))
    (hsmss_pc : ∀ pc, congestionNow (entries inc.log) = some pc →
      cv.smss ≤ pc.smss ∨ pathConfirmedSinceRecord (entries inc.log) = true)
    (hlt_pc : ∀ pc, congestionNow (entries inc.log) = some pc → cv.cwnd < pc.cwnd)
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened) :
    let eIdle : Entry Msg := .congestion t cv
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
  have hrec : CongestionRecordOk (cfgOf secret) net inc.agreed (entries inc.log) cv :=
    ⟨hstep, hcap net hnet, hsmss_pc⟩
  have ht_entries : ∀ y ∈ entries inc.log, y.time ≤ t :=
    entries_time_le_of_ev_time_le inc.log
      (TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
        (fun x hx ta hta => times (.conn nm x) (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_snoc_idleCongestion cfgOf secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t cv htrace hno
    ht_entries hrec hlt_pc
  have hlog : entries (Inc.appendOwn inc [Ev.entry (.congestion t cv)]).log =
      entries inc.log ++ [.congestion t cv] := by
    rw [appendOwn_entries]
    simp [entries]
  have hproto : (Inc.appendOwn inc [Ev.entry (.congestion t cv)]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry (.congestion t cv)]).toConn.log =
        (Inc.appendOwn inc [Ev.entry (.congestion t cv)]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hlog]
    simp [proj, List.filterMap_append, Entry.event?]
  have hok' : (Inc.appendOwn inc [Ev.entry (.congestion t cv)]).Ok cfgOf secret 0 tcpEndpointConfig := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro ev hev
      change ev ∈ inc.own ++ [Ev.entry (.congestion t cv)] at hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hown ev h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · rw [hlog]; exact htrace'
  have hreads' : HostReads cfgOf secret 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.congestion t cv)]))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry (.congestion t cv)]) := by
    rw [toHostLog_append]
    have hcl : toHostLog [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.congestion t cv)] =
        ([Entry.congestion t cv].map (TcpLayerTopTimersTickReads.tickTag inc.pair)).map (HostEv.conn nm) :=
      TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair [.congestion t cv]
    rw [hcl]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
      [.congestion t cv] times ?_ ?_ ?_ ?_ hok'
    · intro e he; obtain rfl := List.mem_singleton.mp he; rfl
    · intro e he; obtain rfl := List.mem_singleton.mp he; trivial
    · intro t0 hmem'; obtain h := List.mem_singleton.mp hmem'; cases h
    · intro hend
      change ended (Inc.appendOwn inc [Ev.entry (.congestion t cv)]).proto = true at hend
      rw [hproto, live] at hend
      cases hend
  exact ⟨hreads', hok', by rw [hlog]; exact hno', hproto⟩

end EndpointTracePreservation

/-! ## 4. `RowMatchesInc`, `SlotInv`, `RowsInvPlus`, and `IdleRestartReceipt` -/

section ReceiptAndPlus

private theorem entry_congestion_quiet (t : Nat) (cv : CongestionVars) :
    TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.congestion (Message := Msg) t cv) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem congestionNow_snoc_congestion {M : Type} (tr : List (Entry M)) (t : Nat)
    (c : CongestionVars) :
    congestionNow (tr ++ [.congestion t c]) = some c := by
  simp [congestionNow, List.reverse_append]

private theorem repairHist_append_idleCongestion {Bf Rn : Type}
    {row restarted : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat} {cv : CongestionVars}
    (hold : rowRepairHistory row inc)
    (hlog : entries inc'.log = entries inc.log ++ [.congestion t cv])
    (hag : inc'.agreed = inc.agreed)
    (_hcv : cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩)
    (hcw_iw : restarted.congestion.cwnd.val = initialWindow row.congestion.mss.val)
    (hlt_cw : cv.cwnd < row.congestion.cwnd.val)
    (hss_eq : restarted.congestion.ssthresh = row.congestion.ssthresh)
    (_hmss_eq : restarted.congestion.mss = row.congestion.mss)
    (_hst_eq : restarted.state = row.state)
    (hpc_some : ∃ pc, congestionNow (entries inc.log) = some pc ∧
      pc.cwnd = row.congestion.cwnd.val ∧ pc.ssthresh = row.congestion.ssthresh.val ∧
      pc.smss = row.congestion.mss.val)
    (hres : IdleRestartStepResidual inc.agreed (entries inc.log)) :
    rowRepairHistory restarted inc' := by
  unfold rowRepairHistory at hold ⊢
  dsimp only at hold ⊢
  rw [hlog, hag]
  set tr := entries inc.log with htr
  let e : Entry Msg := .congestion t cv
  let tr' := tr ++ [e]
  intro i x0 m0 hi hget hrep hprem
  have hiL : i < tr.length := lt_of_getElem?_snoc_ne_local hget (fun h => by cases h)
  have hget' : tr[i]? = some (.received x0 m0) := by rwa [List.getElem?_append_left hiL] at hget
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rwa [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by simp [tr']; omega) e' (by rwa [List.getElem?_append_left hk2])
    cases e' <;> try exact h
    intro hre' pc' hpc'
    have hre_lt : reactionEnd tr i < tr.length := Nat.lt_of_le_of_lt hre' hk2
    have hre_eq' := TcpLayerTopTimersAuxRfc.reactionEnd_snoc_of_lt tr e hre_lt
    exact h (by rw [hre_eq']; exact hre') pc' (by rwa [List.take_append_of_le_length (by omega)])
  obtain ⟨hssOld, _⟩ := hold i x0 m0 hiL hget' hrep' hprem'
  obtain ⟨pc, hpc_tr, hpc_cw, hpc_ss, hpc_mss⟩ := hpc_some
  have hcase_lt : reactionEnd tr i < tr.length → False := by
    intro hre_i_lt
    have hre_i_snoc := TcpLayerTopTimersAuxRfc.reactionEnd_snoc_of_lt tr e hre_i_lt
    have hre_le_len : reactionEnd (tr ++ [e]) i ≤ tr.length := by rw [hre_i_snoc]; omega
    have hk_end := hprem tr.length (by omega) (by simp [tr']) e
      (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
    dsimp only [e] at hk_end
    have hle := hk_end hre_le_len pc
      (by rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]; exact hpc_tr)
    omega
  refine ⟨fun h => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (TcpLayerTopDataRfc.reactionEnd_le_length tr i hiL) with hre_lt | hre_eq
    · exact absurd hre_lt hcase_lt
    · have htw_len : ((tr.drop (i + 1)).takeWhile Entry.isReaction).length = (tr.drop (i + 1)).length := by
        unfold reactionEnd at hre_eq
        simp only [List.length_drop] at hre_eq ⊢
        omega
      have htail : ∀ e' ∈ tr.drop (i + 1), e'.isReaction = true :=
        takeWhile_all_true Entry.isReaction (tr.drop (i + 1)) htw_len
      have hlt_tr : lastTrigger tr = some (i, .received x0 m0) :=
        lastTrigger_eq_of_nonReaction_tail hiL hget' rfl htail
      have hres2 := hres.2
      unfold IdleRestartTriggerResidual at hres2
      rw [hlt_tr] at hres2
      dsimp only at hres2
      cases hcong : (tr.drop (i + 1)).any Entry.isCongestion with
      | true =>
        simp only [hcong, ↓reduceIte] at hres2
        have hss_iw := hres2 hrep' pc hpc_tr
        rw [hss_eq, ← hpc_ss, hcw_iw, ← hpc_mss]
        exact hss_iw
      | false =>
        simp only [hcong, Bool.false_eq_true, ↓reduceIte] at hres2
        unfold repairs at hrep'
        cases hep : (lossEpisode inc.agreed (tr.take i)).1 with
        | none => rw [hep] at hrep'; cases hrep'
        | some ep =>
          rw [hep] at hrep'
          simp only [Bool.and_eq_true] at hrep'
          rw [hrep'.2] at hres2
          simp only [↓reduceIte] at hres2
          rw [hres2.1] at hep
          cases hep
  · intro i' s n hii' hi' hget2 _ _ _ _ _
    have hi'L : i' < tr.length := lt_of_getElem?_snoc_ne_local hget2 (fun h => by cases h)
    have hget2' : tr[i']? = some (.sent s n) := by rwa [List.getElem?_append_left hi'L] at hget2
    exact False.elim (hcase_lt (reactionEnd_lt_of_nonReaction tr hii' hi'L hget2' rfl).2)

private theorem dupAcks_snoc_congestion {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    dupAcks a (tr ++ [.congestion t cv]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem lossEpisode_snoc_congestion {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    lossEpisode a (tr ++ [.congestion t cv]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem rtoRecoveryPoint_snoc_congestion {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (cv : CongestionVars) :
    rtoRecoveryPoint a (tr ++ [.congestion t cv]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem rtoAfter_snoc_congestion (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) :
    rtoAfter p a (tr ++ [.congestion t cv]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  have hp : proj (tr ++ [Entry.congestion (Message := Msg) t cv]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  simp only [hp, Bool.and_assoc, Bool.and_not_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem lastSend_snoc_congestion (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) (y : UInt32) :
    lastSend p a (tr ++ [.congestion t cv]) y = lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem lt32_self_false (s : UInt32) : lt32 s s = false := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  simp [TcpProtoSpec.Before.lt32]

private theorem acksNew_false_of_isDuplicateAck (a : Agreed) (p : List Event) (x : Rx)
    (hdup : isDuplicateAck a p x = true) : acksNew a p x = false := by
  unfold isDuplicateAck at hdup
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at hdup
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hact, hack⟩, hiss⟩, _⟩, _⟩, _⟩, _⟩, heq⟩, _⟩ := hdup
  have huna : (sndState a (p ++ [.received x])).una = (sndState a p).una := by
    change ((withPrefix (p ++ [.received x])).foldl (sndStep a) SndState.init).una = (sndState a p).una
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (sndStep a (sndState a p) (p, .received x)).una = (sndState a p).una
    dsimp only [sndStep]
    rw [hact, hack, hiss]
    simp [heq, lt32_self_false]
  unfold acksNew
  rw [huna, lt32_self_false]

private theorem inRecovery_foldl_reactions {M : Type} (a : Agreed) (pre ys : List (Entry M))
    (hr : inRecovery a pre = true)
    (hys : ∀ e ∈ ys, e.isReaction = true) :
    inRecovery a (pre ++ ys) = true := by
  induction ys generalizing pre with
  | nil => simpa using hr
  | cons y ys ih =>
    rw [show pre ++ y :: ys = (pre ++ [y]) ++ ys by simp]
    apply ih (pre ++ [y]) _ (fun e he => hys e (List.mem_cons_of_mem _ he))
    have hyr : y.isReaction = true := hys y List.mem_cons_self
    unfold inRecovery at hr ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases y with
    | received _ _ | timerExpired _ => cases hyr
    | congestion _ _ => simp only [hr, Bool.true_or]
    | _ => exact hr

private theorem fastRetransmitRecord_of_reaction_prefix {M : Type} (a : Agreed)
    (tr : List (Entry M)) {j : Nat} {e : Entry M}
    (hlt : lastTrigger tr = some (j, e)) :
    ∀ k, j < k → k < tr.length → fastRetransmitRecord a (tr.take k) = fastRetransmitRecord a tr := by
  intro k hk1 hk2
  have hlt_k : lastTrigger (tr.take k) = some (j, e) := by
    have hget := lastTrigger_getElem? hlt
    have henr := lastTrigger_isNonReaction hlt
    have htail := lastTrigger_reactions_after hlt
    refine lastTrigger_eq_of_nonReaction_tail (by simp [List.length_take]; omega)
      (by rw [List.getElem?_take, ite_eq_left hk1]; exact hget) henr ?_
    intro e' he'
    have hdrop : (tr.take k).drop (j + 1) = (tr.drop (j + 1)).take (k - (j + 1)) := by
      rw [List.drop_take]
    rw [hdrop] at he'
    exact htail e' (List.mem_of_mem_take he')
  unfold fastRetransmitRecord
  rw [hlt_k, hlt]
  cases e with
  | received x _ | lossDetected t y =>
    have htake : (tr.take k).take j = tr.take j := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hk1)]
    dsimp only; rw [htake]
  | _ => rfl

private theorem inRecovery_snoc_congestion_of_residual {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (cv : CongestionVars)
    (hres : IdleRestartStepResidual a tr) :
    inRecovery a (tr ++ [.congestion t cv]) = inRecovery a tr := by
  have hunfold : inRecovery a (tr ++ [.congestion t cv]) = (inRecovery a tr || fastRetransmitRecord a tr) := by
    unfold inRecovery
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  rw [hunfold]
  cases hfr : fastRetransmitRecord a tr with
  | false => simp
  | true =>
    suffices hrec : inRecovery a tr = true by simp [hrec]
    cases hlt : lastTrigger tr with
    | none =>
      unfold fastRetransmitRecord at hfr
      rw [hlt] at hfr
      cases hfr
    | some p =>
      rcases p with ⟨j, e⟩
      have hcong_drop : (tr.drop (j + 1)).any Entry.isCongestion = true := by
        cases hcong : (tr.drop (j + 1)).any Entry.isCongestion with
        | true => rfl
        | false =>
          exfalso
          have hres2 := hres.2
          unfold IdleRestartTriggerResidual at hres2
          rw [hlt] at hres2
          dsimp only at hres2
          rw [hcong] at hres2
          cases he : e with
          | lossDetected t0 y0 => rw [he] at hres2; exact hres2
          | received x m =>
            rw [he] at hres2
            dsimp only at hres2
            unfold fastRetransmitRecord at hfr
            rw [hlt, he] at hfr
            dsimp only at hfr
            have hdup : isDuplicateAck a (proj (tr.take j)) x = true := by
              unfold entersFastRecovery at hfr
              simp only [Bool.and_eq_true] at hfr
              exact hfr.1.1.1
            have han : acksNew a (proj (tr.take j)) x = false :=
              acksNew_false_of_isDuplicateAck a (proj (tr.take j)) x hdup
            rw [han] at hres2
            simp only [Bool.false_eq_true, ↓reduceIte] at hres2
            have h2 : dupAcks a (tr.take j) = 2 := by
              unfold entersFastRecovery at hfr
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
              exact hfr.1.1.2
            have hjlt := lastTrigger_lt_of_eq_some hlt
            have hjget := lastTrigger_getElem? hlt
            rw [he] at hjget
            have htake_j1 : tr.take (j + 1) = tr.take j ++ [.received x m] := by
              have := List.take_succ_eq_append_getElem hjlt
              have hget_j : tr[j]'hjlt = .received x m :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hjget])
              simpa [hget_j] using this
            have hdup_j1 : dupAcks a (tr.take (j + 1)) = 3 := by
              rw [htake_j1]
              unfold dupAcks
              rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
              dsimp only
              change (if acksNew a (proj (tr.take j)) x then 0
                else if isDuplicateAck a (proj (tr.take j)) x then dupAcks a (tr.take j) + 1
                else dupAcks a (tr.take j)) = 3
              rw [han, hdup, h2]
              rfl
            simp only [hdup, hdup_j1, show decide (3 ≤ 2) = false by decide,
              Bool.false_and, Bool.not_false, Bool.true_and, hfr, Bool.not_true,
              Bool.false_eq_true] at hres2
          | _ =>
            unfold fastRetransmitRecord at hfr
            rw [hlt, he] at hfr
            cases hfr
      obtain ⟨c_ev, hmem_c, hc_is⟩ := List.any_eq_true.mp hcong_drop
      obtain ⟨k_off, hget_off⟩ := List.mem_iff_getElem?.mp hmem_c
      have hk_drop_lt : k_off < (tr.drop (j + 1)).length := (List.getElem?_eq_some_iff.mp hget_off).1
      have hjlt := lastTrigger_lt_of_eq_some hlt
      let k := j + 1 + k_off
      have hk_lt : k < tr.length := by simp at hk_drop_lt; omega
      have hget_k : tr[k]? = some c_ev := by
        rw [List.getElem?_drop] at hget_off
        simpa [k] using hget_off
      cases c_ev with
      | congestion tc vc =>
        have hsplit : tr = (tr.take k ++ [.congestion tc vc]) ++ tr.drop (k + 1) := by
          have h1 := (List.take_append_drop k tr).symm
          have h2 : tr.drop k = tr[k] :: tr.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
          have h3 : tr[k] = .congestion tc vc :=
            Option.some.inj (by rw [← hget_k, List.getElem?_eq_getElem hk_lt])
          rw [h2, h3] at h1
          simpa [List.append_assoc] using h1
        have hr_step : inRecovery a (tr.take k ++ [.congestion tc vc]) = true := by
          unfold inRecovery
          rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (inRecovery a (tr.take k) || fastRetransmitRecord a (tr.take k)) = true
          rw [fastRetransmitRecord_of_reaction_prefix a tr hlt k (by omega) hk_lt, hfr, Bool.or_true]
        rw [hsplit]
        refine inRecovery_foldl_reactions a (tr.take k ++ [.congestion tc vc]) (tr.drop (k + 1)) hr_step ?_
        intro e' he'
        have he'_mem : e' ∈ tr.drop (j + 1) := by
          obtain ⟨m', hm'⟩ := List.mem_iff_getElem?.mp he'
          rw [List.getElem?_drop] at hm'
          have : (tr.drop (j + 1))[k_off + 1 + m']? = some e' := by
            rw [List.getElem?_drop]
            simpa [k, Nat.add_assoc] using hm'
          exact List.mem_of_getElem? this
        exact lastTrigger_reactions_after hlt e' he'_mem
      | _ => cases hc_is

private theorem rtoAtReaction_snoc_congestion (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (t : Nat) (cv : CongestionVars) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ [.congestion t cv]) j = rtoAtReaction p a tr j := by
  have hre : (Entry.congestion (Message := Msg) t cv).isReaction = true := rfl
  rcases reactionEnd_snoc_reaction_cases tr (.congestion t cv) hre hj with ⟨hlt, _⟩ | ⟨hend, hsucc⟩
  · exact TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt p a tr (.congestion t cv) hlt
  · unfold rtoAtReaction
    rw [hsucc, hend, show tr.length + 1 = (tr ++ [Entry.congestion t cv]).length by simp,
      List.take_length, List.take_length]
    exact congrArg RtoState.rto (rtoAfter_snoc_congestion p a tr t cv)

private theorem sentOnce_snoc_congestion (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.congestion t cv]) i s ↔ sentOnce a tr i s := by
  let e : Entry Msg := .congestion t cv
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

private def idleRestartChangedParts : List Part := [.congestion]

private def idleRestartKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns,
   .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall,
   .pfx, .ecnF, .karnF, .pathRoom, .ackAllowance, .listenCarried, .settingsRead]

private theorem idleRestart_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cv : CongestionVars)
    (started : phase inc.agreed inc.proto ≠ .start)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.congestion t cv]) inc.start.isReopened) :
    let eIdle : Entry Msg := .congestion t cv
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    ∀ o ∈ idleRestartKept, o.Kept nm l inc (l ++ esIdle) [Ev.entry eIdle] := by
  dsimp only
  set eIdle : Entry Msg := .congestion t cv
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
    exact entry_congestion_quiet t cv
  have hstall_q : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨entry_congestion_quiet t cv,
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
  cases o <;>
    first
    | exact False.elim ((by decide : _ ∉ idleRestartKept) ho)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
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
    exact ⟨rtoAfter_snoc_congestion tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv,
      fun y => lastSend_snoc_congestion tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv y⟩
  case stall =>
    refine ⟨by rw [hproj_eq], fun y hout => ?_⟩
    obtain ⟨_, hstall, hprobes, _⟩ := TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
      inc.agreed y t es (entries inc.log) hstall_q hout
    exact ⟨hstall, hprobes, fun k hss =>
      TcpLayerTopTimersTickRtoRmiLog.sameStall_append inc.agreed _ es y k hquiet hss⟩
  case pfx => exact ⟨es, rfl⟩
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries, hproto] at h ⊢
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hft
    have hsn_s : sentNew inc.agreed (entries inc.log ++ [eIdle]) = sentNew inc.agreed (entries inc.log) :=
      TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed [eIdle] (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [eIdle] at h; cases h)
    have hlro : lastReductionOffset inc.agreed (entries inc.log ++ [eIdle]) =
        lastReductionOffset inc.agreed (entries inc.log) ∨
        lastReductionOffset inc.agreed (entries inc.log ++ [eIdle]) =
          some (sentNew inc.agreed (entries inc.log)) := by
      unfold lastReductionOffset
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [eIdle]
      cases congestionNow (entries inc.log) with
      | none => exact Or.inl rfl
      | some pc =>
        dsimp only
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hred_imp : reducedThisWindow inc.agreed (entries inc.log) = true →
        reducedThisWindow inc.agreed (entries inc.log ++ [eIdle]) = true := by
      intro hred
      unfold reducedThisWindow at hred ⊢
      rw [hproj_eq, hsn_s]
      rcases hlro with hlro | hlro
      · rw [hlro]; exact hred
      · rw [hlro]; simp
    refine ⟨e1, e2, e3, e4, e5, e6, fun hred => hred_imp (e7 hred), e8, ?_, ?_⟩
    · intro hntw i x m hi hact hece hmay hred c hc hcw hmid
      have hilt : i < (entries inc.log).length :=
        lt_of_getElem?_snoc_ne_local hi (fun h0 => by dsimp only [eIdle] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
      have hmid' : ∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) :=
        fun j hij hjl e' hj => hmid j hij (by simp; omega) e' (by rwa [List.getElem?_append_left hjl])
      obtain ⟨h1, h2⟩ := e9 hntw i x m hi hact hece hmay hred c hc hcw hmid'
      refine ⟨h1, ?_⟩
      rw [rtoAtReaction_snoc_congestion tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv hilt]
      exact h2
    · rcases hlro with hlro | hlro
      · rw [hlro, hsn_s]
        exact ⟨e10, e11⟩
      · exact TcpLayerTopInv.reductionWindow_at_sent (hlro.trans (congrArg some hsn_s.symm)) e11
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries] at h ⊢
    obtain ⟨k1, k2⟩ := h hft
    refine ⟨fun ha => ?_, fun hst hna i s n hi hget hss honce y hy1 hy2 hocc => ?_⟩
    · obtain ⟨h1, h2, i, s, n, hi, hget, hs_at, hss, honce, hocc⟩ := k1 ha
      refine ⟨h1, h2, i, s, n, by simp; omega, by rwa [List.getElem?_append_left hi], hs_at,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt hi)],
        (sentOnce_snoc_congestion inc.agreed (entries inc.log) t cv hi s).mpr honce, hocc⟩
    · have hilt : i < (entries inc.log).length :=
        lt_of_getElem?_snoc_ne_local hget (fun h0 => by dsimp only [eIdle] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
      have honce0 := (sentOnce_snoc_congestion inc.agreed (entries inc.log) t cv hilt s).mp honce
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
      (entries inc.log ++ [.congestion now.val
        ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩])
      inc.start.isReopened)
    (hres : IdleRestartStepResidual inc.agreed (entries inc.log)) :
    let cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
      restarted.congestion.mss.val⟩
    let nm := slotRecordId i row
    let eIdle : Entry Msg := .congestion now.val cv
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    let inc' := Inc.appendOwn inc [Ev.entry eIdle]
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ esIdle) nm restarted inc' := by
  dsimp only
  set cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
    restarted.congestion.mss.val⟩
  set nm := slotRecordId i row
  set eIdle : Entry Msg := .congestion now.val cv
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
  have unchanged : ∀ p, p ∉ idleRestartChangedParts → p.Same row restarted := by
    intro p hp
    cases p
    case congestion => exact absurd (by decide : Part.congestion ∈ idleRestartChangedParts) hp
    all_goals
      dsimp only [Part.Same]
      try rw [hframe.eq]
      repeat (first | exact rfl | apply And.intro)
  have kept := idleRestart_log_kept nm l inc now.val cv hstarted hno'
  have bounds := rowBounds_of_rowsInv hRows hslot
  refine rowMatchesInc_frame hrm bounds idleRestartChangedParts unchanged idleRestartKept kept ?_
  frame_rest
  case listen_sync =>
    intro hlisten
    rw [unchanged .state (by decide)] at hlisten
    rw [hlisten] at four
    exact absurd four (by simp [HasFourTuple])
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
    obtain ⟨⟨pc, hpc, hpc_cw, hpc_ss, hpc_mss⟩, hm1, hm2, hda1, hda2, hrec1, hrec2, hep, hrto,
        hhas, hlast, hcongH⟩ := hrm.cong_sync four hest
    have hlt_cw : cv.cwnd < row.congestion.cwnd.val := hframe.cwnd_lt
    have hss_eq : restarted.congestion.ssthresh = row.congestion.ssthresh := hframe.ssthresh
    have hmss_eq : restarted.congestion.mss = row.congestion.mss := hframe.mss
    have hrec_eq : restarted.congestion.recovery = row.congestion.recovery := hframe.recovery
    have hrecpt_eq : restarted.congestion.recover = row.congestion.recover := hframe.recover
    have hdup_eq : restarted.congestion.duplicate_acks = row.congestion.duplicate_acks := hframe.duplicate_acks
    have hre_eq : restarted.congestion.round_end = row.congestion.round_end := hframe.round_end
    have hlog_eq : entries inc'.log = entries inc.log ++ [eIdle] := hent
    have hquiet : ∀ e ∈ [eIdle], TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := fun e he => by
      obtain rfl := List.mem_singleton.mp he; exact entry_congestion_quiet now.val cv
    have hcn_after : congestionNow (entries inc'.log) = some cv := by
      rw [hlog_eq]; exact congestionNow_snoc_congestion (entries inc.log) now.val cv
    have hdup_after : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact dupAcks_snoc_congestion _ _ now.val cv
    have hrec_after : inRecovery inc'.agreed (entries inc'.log) = inRecovery inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact inRecovery_snoc_congestion_of_residual _ _ now.val cv hres
    have hep_after : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact lossEpisode_snoc_congestion _ _ now.val cv
    have hrto_after : rtoRecoveryPoint inc'.agreed (entries inc'.log) = rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact rtoRecoveryPoint_snoc_congestion _ _ now.val cv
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
      refine ⟨?_, ?_,
        repairHist_append_idleCongestion hrepH hlog_eq hagr rfl hframe.cwnd_iw hlt_cw hss_eq hmss_eq
          hframe.state ⟨pc, hpc, hpc_cw, hpc_ss, hpc_mss⟩ hres⟩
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
      · intro k s0 n0 hk hget hss_s y hy1 hy2 hocc
        have hkL : k < (entries inc.log).length := by
          rw [hlog_eq] at hk hget
          exact lt_of_getElem?_snoc_ne_local hget (fun h => by dsimp only [eIdle] at h; cases h)
        rw [hlog_eq, List.getElem?_append_left hkL] at hget
        rw [hlog_eq, hagr, List.take_append_of_le_length (Nat.le_of_lt hkL)] at hss_s
        rw [hframe.send] at hy1 hy2
        have hcold := havoid k s0 n0 hkL hget hss_s y hy1 hy2 hocc
        have hz : cv.cwnd - pc.cwnd = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (by omega))
        have sums := TcpLayerTopTimersTickRtoRmiLog.avoidance_sum_snoc_zero inc.agreed (entries inc.log)
          eIdle k (by dsimp only [eIdle]; rw [hpc]; dsimp only; split_ifs <;> first | exact hz | rfl)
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
             clear havoid hcold sums hrepH hprev hhas hlast hrto hep hrm hRows hres hrun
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
             clear havoid hcold sums hmax_le hrepH hprev hhas hlast hrto hep hrm hRows hres hrun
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
      [Ev.entry (.congestion clk.val cv)])
    (hinc' : inc' = Inc.appendOwn inc [Ev.entry (.congestion clk.val cv)])
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok (true, restarted))
    (_hcv : cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i row) inc.pair (.congestion clk.val cv)])
      (slotRecordId i row) restarted inc')
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened) :
    SlotInv laws config key cs'
      (l ++ [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i row) inc.pair (.congestion clk.val cv)])
      clk ro ao i restarted := by
  have hm_bound : row.congestion.mss.val ≤ 65535 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := hold.slot_wf
    exact (hft four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted clk hm_bound hrun
  set nm := slotRecordId i row
  set esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.congestion clk.val cv)]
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := hold.slot_wf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, inc_old, hlast_old, hrm_old, _⟩ := hft four
    rw [hlast] at hlast_old
    obtain rfl := Option.some.inj hlast_old
    exact ⟨rfl, hlive, hlast, hrm_old⟩
  have hlog' : entries inc'.log = entries inc.log ++ [.congestion clk.val cv] := by
    rw [hinc', appendOwn_entries]; simp [entries]
  have hproto' : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
    rw [show entries inc'.log = entries inc.log ++ [.congestion clk.val cv] from hlog']
    simp [proj, List.filterMap_append, Entry.event?]
  have hagr' : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hcong_wf : CongestionWf restarted.congestion restarted.cc.cubic := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := hold.slot_wf
    have hwf := (hft four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨by rw [hframe.mss]; exact hwf.1,
      by rw [hframe.recover]; exact hwf.2.1,
      by rw [hframe.recover]; exact hwf.2.2⟩
  refine
    { row_now_le := by rw [hframe.now]; exact hold.row_now_le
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
        obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16⟩ := hold.slot_wf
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
            by rw [hframe.send]; exact a5, by rw [hframe.send]; exact a6,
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
          hframe.keep_alive_owed, hframe.idle, keepAliveDeadline, userTimeoutDeadline,
          hframe.keep_alive_from, hframe.outstanding_since, hframe.last_heard, hframe.send,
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
          hframe.rtt] using hold.unacked_rto_armed inc t0 ha_old heo
      zwp_armed := fun inc0 b ha hpaw hlen => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at hpaw
        simpa only [hframe.send, hframe.send_buffer, RowReadyOrDeferred, hframe.owes,
          hframe.cold_mask, hframe.timers, hframe.rtt] using
          hold.zwp_armed inc b ha_old hpaw (by rw [← hframe.send_buffer]; exact hlen)
      fin_queued_progress := fun inc0 ha hfin => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, hframe.owes, hframe.cold_mask, hframe.send,
          hframe.timers, hframe.rtt] using
          hold.fin_queued_progress inc ha_old (by rw [← hframe.send]; exact hfin)
      fin_queued_ready := fun inc0 ha hfin huna hlen => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, hframe.owes, hframe.cold_mask] using
          hold.fin_queued_ready inc ha_old (by rw [← hframe.send]; exact hfin)
            (by rw [← hframe.send]; exact huna) (by rw [← hframe.send_buffer]; exact hlen)
      unsent_progress := fun inc0 ha hft hns hlen huna => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, hframe.owes, hframe.cold_mask, hframe.timers,
          hframe.rtt] using hold.unsent_progress inc ha_old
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
    (hclk : s.clock = TcpLayerTopTimersChosen.effNow s now)
    (hplan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerTopTimersChosen.effNow s now) =
        ok (true, restarted))
    (hcap : ∀ inc net, (cs (slotRecordId i row)).getLast? = some inc →
      network inc.pair = some net →
      row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log))
    (hres : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      IdleRestartStepResidual inc.agreed (entries inc.log)) :
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (TcpLayerTopTimersChosen.effNow s now).val esIdle ∧
      OnTime r l esIdle (TcpLayerTopTimersChosen.effNow s now).val
        (TcpLayerTopTimersChosen.effNow s now).val ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        ∃ cv, cs' (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++
          [Inc.appendOwn inc [Ev.entry (.congestion s.clock.val cv)]] ∧
          cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩) := by
  dsimp only
  obtain ⟨four, noTw, noSs, noSr⟩ := plan_text_pos_open_state
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row plan hplan hpos
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := hold.slot_wf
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
  let eIdle : Entry Msg := .congestion s.clock.val cv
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
  have hres_inc := hres inc hlast
  have hest := established_of_open_state_of_closing hold hrm hplan hpos four noTw noSs noSr hres_inc.1
  obtain ⟨⟨pc, hpc, hpc_cw, hpc_ss, hpc_mss⟩, _⟩ := hrm.cong_sync four hest
  have hlt_cw : cv.cwnd < pc.cwnd := by rw [hpc_cw]; exact hframe.cwnd_lt
  have hss_eq : cv.ssthresh = pc.ssthresh := by rw [hpc_ss]; exact congrArg UScalar.val hframe.ssthresh
  have hsmss_eq : cv.smss = pc.smss := by rw [hpc_mss]; exact congrArg UScalar.val hframe.mss
  have hstep : CongestionStepOk inc.agreed (entries inc.log) (congestionNow (entries inc.log)) cv := by
    rw [hpc]
    exact congestionStepOk_of_idleRestart hest hpc hlt_cw hss_eq hres_inc
  have hlt_pc : ∀ pc0, congestionNow (entries inc.log) = some pc0 → cv.cwnd < pc0.cwnd := by
    intro pc0 h0; rw [hpc] at h0; obtain rfl := Option.some.inj h0; exact hlt_cw
  have hsmss_pc : ∀ pc0, congestionNow (entries inc.log) = some pc0 →
      cv.smss ≤ pc0.smss ∨ pathConfirmedSinceRecord (entries inc.log) = true := by
    intro pc0 h0; rw [hpc] at h0; obtain rfl := Option.some.inj h0; exact Or.inl (le_of_eq hsmss_eq)
  have hcap' : ∀ net, network inc.pair = some net →
      cv.smss ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) := by
    intro net hnet
    change restarted.congestion.mss.val ≤ _
    rw [congrArg UScalar.val hframe.mss]
    exact hcap inc net hlast hnet
  obtain ⟨hR', hok', hno', hproto'⟩ := hostReads_append_idleRestart cv hR hrm.in_names hcs_eq
    hRel.clock_inv.host_time_le hrm.not_ended hstep hcap' hsmss_pc hlt_pc hrm.no_pending_obl
  have hno_raw : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [eIdle]) inc.start.isReopened := by
    have hent : entries (Inc.appendOwn inc [Ev.entry eIdle]).log = entries inc.log ++ [eIdle] := by
      rw [appendOwn_entries]; simp [entries]
    change NoPendingEndpointObligations tcpEndpointConfig (Inc.appendOwn inc [Ev.entry eIdle]).agreed
      (entries inc.log ++ [eIdle]) (Inc.appendOwn inc [Ev.entry eIdle]).start.isReopened
    rw [← hent]
    exact hno'
  have hrm' := rowMatchesInc_after_idleRestart hRows hslot hrm four noTw noSs noSr mssBound hrun_clk hno_raw hres_inc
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
    TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log hRel hslot hup id id
      hframe.generation hframe.ends hframe.bound hframe.reset hlive (Or.inl hframe.state)
      (fun _ hd => ⟨hlive, by simpa only [hframe.cold_mask] using hd⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair [eIdle])
      (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (fun e he t => by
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
  have hAt : (tcpHostForm config.receive_bytes key).At (TcpLayerTopTimersChosen.effNow s now).val esIdle := by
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
      (TcpLayerTopTimersChosen.effNow s now).val (TcpLayerTopTimersChosen.effNow s now).val := by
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
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hli0, hft0⟩ :=
          (slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot0).slot_wf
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

/-- Direct producer of `TcpLayerTopTimersOfferRow.IdleRestartReceipt` from the
`smssCap` side condition and `IdleRestartStepResidual`. (Notice `idleRestartReceipt_plus`
below discharges `smssCap` unconditionally from `RowsInvPlus`.) -/
theorem idleRestartReceipt_of_residual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (hcap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      {i : Usize} {row : conn.Conn Bf Rn} {plan : output.Plan} {inc : Inc Msg} {net : Network},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s i row →
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
      plan.text > 0#u64 →
      (cs (slotRecordId i row)).getLast? = some inc →
      network inc.pair = some net →
      row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log))
    (hres : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      {i : Usize} {row : conn.Conn Bf Rn} {plan : output.Plan} {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s i row →
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
      plan.text > 0#u64 →
      (cs (slotRecordId i row)).getLast? = some inc →
      IdleRestartStepResidual inc.agreed (entries inc.log)) :
    TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key := by
  intro s cs l h i row restarted back plan now hRel hR hRows hnb hdue hslot hmut hclk _ _ _
    hplan hpos hrun
  obtain ⟨esIdle, cs', hRel', hR', hRows', hnb', hdue', hAt, hOnTime, _⟩ :=
    idleRestart_step now hRel hR hRows hnb hdue hslot hmut hclk hplan hpos hrun
      (fun inc net hlast hnet => hcap hRel hR hRows hslot hplan hpos hlast hnet)
      (fun inc hlast => hres hRel hR hRows hslot hplan hpos hlast)
  exact ⟨esIdle, cs', hRel', hR', hRows', hnb', hdue', hAt, hOnTime⟩

/-- `RowsInvPlus` version of the idle-restart receipt: `smssCap` is discharged
from `RowPathCong.smss_le_smssCap` and `routeFree_of_kept`, and the CLOSING half
of `IdleRestartStepResidual` from `RowReads.closing_no_text`
(`established_of_open_state`), leaving `IdleRestartTriggerResidual` and
preserving `RowsInvPlus` on the post-state. -/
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
    (hclk : s.clock = TcpLayerTopTimersChosen.effNow s now)
    (hplan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerTopTimersChosen.effNow s now) =
        ok (true, restarted))
    (htrig : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      IdleRestartTriggerResidual inc.agreed (entries inc.log)) :
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (TcpLayerTopTimersChosen.effNow s now).val esIdle ∧
      OnTime r l esIdle (TcpLayerTopTimersChosen.effNow s now).val
        (TcpLayerTopTimersChosen.effNow s now).val := by
  dsimp only
  obtain ⟨four, noTw, noSs, noSr⟩ := plan_text_pos_open_state
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row plan hplan hpos
  have hRows := hPlus.rows
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot
  have hres : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      IdleRestartStepResidual inc.agreed (entries inc.log) := by
    intro inc hlast
    obtain ⟨_, _, _, rmi⟩ := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows hslot four hlast
    exact ⟨fun _ => established_of_open_state hold rmi hplan hpos four noTw noSs noSr
      (hPlus.reads hslot hlast).closing_no_text, htrig inc hlast⟩
  have hcap : ∀ inc net, (cs (slotRecordId i row)).getLast? = some inc →
      network inc.pair = some net →
      row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) := by
    intro inc net hlast hnet
    obtain ⟨_, _, _, rmi⟩ := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows hslot four hlast
    have hest := established_of_open_state hold rmi hplan hpos four noTw noSs noSr
      (hPlus.reads hslot hlast).closing_no_text
    have hp := hPlus.path hslot hlast
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hlast
    have hroute := TcpLayerTopRouteFree.routeFree_of_kept hRel.kept.below hRel.kept.above hR rmi.in_names inc hmem
    exact hp.smss_le_smssCap rmi hroute four noTw noSs hest config.receive_bytes key net hnet
  obtain ⟨esIdle, cs', hRel', hR', hRows', hnb', hdue', hAt, hOnTime, hcs_ne, hcs_nm⟩ :=
    idleRestart_step now hRel hR hRows hnb hdue hslot hmut hclk hplan hpos hrun hcap hres
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := hold.slot_wf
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
  obtain ⟨cv, hcs_nm_eq, hcv_eq⟩ := hcs_nm inc hlast
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
  let nm := slotRecordId i row
  let inc' := Inc.appendOwn inc [Ev.entry (.congestion s.clock.val cv)]
  have hent' : entries inc'.log = entries inc.log ++ [.congestion s.clock.val cv] := by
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
      have hquiet_rec : ∀ e ∈ [Entry.congestion s.clock.val cv], TcpLayerTopRowRecovery.Quiet e := fun e hm => by
        obtain rfl := List.mem_singleton.mp hm
        exact ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      refine ⟨
        TcpLayerTopRowRecovery.RowRecovery.append_quiet hOldRec.1
          (by rw [hframe.state]; exact id) (by rw [hframe.send]) (by rw [hframe.send])
          (by rw [hframe.send]) hframe.recover (by rw [hframe.send_cold])
          (by rw [hframe.retrans]) (by rw [hframe.retrans]) (by rw [hframe.retrans])
          hagr' hent' hquiet_rec (fun h => by rw [hframe.state] at h; exact h) hframe.recovery
          (fun oldKarn => TcpLayerTopRowRecovery.karnBefore_snoc oldKarn
            (by rw [hframe.state]; exact id) (by rw [hframe.agreed]) (by rw [hframe.eq])
            (by rw [hframe.send]) (by rw [hframe.send]) hagr' hent' (fun _ _ h => by cases h))
          (fun oldRto => TcpLayerTopRowRecovery.rtoEst_of_same oldRto
            (by rw [hframe.state]; exact id) hframe.rtt
            (by rw [hagr', hent', rtoAfter_snoc_congestion]))
          (fun oldLS => TcpLayerTopRowRecovery.lastSendLe_of_same oldLS
            (by rw [hframe.state]; exact id) (by rw [hframe.eq])
            (by rw [hent']; exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _ hquiet_rec))
          (fun oldKarn => TcpLayerTopRowRecovery.karnAfter_snoc oldKarn
            (by rw [hframe.state]; exact id) (by rw [hframe.agreed]) (by rw [hframe.eq])
            (by rw [hframe.send]) (by rw [hframe.send]) hagr' hent' (fun _ _ h => by cases h))
          (fun oldOrigin => oldOrigin.append_quiet hframe.state hframe.send
            (by rw [hframe.eq]) (by rw [hframe.ecn]) (by rw [hframe.retrans])
            (by rw [hframe.retrans]) hagr' hent' hquiet_rec)
          (fun oldSince => oldSince.of_same (by rw [hframe.state]; exact id) (by rw [hframe.send])
            (by rw [hframe.send]) (by rw [hframe.retrans]) (by rw [hframe.retrans])
            (by rw [hframe.eq])),
        TcpLayerTopRowReads.RowReads.of_same hOldRec.2.1 hframe.state hframe.keep_alive_ms
          hframe.probes_unanswered (by rw [hframe.agreed]) (by rw [hframe.ecn])
          (by rw [hframe.retrans]) (by rw [hframe.now]) hframe.challenge hagr'
          [.congestion s.clock.val cv] hent'
          (TcpLayerTopRowReads.ecnMayMarkReady_of_same hframe.state (congrArg (·.iss) hframe.send) (congrArg (·.max) hframe.send))
          (by rw [hproto']; exact id)
          (fun _ hs_ss => by rw [hframe.state] at hs_ss; exact (noSs hs_ss).elim)
          (fun hp hft => by
            rw [hproto', hagr']
            simpa only [hframe.state, hframe.retrans, hframe.probe_answered] using hp (by rw [← hframe.state]; exact hft))
          (fun h => TcpLayerTopRowReads.crossingTaken_of_same h hframe.state
            (by rw [hframe.eq]) (by rw [hproto']) (by rw [hproto']; exact id))
          (fun h => TcpLayerTopRowReads.crossingAwaited_of_same h hframe.state
            (by rw [hframe.eq]) (by rw [hproto']) (by rw [hproto']; exact id))
          (fun _ => (TcpLayerTopRowReads.unsent_of_not (Or.inl (by rw [hframe.state]; exact noSr))).1)
          (fun _ => (TcpLayerTopRowReads.unsent_of_not (Or.inl (by rw [hframe.state]; exact noSr))).2)
          (fun _ => TcpLayerTopRowReads.awaitedSyns_of_not_synRecv (by rw [hframe.state]; exact noSr))
          (fun _ => TcpLayerTopRowReads.reopenedSettled_of_not_synRecv (by rw [hframe.state]; exact noSr))
          (fun old => TcpLayerTopRowReads.finAckOwed_of_same old hframe.state
            (by rw [hframe.recv]) (by rw [hframe.timers]) (fun owed => by rw [hframe.eq]; exact owed))
          (fun _ => TcpLayerTopRowReads.awaitedFresh_of_not_synRecv (by rw [hframe.state]; exact noSr))
          (fun _ => TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv (by rw [hframe.state]; exact noSr))
          (fun _ => TcpLayerTopRowReads.awaitedOpen_of_not_synRecv (by rw [hframe.state]; exact noSr))
          (fun _ => TcpLayerTopRowReads.awaitedQuiet_of_not_synRecv (by rw [hframe.state]; exact noSr))
          (fun u => TcpLayerTopRowSynUnacked.unseen_of_same u hframe.state (by rw [hframe.send])
            (by rw [hframe.send]) (by rw [hframe.retrans]))
          (fun hd => TcpLayerTopRowSynUnacked.owedHead_of_log hd hagr' hproto')
          (fun old => TcpLayerTopRowReads.shiftOff_of_same old hframe.state (by rw [hframe.agreed])
            (by rw [hframe.agreed]))
          (fun old => TcpLayerTopRowReads.closingNoText_of_same old hframe.state
            (by rw [hframe.send]) (by rw [hframe.send]) (by rw [hframe.send_buffer])),
        TcpLayerTopRowPath.RowPathCong.of_append hOldRec.2.2.1
          (TcpLayerTopRowPath.RowPathCong.same_state hframe.state)
          (by rw [hframe.ends]) (by rw [hframe.send_cold]) hframe.mss (by rw [hframe.agreed])
          hent' (fun _ hm _ _ => by obtain rfl := List.mem_singleton.mp hm; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩),
        TcpLayerTopRowSack.RowSackCong.of_append hOldRec.2.2.2
          (fun hft => by rw [← hframe.state]; exact hft)
          (by rw [hframe.sacked])
          hent'
          (fun _ hm _ h => by obtain rfl := List.mem_singleton.mp hm; cases h) ⟩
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

/-- Minimal `IdleRestartStepResidual` hypothesis on the `PLAN_AGAIN` (`plan.text > 0`)
branch under `RowsInvPlus` (`smssCap` is discharged unconditionally). -/
def IdleRestartPlusResidual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {plan : output.Plan} {now : U64}
    {inc : Inc Msg},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
    SlotSome mem s i row →
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
    plan.text > 0#u64 →
    output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerTopTimersChosen.effNow s now) =
        ok (true, restarted) →
    (cs (slotRecordId i row)).getLast? = some inc →
    IdleRestartStepResidual inc.agreed (entries inc.log)

end ReceiptAndPlus

#print axioms plan_text_pos_open_state
#print axioms established_of_open_state
#print axioms established_of_open_state_of_closing
#print axioms lastTrigger_ne_none_of_established
#print axioms cubicCaBounds_ge_of_open_ack_tail
#print axioms congestionStepOk_of_idleRestart
#print axioms restart_after_idle_sourceQuench_ne_stepOk
#print axioms restart_after_idle_zwp_timer_ne_stepOk
#print axioms restart_after_idle_repair_ne_repairHistory
#print axioms endpointTraceUntimed_snoc_idleCongestion
#print axioms hostReads_append_idleRestart
#print axioms rowMatchesInc_after_idleRestart
#print axioms slotInv_after_idleRestart
#print axioms idleRestart_step
#print axioms idleRestartReceipt_of_residual
#print axioms idleRestartReceipt_plus

end TcpLayerTopTimersIdleRestart

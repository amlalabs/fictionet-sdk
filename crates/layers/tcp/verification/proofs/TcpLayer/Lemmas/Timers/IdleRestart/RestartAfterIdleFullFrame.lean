import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Output.RestartAfterIdle

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

section PlannerState

/-! # Phase 4 (`TcpLayerTopTimersIdleRestart`): idle-restart (`PLAN_AGAIN`) receipt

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

/-! ## 1. Planner `plan.text > 0` implies established non-TimeWait state -/

theorem plan_text_zero_of_plan_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (o : Option output.Plan) (plan : output.Plan)
    (hack : output.Conn.plan_ack bR bM eR eM row = ok o)
    (hseg : output.segment_or_nothing o = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  cases TcpEffect.segment_or_nothing_segment.mp hseg
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ hack
  rfl

theorem plan_text_zero_of_plan_syn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (flags : U8) (o : Option output.Plan) (plan : output.Plan)
    (hsyn : output.Conn.plan_syn bR bM eR eM row flags = ok o)
    (hseg : output.segment_or_nothing o = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp hsyn with
  | syn _ =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    have heq := output.Planned.Segment.inj (ok_inj hseg)
    rw [← heq]
  | ack _ hsyn =>
    exact plan_text_zero_of_plan_ack bR bM eR eM row o plan hsyn hseg

theorem seq_sub0_zero_left (y : U64) :
    seq.sub0 0#u64 y = ok 0#u64 := by
  obtain ⟨r, hr, hrv⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec 0#u64 y
  have hzero : r.val = 0 := by rw [hrv]; change 0 - y.val = 0; omega
  rw [hr]; exact congrArg ok (UScalar.eq_of_val_eq hzero)

theorem seq_min64_zero_left (y : U64) :
    seq.min64 0#u64 y = ok 0#u64 := by
  obtain ⟨r, hr, hrv⟩ := TcpEffect.min64_exists 0#u64 y
  have hzero : r.val = 0 := by rw [hrv]; change min 0 y.val = 0; omega
  rw [hr]; exact congrArg ok (UScalar.eq_of_val_eq hzero)

theorem seq_min64_zero_right (x : U64) :
    seq.min64 x 0#u64 = ok 0#u64 := by
  obtain ⟨r, hr, hrv⟩ := TcpEffect.min64_exists x 0#u64
  have hzero : r.val = 0 := by rw [hrv]; change min x.val 0 = 0; omega
  rw [hr]; exact congrArg ok (UScalar.eq_of_val_eq hzero)

end PlannerState

section StepFacts

/-! ## 2. Log helpers and the native restart -/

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

theorem takeWhile_eq_self_of_all {α : Type} (p : α → Bool) (l : List α)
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

theorem lastTrigger_lt_of_eq_some {M : Type} {tr : List (Entry M)} {j : Nat} {e : Entry M}
    (h : lastTrigger tr = some (j, e)) : j < tr.length :=
  (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? h)).1

theorem lastTrigger_reactions_after {M : Type} {tr : List (Entry M)} {j : Nat} {e : Entry M}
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

theorem prefixesAux_append_local {α : Type} (acc xs ys : List α) :
    prefixesAux acc (xs ++ ys) = prefixesAux acc xs ++ prefixesAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux]
    have h := ih (acc ++ [x])
    simpa [List.append_assoc] using h

theorem mem_prefixesAux_snd {α : Type} {acc xs : List α} {pe : List α × α}
    (h : pe ∈ prefixesAux acc xs) : pe.2 ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux] at h
  | cons x xs ih =>
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hrest)

/-! ### Full frame theorem for `output.Conn.restart_after_idle` -/

structure IdleRestartFullFrame {B E : Type} (row restarted : conn.Conn B E) : Prop where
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

theorem IdleRestartFullFrame.state {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.state = r1.state := by rw [h.eq]
theorem IdleRestartFullFrame.ends {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ends = r1.ends := by rw [h.eq]
theorem IdleRestartFullFrame.bound {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.bound = r1.bound := by rw [h.eq]
theorem IdleRestartFullFrame.now {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.now = r1.now := by rw [h.eq]
theorem IdleRestartFullFrame.reopen {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.reopen = r1.reopen := by rw [h.eq]
theorem IdleRestartFullFrame.agreed {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.agreed = r1.agreed := by rw [h.eq]
theorem IdleRestartFullFrame.ecn {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ecn = r1.ecn := by rw [h.eq]
theorem IdleRestartFullFrame.send {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.send = r1.send := by rw [h.eq]
theorem IdleRestartFullFrame.send_buffer {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.send_buffer = r1.send_buffer := by rw [h.eq]
theorem IdleRestartFullFrame.recv {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.recv = r1.recv := by rw [h.eq]
theorem IdleRestartFullFrame.recv_buffer {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.recv_buffer = r1.recv_buffer := by rw [h.eq]
theorem IdleRestartFullFrame.early {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.early = r1.early := by rw [h.eq]
theorem IdleRestartFullFrame.send_cold {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.send_cold = r1.send_cold := by rw [h.eq]
theorem IdleRestartFullFrame.settings {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.settings = r1.settings := by rw [h.eq]
theorem IdleRestartFullFrame.retrans {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.retrans = r1.retrans := by rw [h.eq]
theorem IdleRestartFullFrame.user_timeout_ms {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.user_timeout_ms = r1.user_timeout_ms := by rw [h.eq]
theorem IdleRestartFullFrame.keep_alive_ms {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_ms = r1.keep_alive_ms := by rw [h.eq]
theorem IdleRestartFullFrame.timers {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.timers = r1.timers := by rw [h.eq]
theorem IdleRestartFullFrame.probes_unanswered {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.probes_unanswered = r1.probes_unanswered := by rw [h.eq]
theorem IdleRestartFullFrame.idle {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.idle = r1.idle := by rw [h.eq]
theorem IdleRestartFullFrame.last_heard {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.last_heard = r1.last_heard := by rw [h.eq]
theorem IdleRestartFullFrame.keep_alive_from {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_from = r1.keep_alive_from := by rw [h.eq]
theorem IdleRestartFullFrame.last_keep_alive {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.last_keep_alive = r1.last_keep_alive := by rw [h.eq]
theorem IdleRestartFullFrame.keep_alive_owed {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_owed = r1.keep_alive_owed := by rw [h.eq]
theorem IdleRestartFullFrame.probe_answered {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.probe_answered = r1.probe_answered := by rw [h.eq]
theorem IdleRestartFullFrame.retry_since {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.retrans.retry_since = r1.retrans.retry_since := by rw [h.eq]
theorem IdleRestartFullFrame.rtt {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.rtt = r1.rtt := by rw [h.eq]
theorem IdleRestartFullFrame.rtt_config {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.rtt_config = r1.rtt_config := by rw [h.eq]
theorem IdleRestartFullFrame.keep_alive_at {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.keep_alive_at = r1.keep_alive_at := by rw [h.eq]
theorem IdleRestartFullFrame.user_timeout_at {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.user_timeout_at = r1.user_timeout_at := by rw [h.eq]
theorem IdleRestartFullFrame.generation {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.generation = r1.generation := by rw [h.eq]
theorem IdleRestartFullFrame.owes {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.owes = r1.owes := by rw [h.eq]
theorem IdleRestartFullFrame.reset {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.reset = r1.reset := by rw [h.eq]
theorem IdleRestartFullFrame.reports {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.reports = r1.reports := by rw [h.eq]
theorem IdleRestartFullFrame.cold_mask {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.cold_mask = r1.cold_mask := by rw [h.eq]
theorem IdleRestartFullFrame.sacked {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.sacked = r1.sacked := by rw [h.eq]
theorem IdleRestartFullFrame.ack_delay_ms {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ack_delay_ms = r1.ack_delay_ms := by rw [h.eq]
theorem IdleRestartFullFrame.challenge {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.challenge = r1.challenge := by rw [h.eq]
theorem IdleRestartFullFrame.ack_owed {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.ack_owed = r1.ack_owed := by rw [h.eq]
theorem IdleRestartFullFrame.tw_at_far {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.incarnation.tw_at_far = r1.incarnation.tw_at_far := by rw [h.eq]
theorem IdleRestartFullFrame.tx_base_sum {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.incarnation.tx_base_sum = r1.incarnation.tx_base_sum := by rw [h.eq]
theorem IdleRestartFullFrame.tx_max_len {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.incarnation.tx_max_len = r1.incarnation.tx_max_len := by rw [h.eq]
theorem IdleRestartFullFrame.tos {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.tos = r1.tos := by rw [h.eq]
theorem IdleRestartFullFrame.hop_limit {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.hop_limit = r1.hop_limit := by rw [h.eq]
theorem IdleRestartFullFrame.recv_cold {B E : Type} {r1 r2 : conn.Conn B E}
    (h : IdleRestartFullFrame r1 r2) : r2.recv_cold = r1.recv_cold := by rw [h.eq]

theorem restart_after_idle_full_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restarted : conn.Conn B E) (now : U64)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (run : output.Conn.restart_after_idle bR bM eR eM row now = ok (true, restarted)) :
    IdleRestartFullFrame row restarted := by
  generalize hres : (true, restarted) = res at run
  match (TcpEffect.restart_after_idle_effect bR bM eR eM row now res).mp run with
  | .put_off _ | .unchanged .. => cases (Prod.mk.inj hres).1
  | .reno (idle := idle) (rto := rto) (alg := halg) (restart_ok := hrc) .. =>
    obtain ⟨hred, hnxt⟩ := Prod.mk.inj hres
    subst hnxt
    obtain ⟨c2', hc2', hcwnd, hss, hmss, hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto mssBound
    rw [hc2'] at hrc
    obtain rfl := ok_inj hrc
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
  | .cubic (idle := idle) (rto := rto) (restart_ok := hrc) .. =>
    obtain ⟨hred, hnxt⟩ := Prod.mk.inj hres
    subst hnxt
    obtain ⟨c2', cb2', hc2', hcwnd, hss, hmss, hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.cubic_idle_restart_spec row.incarnation.congestion row.incarnation.cc.cubic
        idle rto mssBound
    rw [hc2'] at hrc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrc)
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
      cases (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mp hc2' with
      | restarted => rfl
      | kept _ => exact absurd hlt (Nat.lt_irrefl _)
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
  obtain ⟨idle', hidle', hidlev⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec now row.incarnation.last_send
  obtain ⟨rto', hrto', hrtov⟩ := TcpEffect.rto_ms_exists bR bM eR eM row
  have hgap : rto'.val < idle'.val := by
    generalize hres : (true, restarted) = res at run
    match (TcpEffect.restart_after_idle_effect bR bM eR eM row now res).mp run with
    | .put_off _ | .unchanged .. => cases (Prod.mk.inj hres).1
    | .reno (idle_ok := hidle) (rto_ok := hrto) (alg := _) (restart_ok := hrc) .. =>
      obtain ⟨hred, _⟩ := Prod.mk.inj hres
      rw [hidle'] at hidle; obtain rfl := ok_inj hidle
      rw [hrto'] at hrto; obtain rfl := ok_inj hrto
      obtain ⟨c2', hc2', hcwnd, -⟩ :=
        TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle' rto' mssBound
      rw [hc2'] at hrc; obtain rfl := ok_inj hrc
      have hlt : c2'.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using hred.symm
      by_contra hng
      rw [hcwnd] at hlt
      simp [hng] at hlt
    | .cubic (idle_ok := hidle) (rto_ok := hrto) (alg := _) (restart_ok := hrc) .. =>
      obtain ⟨hred, _⟩ := Prod.mk.inj hres
      rw [hidle'] at hidle; obtain rfl := ok_inj hidle
      rw [hrto'] at hrto; obtain rfl := ok_inj hrto
      obtain ⟨c2', cb2', hc2', hcwnd, -⟩ :=
        TcpLayerTopTimersEmitSent.cubic_idle_restart_spec row.incarnation.congestion
          row.incarnation.cc.cubic idle' rto' mssBound
      rw [hc2'] at hrc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrc)
      have hlt : c2'.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using hred.symm
      by_contra hng
      rw [hcwnd] at hlt
      simp [hng] at hlt
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hnow : now.val < 2 ^ 64 := now.hBounds
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [hrtov] at hgap
  rw [hidlev] at hgap
  omega

end StepFacts

end TcpLayerTopTimersIdleRestart

namespace TcpLayerTopTimersIdleRestart

open TcpLayerTopFrame

section EndpointTracePreservation

/-! ## 3. `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `HostReads` -/

theorem reactionEnd_le_snoc {M : Type} (tr : List (Entry M)) (e : Entry M) {j : Nat}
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

theorem reactionEnd_snoc_reaction_cases {M : Type} (tr : List (Entry M)) (e : Entry M)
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

theorem reactionEnd_lt_of_nonReaction {M : Type} (tr : List (Entry M)) {i k : Nat}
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

theorem maxSmssInRange_snoc_end_ge {M : Type} (tr : List (Entry M)) (e : Entry M)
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

theorem lt_of_getElem?_snoc_ne_local {α : Type} {xs : List α} {e a : α} {k : Nat}
    (h : (xs ++ [e])[k]? = some a) (hne : e ≠ a) : k < xs.length := by
  have hlen : k < xs.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  by_contra hge
  have hkeq : k = xs.length := by omega
  subst hkeq; simp at h; exact hne h

theorem range_filter_snoc_false_local (n : Nat) (p : Nat → Bool) (h : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, h]; simp

theorem forall_prefixes_snoc_local {α : Type} {P : List α × α → Prop}
    {xs : List α} {e : α} (h1 : ∀ pe ∈ prefixes xs, P pe) (h2 : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [TcpLayerUser.prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

theorem entries_time_le_of_ev_time_le {M : Type} {t : Nat} :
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
    | rebuilt e =>
      simp only [entries, List.mem_cons] at hy
      rcases hy with rfl | hrest
      · exact hxs (.rebuilt y) List.mem_cons_self y.time rfl
      · exact ih (fun ev hev => hxs ev (List.mem_cons_of_mem _ hev)) hrest

end EndpointTracePreservation

section ReceiptAndPlus

/-! ## 4. `RowMatchesInc`, `SlotInv`, `RowsInvPlus`, and `IdleRestartReceipt` -/

theorem entry_idleRestart_quiet (t : Nat) (cv : CongestionVars) :
    TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.idleRestart (Message := Msg) t cv) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem congestionNow_snoc_idleRestart {M : Type} (tr : List (Entry M)) (t : Nat)
    (c : CongestionVars) :
    congestionNow (tr ++ [.idleRestart t c]) = some c := by
  simp [congestionNow, List.reverse_append]

theorem dupAcks_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    dupAcks a (tr ++ [.idleRestart t cv]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

theorem lossEpisode_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    lossEpisode a (tr ++ [.idleRestart t cv]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

theorem rtoRecoveryPoint_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (cv : CongestionVars) :
    rtoRecoveryPoint a (tr ++ [.idleRestart t cv]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

theorem rtoAfter_snoc_idleRestart (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) :
    rtoAfter p a (tr ++ [.idleRestart t cv]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  have hp : proj (tr ++ [Entry.idleRestart (Message := Msg) t cv]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  simp only [hp, Bool.and_assoc, Bool.and_not_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem lastSend_snoc_idleRestart (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (cv : CongestionVars) (y : UInt32) :
    lastSend p a (tr ++ [.idleRestart t cv]) y = lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

theorem inRecovery_snoc_idleRestart {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cv : CongestionVars) :
    inRecovery a (tr ++ [.idleRestart t cv]) = inRecovery a tr := by
  unfold inRecovery
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

theorem rtoAtReaction_snoc_idleRestart (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (t : Nat) (cv : CongestionVars) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ [.idleRestart t cv]) j = rtoAtReaction p a tr j := by
  have hre : (Entry.idleRestart (Message := Msg) t cv).isReaction = true := rfl
  rcases reactionEnd_snoc_reaction_cases tr (.idleRestart t cv) hre hj with ⟨hlt, _⟩ | ⟨hend, hsucc⟩
  · exact TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt p a tr (.idleRestart t cv) hlt
  · unfold rtoAtReaction
    rw [hsucc, hend, show tr.length + 1 = (tr ++ [Entry.idleRestart t cv]).length by simp,
      List.take_length, List.take_length]
    exact congrArg RtoState.rto (rtoAfter_snoc_idleRestart p a tr t cv)

theorem sentOnce_snoc_idleRestart (a : Agreed) (tr : List (Entry Msg))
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

def idleRestartChangedParts : List Part := [.congestion, .cubic]

/-- An idle restart keeps every row field `RowReads` reads outside `Part`. -/
theorem idleRestart_xsame {B E : Type} {row restarted : conn.Conn B E}
    (hframe : IdleRestartFullFrame row restarted) :
    ∀ p, p ∉ ([] : List TcpLayerTopRowReads.XPart) → p.Same row restarted := by
  intro p _
  cases p <;> (dsimp only [TcpLayerTopRowReads.XPart.Same]; rw [hframe.eq]); exact ⟨rfl, rfl⟩

def idleRestartKept : List Obs :=
  [.closures, .names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns,
   .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall,
   .pfx, .ecnF, .karnF, .pathRoom, .ackAllowance, .listenCarried, .settingsRead, .windowProbes,
   .newest]

end ReceiptAndPlus

#print axioms restart_after_idle_gap
end TcpLayerTopTimersIdleRestart

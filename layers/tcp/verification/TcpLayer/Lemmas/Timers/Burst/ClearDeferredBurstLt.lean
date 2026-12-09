import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offer_reset_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurst

section BurstDef

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## Unconditional host-level `burst` transitions -/

theorem clear_deferred_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hdm : s.deferred_mask ≠ 0#u8)
    (hlt : s.deferred_at.val < s.clock.val)
    (hcd : Tcp.clear_deferred mem s = ok s1) :
    burst mem s1 < burst mem s := by
  obtain ⟨t', ht', _, _⟩ := clear_deferred_spec mem hRows s (fun _ => ⟨n, hcnt⟩)
  rw [ht'] at hcd; obtain rfl := ok_inj hcd
  have hclk : (TcpLayerTopTimersDeferred.cleared s t').clock = s.clock := rfl
  apply burst_lt_of_L5 mem hclk
  unfold L5 TcpLayerTopTimersDeferred.cleared
  simp [hdm, hlt]

/-- Removing a prepared reset consumes work and leaves the row table intact. -/
structure ResetChosenProgress (before after : Tcp M Bf Rn Rw Ow) : Prop where
  rows : after.rows = before.rows
  burst_lt : burst mem after < burst mem before

theorem write_chosen_reset_progress (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8)
    (hp : s.prepared = Prepared.Reset)
    (h : Tcp.write_chosen mem s now out = ok (s'', out')) :
    ResetChosenProgress mem s s'' := by
  simp only [TcpEffect.Tcp.write_chosen_eq] at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Reset := by unfold stepped; split <;> exact hp
  simp only [hp'] at h
  obtain ⟨⟨s2, out1⟩, hwr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  rcases Prod.mk.inj (ok_inj h) with ⟨hs'', _⟩; subst hs''
  simp only [TcpEffect.Tcp.write_reset_eq] at hwr
  obtain ⟨⟨owed, s3⟩, htake, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
  obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
  obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
  simp only [lift, bind_ok] at hwr
  obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
  rcases Prod.mk.inj (ok_inj hwr) with ⟨hs2, _⟩; subst hs2
  obtain ⟨rows, clock, _⟩ := TcpLayerTopTimersReset.take_owed_frame (stepped s now) htake
  have steppedRows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  refine ⟨rows.trans steppedRows, ?_⟩
  have htake_lt := take_owed_burst_lt mem (stepped s now) s3 owed htake
  have hprep_eq : burst mem { s3 with prepared := Prepared.Nothing } = burst mem s3 := rfl
  rw [hprep_eq]
  by_cases hgt : s.clock.val < Machines.callTime now
  · have hclk_gt : s.clock.val < s3.clock.val := by rw [clock, stepped_clock, effNow_val]; omega
    exact burst_lt_of_clock_gt mem hclk_gt
  · have hstep_eq : stepped s now = s := by
      unfold stepped
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    rw [hstep_eq] at htake_lt
    exact htake_lt

theorem unsent_chosen_reset_progress (s s'' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset)
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    ResetChosenProgress mem s s'' := by
  simp only [TcpEffect.Tcp.unsent_chosen_eq] at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Reset := by unfold stepped; split <;> exact hp
  simp only [hp'] at h
  obtain ⟨⟨owed, s2⟩, htake, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain rfl := ok_inj h
  obtain ⟨rows, clock, _⟩ := TcpLayerTopTimersReset.take_owed_frame (stepped s now) htake
  have steppedRows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  refine ⟨rows.trans steppedRows, ?_⟩
  have htake_lt := take_owed_burst_lt mem (stepped s now) s2 owed htake
  have hprep_eq : burst mem { s2 with prepared := Prepared.Nothing } = burst mem s2 := rfl
  rw [hprep_eq]
  by_cases hgt : s.clock.val < Machines.callTime now
  · have hclk_gt : s.clock.val < s2.clock.val := by rw [clock, stepped_clock, effNow_val]; omega
    exact burst_lt_of_clock_gt mem hclk_gt
  · have hstep_eq : stepped s now = s := by
      unfold stepped
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    rw [hstep_eq] at htake_lt
    exact htake_lt

theorem unsent_chosen_row_retry_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (at_ n : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok c1 →
      RowRetryProgress (effNow s now) c c1 ∧ c1.send.next.val ≤ c1.send.max.val)
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨back0, c1, hmut0, hc1, hs''_fields⟩ :=
    unsent_chosen_row_spec mem hRows s s'' now at_ c hp hrow h
  let restored := unsentAfterSent (planOccupies s.built.plan) c1
  by_cases hgt : s.clock.val < Machines.callTime now
  · exact retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hs''_fields.1, effNow_val]; omega))
  · have heff : effNow s now = s.clock := by
      unfold effNow
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    have hclk_eq : s''.clock = s.clock := hs''_fields.1.trans heff
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ c back0 hmut0 restored
    obtain ⟨progress, sendBound⟩ := hsent c1 hc1
    have hrow_lt : RowRetryProgress (effNow s now) c restored :=
      rowRetryProgress_unsentAfterSent sendBound progress
    rw [heff] at hrow_lt
    apply retryBurst_lt_of_row_update mem hclk_eq
      (by unfold L5; rw [hs''_fields.2.2.2.1, hs''_fields.2.2.2.2, hclk_eq])
      (by rw [hs''_fields.2.2.1]) hcnt (by rw [hs''_fields.2.1]; exact hcnt1.trans hcnt)
      hat hrow (by rw [hs''_fields.2.1, hread1 at_]; simp)
      (fun j hj => by rw [hs''_fields.2.1, hread1 j]; simp [hj]) hrow_lt

theorem write_chosen_row_retry_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8) (at_ n : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (hwrite_ok : ∀ b out2, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (b, out2) → b = true)
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok c1 →
      RowRetryProgress (effNow s now) c c1)
    (h : Tcp.write_chosen mem s now out = ok (s'', out')) :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨back0, c1, hmut0, _, hc1, hs''_fields⟩ :=
    write_chosen_row_spec mem hRows s s'' now out out' at_ c hp hrow hwrite_ok h
  by_cases hgt : s.clock.val < Machines.callTime now
  · exact retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hs''_fields.1, effNow_val]; omega))
  · have heff : effNow s now = s.clock := by
      unfold effNow
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    have hclk_eq : s''.clock = s.clock := hs''_fields.1.trans heff
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ c back0 hmut0 c1
    have hrow_lt := hsent c1 hc1
    rw [heff] at hrow_lt
    apply retryBurst_lt_of_row_update mem hclk_eq
      (by unfold L5; rw [hs''_fields.2.2.2.1, hs''_fields.2.2.2.2, hclk_eq])
      (by rw [hs''_fields.2.2.1]) hcnt (by rw [hs''_fields.2.1]; exact hcnt1.trans hcnt)
      hat hrow (by rw [hs''_fields.2.1, hread1 at_]; simp)
      (fun j hj => by rw [hs''_fields.2.1, hread1 j]; simp [hj]) hrow_lt

#print axioms clear_deferred_burst_lt
#print axioms write_chosen_reset_progress
#print axioms unsent_chosen_reset_progress
#print axioms unsent_chosen_row_retry_burst_lt
#print axioms write_chosen_row_retry_burst_lt

end BurstDef
end TcpLayerTopTimersBurst

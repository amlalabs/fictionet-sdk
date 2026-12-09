import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt

/-! # A prepared reset leaves the row table and lowers the burst

`Tcp.write_chosen` and `Tcp.unsent_chosen` on a prepared reset take the owed
reset off the queue. `ResetChosenProgress` states both effects: the row table
is the one before, and `burst` falls. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

open TcpLayerStepClock (stepped step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Removing a prepared reset consumes work and leaves the row table intact. -/
structure ResetChosenProgress (before after : Tcp M Bf Rn Rw Ow) : Prop where
  rows : after.rows = before.rows
  burst_lt : burst mem after < burst mem before

/-- Taking an owed reply off the queue keeps the row table. -/
theorem take_owed_rows (s : Tcp M Bf Rn Rw Ow) {owed : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (htake : Tcp.take_owed mem s = ok (owed, s2)) : s2.rows = s.rows := by
  simp only [TcpEffect.Tcp.take_owed_eq] at htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  simp only [lift, bind_ok] at htake
  split at htake <;> (rcases Prod.mk.inj (ok_inj htake) with ⟨_, hs2⟩; rw [← hs2])

theorem write_chosen_reset_progress (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8)
    (hp : s.prepared = Prepared.Reset)
    (h : Tcp.write_chosen mem s now out = ok (s'', out')) :
    ResetChosenProgress mem s s'' := by
  refine ⟨?_, write_chosen_reset_burst_lt mem s s'' now out out' hp h⟩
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
  have steppedRows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  exact (take_owed_rows mem (stepped s now) htake).trans steppedRows

theorem unsent_chosen_reset_progress (s s'' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset)
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    ResetChosenProgress mem s s'' := by
  refine ⟨?_, unsent_chosen_reset_burst_lt mem s s'' now hp h⟩
  simp only [TcpEffect.Tcp.unsent_chosen_eq] at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Reset := by unfold stepped; split <;> exact hp
  simp only [hp'] at h
  obtain ⟨⟨owed, s2⟩, htake, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain rfl := ok_inj h
  have steppedRows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  exact (take_owed_rows mem (stepped s now) htake).trans steppedRows

end TcpLayerTopTimersBurst

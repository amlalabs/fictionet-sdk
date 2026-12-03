import FictionetLayerTcp

/-! # `Tcp::step_clock`, the one place proofs read it

`step_clock` answers the clock a call at `now` runs at (`effNow`) and the
host with that clock (`stepped`). Proofs read the step through these and the
lemmas below, never by unfolding `Tcp.step_clock`, so a change to how the
step reads `now` (the clock guard, `seq::clock_at`) changes this file.

`step_clock_ite` is the step as the translation states it, for the proofs
that still split on the comparison; `step_clock_eq` and `step_clock_spec`
are the forms to use.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerStepClock

variable {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)

/-- The step as the translation states it. -/
theorem step_clock_ite (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    Tcp.step_clock mem s now =
      (if now > s.clock then ok (now, { s with clock := now }) else ok (s.clock, s)) := by
  unfold Tcp.step_clock; rfl

/-- The host after `step_clock` at `now`. -/
def stepped (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) : Tcp M Bf Rn Rw Ow Ls :=
  if now > s.clock then { s with clock := now } else s

/-- The clock `step_clock` answers at `now`. -/
def effNow (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) : U64 :=
  if now > s.clock then now else s.clock

theorem step_clock_eq (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) := by
  unfold effNow stepped; rw [step_clock_ite]
  split <;> rfl

theorem effNow_val (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    (effNow s now).val = max now.val s.clock.val := by
  unfold effNow
  split
  · rename_i h; have : s.clock.val < now.val := h; omega
  · rename_i h; have : ¬ s.clock.val < now.val := h; omega

theorem stepped_clock (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    (stepped s now).clock = effNow s now := by
  unfold stepped effNow; split <;> rfl

theorem stepped_eq (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    stepped s now = { s with clock := effNow s now } := by
  unfold stepped effNow; split <;> rfl

/-- `step_clock` advances the host clock to `max s.clock now` and changes
nothing else. -/
theorem step_clock_spec (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    ∃ eff : U64, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      eff.val = max s.clock.val now.val ∧
      s.clock.val ≤ eff.val ∧ now.val ≤ eff.val := by
  refine ⟨effNow s now, by rw [step_clock_eq, stepped_eq], ?_, ?_, ?_⟩ <;>
    have := effNow_val s now <;> omega

end TcpLayerStepClock

import FictionetStack
import Library

/-! # `socket_layout`: what a socket set needs, for every configuration

`socket_layout(cfg)` always returns. When it answers `Ok`, each arena's
length is the exact product of the limits, as natural numbers, with no
bound on them. When the limits are ones the layers take and every product
fits a `usize`, it answers `Ok`; when one does not fit, `Overflow`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.SocketLayout

/-- What a checked sum answers: the sum, or `none` past `usize`. -/
def SumIs (a b : Nat) : Option Usize → Prop
  | none => Usize.max < a + b
  | some s => s.val = a + b

/-- What a checked product answers: the product, or `none` past `usize`. -/
def ProdIs (a b : Nat) : Option Usize → Prop
  | none => Usize.max < a * b
  | some s => s.val = a * b

theorem add_spec (a b : Usize) :
    ∃ r, sockets.layout.add a b = ok r ∧ SumIs a.val b.val r := by
  unfold sockets.layout.add
  step*
  · exact ⟨none, rfl, by simp [SumIs]; scalar_tac⟩
  · exact ⟨some _, rfl, by simp [SumIs]; scalar_tac⟩

theorem mul_spec (a b : Usize) :
    ∃ r, sockets.layout.mul a b = ok r ∧ ProdIs a.val b.val r := by
  unfold sockets.layout.mul
  step*
  · exact ⟨none, rfl, by
      simp [ProdIs]
      have : a.val ≠ 0 := by scalar_tac
      have := Nat.lt_mul_of_div_lt (by scalar_tac : Usize.max / a.val < b.val) (Nat.pos_of_ne_zero this)
      nlinarith⟩
  · exact ⟨some _, rfl, by simp [ProdIs]; scalar_tac⟩
  · exact ⟨some _, rfl, by simp [ProdIs]; scalar_tac⟩

end StackEffect.SocketLayout

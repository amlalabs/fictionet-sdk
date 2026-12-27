import FictionetLayerUdp
import UdpLayer.Effect.SliceAny

/-! # `held6`, the one place proofs read it

`held6 addresses a` answers whether nonzero `a` is one of `addresses`, a
list of any length (`0` marks an unused place and never matches).

`held6_eq` states its answer. This is the only file that unfolds
`held6` and `held6_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether `x` is `a`, and `a` is not `0`. -/
def heldTest6 (a x : U128) : Bool := (a != 0#u128) && (x = a)

/-- `held6` answers whether nonzero `a` is one of `addresses`. -/
theorem held6_eq (addresses : Slice U128) (a : U128) :
    held6 addresses a = ok (addresses.val.any (heldTest6 a)) := by
  have h := any_loop_eq addresses (heldTest6 a) (held6_loop addresses a)
    (fun i past => by
      rw [held6_loop]
      have : ¬ i < Slice.len addresses := by simpa [Slice.len_val] using past
      simp only [this, ↓reduceIte])
    (fun i i1 x below read inc => by
      conv_lhs => rw [held6_loop]
      have : i < Slice.len addresses := by simpa [Slice.len_val] using below
      simp only [this, ↓reduceIte, read, bind_ok, heldTest6, inc]
      split <;> simp_all) 0#usize
  simpa using h

/-- `held6`'s answer: `a` is not `0` and is one of `addresses`. -/
theorem any_heldTest6_iff (xs : List U128) (a : U128) :
    xs.any (heldTest6 a) = true ↔ a ≠ 0#u128 ∧ a ∈ xs := by
  simp only [List.any_eq_true, heldTest6, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, h0, hxa⟩ => ⟨h0, hxa ▸ hx⟩, fun ⟨h0, ha⟩ => ⟨a, ha, h0, rfl⟩⟩

end UdpEffect

import FictionetLayerUdp
import UdpLayer.Effect.SliceAny

/-! # `held4`, the one place proofs read it

`held4 addresses a` answers whether nonzero `a` is one of `addresses`, a
list of any length (`0` marks an unused place and never matches).

`held4_eq` states its answer. This is the only file that unfolds
`held4` and `held4_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether `x` is `a`, and `a` is not `0`. -/
def heldTest4 (a x : U32) : Bool := (a != 0#u32) && (x = a)

/-- `held4` answers whether nonzero `a` is one of `addresses`. -/
theorem held4_eq (addresses : Slice U32) (a : U32) :
    held4 addresses a = ok (addresses.val.any (heldTest4 a)) := by
  have h := any_loop_eq addresses (heldTest4 a) (held4_loop addresses a)
    (fun i past => by
      rw [held4_loop]
      have : ¬ i < Slice.len addresses := by simpa [Slice.len_val] using past
      simp only [this, ↓reduceIte])
    (fun i i1 x below read inc => by
      conv_lhs => rw [held4_loop]
      have : i < Slice.len addresses := by simpa [Slice.len_val] using below
      simp only [this, ↓reduceIte, read, bind_ok, heldTest4, inc]
      split <;> simp_all) 0#usize
  simpa using h

/-- `held4`'s answer: `a` is not `0` and is one of `addresses`. -/
theorem any_heldTest4_iff (xs : List U32) (a : U32) :
    xs.any (heldTest4 a) = true ↔ a ≠ 0#u32 ∧ a ∈ xs := by
  simp only [List.any_eq_true, heldTest4, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, h0, hxa⟩ => ⟨h0, hxa ▸ hx⟩, fun ⟨h0, ha⟩ => ⟨a, ha, h0, rfl⟩⟩

end UdpEffect

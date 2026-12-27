import FictionetLayerUdp
import UdpLayer.Effect.SliceAny
import UdpLayer.Effect.Group4

/-! # `any_group4`, the one place proofs read it

`any_group4 addresses` answers whether any of `addresses`, a list of any
length, is a group address (`group4`).

`any_group4_eq` states its answer. This is the only file that unfolds
`any_group4` and `any_group4_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `any_group4` answers whether any of `addresses` is a group address. -/
theorem any_group4_eq (addresses : Slice U32) :
    any_group4 addresses = ok (addresses.val.any isGroup4) := by
  have h := any_loop_eq addresses isGroup4 (any_group4_loop addresses)
    (fun i past => by
      rw [any_group4_loop]
      have : ¬ i < Slice.len addresses := by simpa [Slice.len_val] using past
      simp only [this, ↓reduceIte])
    (fun i i1 x below read inc => by
      conv_lhs => rw [any_group4_loop]
      have : i < Slice.len addresses := by simpa [Slice.len_val] using below
      simp only [this, ↓reduceIte, read, bind_ok, group4_eq, inc]) 0#usize
  simpa using h

end UdpEffect

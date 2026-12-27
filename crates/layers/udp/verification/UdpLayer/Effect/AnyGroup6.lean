import FictionetLayerUdp
import UdpLayer.Effect.SliceAny
import UdpLayer.Effect.Group6

/-! # `any_group6`, the one place proofs read it

`any_group6 addresses` answers whether any of `addresses`, a list of any
length, is a group address (`group6`).

`any_group6_eq` states its answer. This is the only file that unfolds
`any_group6` and `any_group6_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `any_group6` answers whether any of `addresses` is a group address. -/
theorem any_group6_eq (addresses : Slice U128) :
    any_group6 addresses = ok (addresses.val.any isGroup6) := by
  have h := any_loop_eq addresses isGroup6 (any_group6_loop addresses)
    (fun i past => by
      rw [any_group6_loop]
      have : ¬ i < Slice.len addresses := by simpa [Slice.len_val] using past
      simp only [this, ↓reduceIte])
    (fun i i1 x below read inc => by
      conv_lhs => rw [any_group6_loop]
      have : i < Slice.len addresses := by simpa [Slice.len_val] using below
      simp only [this, ↓reduceIte, read, bind_ok, group6_eq, inc]) 0#usize
  simpa using h

end UdpEffect

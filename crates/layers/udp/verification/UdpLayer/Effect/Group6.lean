import FictionetLayerUdp.Groups.group6
import Library

/-! # `group6`, the one place proofs read it

`group6 a` checks whether a 128-bit IPv6 address is multicast (`a >>> 120 = 255`).

`group6_eq` states its exact result. This is the only file that unfolds
`group6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether a 128-bit IPv6 address is multicast. -/
def isGroup6 (a : U128) : Bool :=
  decide (a.val / 2 ^ 120 = 255)

/-- `group6` always returns `isGroup6 a`. -/
theorem group6_eq (a : U128) : group6 a = ok (isGroup6 a) := by
  unfold group6 isGroup6
  obtain ⟨z, hz, hzv, -⟩ :=
    Library.ok_of_spec (U128.ShiftRight_IScalar_spec a 120#i32 (by decide) (by decide))
  rw [hz, bind_ok]
  rw [show (120#i32).toNat = 120 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [← hzv, h]; rfl,
    fun h => UScalar.eq_of_val_eq (by rw [hzv]; exact h)⟩

/-- The shift `group6` reads, and the group address it tells. -/
theorem group6_shift (a : U128) : ∃ top, a >>> 120#i32 = ok top ∧
    isGroup6 a = decide (top = 255#u128) := by
  have run := group6_eq a
  unfold group6 at run
  obtain ⟨top, shifted, run⟩ := Library.bind_ok_inv run
  exact ⟨top, shifted, (Library.ok_inj run).symm⟩

end UdpEffect

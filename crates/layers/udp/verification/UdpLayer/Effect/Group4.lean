import FictionetLayerUdp.Groups.group4
import Library

/-! # `group4`, the one place proofs read it

`group4 a` checks whether a 32-bit IPv4 address is multicast (`a >>> 28 = 14`)
or the limited broadcast address (`U32.MAX`).

`group4_eq` states its exact result. This is the only file that unfolds
`group4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether a 32-bit IPv4 address is multicast or limited broadcast. -/
def isGroup4 (a : U32) : Bool :=
  decide (a.val / 268435456 = 14) || (a = core.num.U32.MAX)

/-- `group4` always returns `isGroup4 a`. -/
theorem group4_eq (a : U32) : group4 a = ok (isGroup4 a) := by
  unfold group4 isGroup4
  obtain ⟨z, hz, hzv, -⟩ :=
    Library.ok_of_spec (U32.ShiftRight_IScalar_spec a 28#i32 (by decide) (by decide))
  rw [hz, bind_ok]
  rw [show (28#i32).toNat = 28 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  congr 1
  have htop : decide (z = 14#u32) = decide (a.val / 268435456 = 14) := by
    rw [decide_eq_decide]
    exact ⟨fun h => by rw [← hzv, h]; rfl,
      fun h => UScalar.eq_of_val_eq (by rw [hzv]; exact h)⟩
  rw [htop]

/-- The shift `group4` reads, and the group address it tells. -/
theorem group4_shift (a : U32) : ∃ top, a >>> 28#i32 = ok top ∧
    isGroup4 a = (decide (top = 14#u32) || decide (a = core.num.U32.MAX)) := by
  have run := group4_eq a
  unfold group4 at run
  obtain ⟨top, shifted, run⟩ := Library.bind_ok_inv run
  exact ⟨top, shifted, (Library.ok_inj run).symm⟩

end UdpEffect

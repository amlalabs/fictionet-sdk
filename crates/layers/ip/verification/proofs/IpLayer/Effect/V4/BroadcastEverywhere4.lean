import FictionetLayerIp.Groups.v4_broadcast_everywhere4
import IpLayer.Effect.Constants

/-! # `v4::broadcast_everywhere4` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- `address` is a broadcast address at every host: 255.255.255.255, or 169.254.255.255 (RFC 3927 2.6.2). -/
def BroadcastEverywhere4 (address : U32) : Prop := address.val = 4294967295 ∨ address.val = 2852061183

instance (address : U32) : Decidable (BroadcastEverywhere4 address) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem link_local_broadcast_bv (address : U32) : address.bv = 0xA9FEFFFF#32 ↔ address.val = 2852061183 :=
  ⟨congrArg BitVec.toNat, fun same => BitVec.eq_of_toNat_eq same⟩

theorem broadcast_everywhere4_run (address : U32) :
    v4.broadcast_everywhere4 address = ok (decide (BroadcastEverywhere4 address)) := by
  unfold v4.broadcast_everywhere4
  rw [link_local_broadcast_eq]
  by_cases limited : address = core.num.U32.MAX
  · subst limited
    have low : core.num.U32.MAX &&& 65535#u32 = 65535#u32 := by decide
    have same : BroadcastEverywhere4 core.num.U32.MAX := .inl rfl
    simp [lift, low, same]
  by_cases linkLocal : address = 2852061183#u32
  · subst linkLocal
    have low : 2852061183#u32 &&& 65535#u32 = 65535#u32 := by decide
    have same : BroadcastEverywhere4 2852061183#u32 := .inr rfl
    simp [lift, low, same]
  have other : ¬ BroadcastEverywhere4 address := fun h => h.elim
    (fun same => limited (UScalar.eq_of_val_eq same)) fun same => linkLocal (UScalar.eq_of_val_eq same)
  simp [lift, limited, linkLocal, other]

end IpEffect

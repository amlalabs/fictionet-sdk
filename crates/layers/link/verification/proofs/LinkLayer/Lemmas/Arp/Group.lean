import LinkLayer.Lemmas.Arp.Lookup
import LinkLayer.Top.Learned

/-! # The addresses the link never learns -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLearn

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s : lm.State} {address : U32}

/-- The test of `Link::broadcast4`, in numbers. -/
theorem broadcast_iff : (address = core.num.U32.MAX ∨ (address &&& 3#u32) = 3#u32 ∧
      address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val) ↔
    (address.val = 2 ^ 32 - 1 ∨ address.val % 4 = 3 ∧
      address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val) := by
  have limited : address = core.num.U32.MAX ↔ address.val = 2 ^ 32 - 1 := by
    constructor
    · rintro rfl; rfl
    · exact fun eq => UScalar.eq_of_val_eq eq
  have directed : (address &&& 3#u32) = 3#u32 ↔ address.val % 4 = 3 := by
    have low : (address &&& 3#u32).val = address.val % 4 := by
      rw [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod address.val 2
    rw [← low]
    exact ⟨fun eq => by rw [eq]; rfl, fun eq => UScalar.eq_of_val_eq (by rw [eq]; rfl)⟩
  rw [limited, directed]

/-- `Link::arp_group4` answers whether the address is no neighbour's. -/
theorem group_iff : Link.arp_group4 lm.mem s address = ok true ↔ Group s address := by
  rw [neighbour_group_iff, broadcast_iff, Group]

theorem not_group (ordinary : Link.arp_group4 lm.mem s address = ok false) : ¬ Group s address := by
  intro group
  rw [group_iff.mpr group] at ordinary
  exact absurd (Result.ok_injective ordinary) (by decide)

end LinkLearn

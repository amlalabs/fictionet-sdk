import LinkLayer.Top.StationAddress

/-! # The Ethernet addresses a station may have, read as words

`isInvalidEthAddress` is the check over octets that `Link::new` makes. An
address passes it exactly when it is no group's (IEEE 802.3: the low bit of
the first octet is clear) and not all zeros. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- An Ethernet address a station may have: not a group's, and not all zeros. -/
def StationAddress (a : Std.Array U8 6#usize) : Prop :=
  (∀ first, a.val[0]? = some first → first.val % 2 = 0) ∧ ∃ octet ∈ a.val, octet ≠ 0#u8

/-- The link's check passes exactly the addresses a station may have. -/
theorem station_address_iff (a : Std.Array U8 6#usize) :
    isInvalidEthAddress .Ethernet a = false ↔ StationAddress a := by
  have six : a.val.length = 6 := a.property
  have whole : a.val = [a.val[0], a.val[1], a.val[2], a.val[3], a.val[4], a.val[5]] := by
    apply List.ext_getElem (by simp [six])
    intro i below _
    rw [six] at below
    rcases i with _ | _ | _ | _ | _ | _ | i
    all_goals first | rfl | omega
  have first : a.val[0]? = some a.val[0] := List.getElem?_eq_getElem _
  have any : (∃ octet ∈ a.val, octet ≠ 0#u8) ↔ a.val[0] ≠ 0#u8 ∨ a.val[1] ≠ 0#u8 ∨ a.val[2] ≠ 0#u8 ∨
      a.val[3] ≠ 0#u8 ∨ a.val[4] ≠ 0#u8 ∨ a.val[5] ≠ 0#u8 := by
    conv_lhs => rw [whole]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  unfold isInvalidEthAddress StationAddress
  rw [any, first]
  dsimp only
  generalize a.val[0] = b0
  generalize a.val[1] = b1
  generalize a.val[2] = b2
  generalize a.val[3] = b3
  generalize a.val[4] = b4
  generalize a.val[5] = b5
  have low : (b0 &&& 1#u8 = 0#u8) ↔ b0.val % 2 = 0 := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      simpa [UScalar.val_and, Nat.and_one_is_mod] using this
    · intro h
      apply UScalar.eq_of_val_eq
      simpa [UScalar.val_and, Nat.and_one_is_mod] using h
  have none : ((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5 = 0#u8 ↔
      b0 = 0#u8 ∧ b1 = 0#u8 ∧ b2 = 0#u8 ∧ b3 = 0#u8 ∧ b4 = 0#u8 ∧ b5 = 0#u8 := by
    have zero (x : U8) : x = 0#u8 ↔ x.val = 0 := by
      constructor
      · rintro rfl; rfl
      · exact fun h => UScalar.eq_of_val_eq h
    simp only [zero, UScalar.val_or, Nat.or_eq_zero_iff]
    grind
  simp only [Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, low, none,
    Option.some.injEq, forall_eq']
  grind

end LinkEffect

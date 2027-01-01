import DnsEngine.Effect.Lib.Scalar

/-! # Where a name ends

A name is read label by label. `Ends x a m` says that the labels from position `a` of the octets `x` come to the root octet, or to the end of
`x`, within `m` octets. So what a walk over the name costs depends on `m`, and not on how long `x` is. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsWork

inductive Ends (x : Slice U8) : Nat → Nat → Prop
  /-- Past the end of the octets. -/
  | past {a m : Nat} (out : x.length ≤ a) : Ends x a m
  /-- At the root octet. -/
  | root {a m : Nat} (zero : x.val[a]? = some 0#u8) : Ends x a m
  /-- At a label of `tag` octets. -/
  | label {a m : Nat} {tag : U8} (read : x.val[a]? = some tag) (rest : Ends x (a + tag.val + 1) m) : Ends x a (m + tag.val + 1)

/-- After the label at `a`, the name ends within the octets that are left. -/
theorem Ends.next {x : Slice U8} {a m : Nat} {tag : U8} (ends : Ends x a m) (read : x.val[a]? = some tag) (nonzero : tag ≠ 0#u8) :
    ∃ m', m = m' + tag.val + 1 ∧ Ends x (a + tag.val + 1) m' := by
  cases ends with
  | past out => grind [List.getElem?_eq_none]
  | root zero => grind
  | label read' rest => obtain rfl : tag = _ := Option.some.inj (read.symm.trans read'); exact ⟨_, rfl, rest⟩

/-- One turn of a walk over the name: the octet it reads, and what is left of the name after a label. -/
theorem Ends.turn {x : Slice U8} {here : Usize} {m : Nat} (ends : Ends x here.val m) (inside : here < Slice.len x) :
    ∃ tag, x.val[here.val]? = some tag ∧ Slice.index_usize x here = ok tag ∧
      (tag ≠ 0#u8 → ∃ m', m = m' + tag.val + 1 ∧ ∀ next : Usize, next.val = here.val + tag.val + 1 → Ends x next.val m') := by
  have at_ : here.val < x.val.length := by scalar_tac
  have read := List.getElem?_eq_getElem at_
  refine ⟨_, read, (DnsEffect.Lib.slice_index_iff ..).mpr read, fun nonzero => ?_⟩
  obtain ⟨m', same, rest⟩ := ends.next read nonzero
  exact ⟨m', same, fun next is => is ▸ rest⟩

end DnsWork

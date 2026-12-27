import FictionetEngineDns

/-! # `Slots::new`, the one place proofs read it

A new table: every row holds `empty`, position `i` of the order names slot
`i` (as a `u16`), and the count is `0` (`Fresh`). The closure that fills the
order (`call_mut`) answers its index as a `u16`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Slots

/-- The closure `Slots::new` fills the order with: position `i` names slot `i`. -/
theorem new_call_mut_eq {T : Type} {N : Usize} (copy : core.marker.Copy T)
    (c : slots.Slots.new.closure T N) (i : Usize) :
    slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut copy c i =
      ok (UScalar.cast .U16 i, c) := by
  simp [slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut, lift]

theorem new_closure_inst {T : Type} (N : Usize) (copy : core.marker.Copy T) :
    (slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16 N copy).call_mut =
      slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut copy := rfl

/-- A new table: every row `empty`, position `i` naming slot `i`, no entries. -/
structure Fresh {T : Type} {N : Usize} (empty : T) (s : slots.Slots T N) : Prop where
  rows : s.rows = Array.repeat N empty
  order : ∀ i (h : i < s.order.val.length), (s.order.val[i]'h).val = i % 2 ^ 16
  count : s.count = 0#usize

/-- The effect of `Slots::new`: the table it answers is `Fresh`. -/
theorem new_spec {T : Type} (N : Usize) (copy : core.marker.Copy T) (empty : T) :
    ∃ s, slots.Slots.new N copy empty = ok s ∧ Fresh empty s := by
  have hs := core.array.from_fn.spec N
    (slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16 N copy) ()
    (fun _ _ => True) (fun i (v : U16) => v.val = i % 2 ^ 16) trivial
    (fun i g _ _ => by
      simp only [new_call_mut_eq]
      simp [UScalar.cast_val_eq])
  have hok : ∀ {α : Type} {m : Result α} {P : α → Prop}, m ⦃ P ⦄ → ∃ v, m = ok v ∧ P v := by
    intro α m P h; cases m <;> simp_all
  obtain ⟨a, ha, horder⟩ := hok hs
  unfold slots.Slots.new
  rw [ha, bind_ok]
  exact ⟨_, rfl, { rows := rfl, order := horder, count := rfl }⟩

end DnsEffect.Slots

import TcpLayer.Top.Join.Waiters

/-! # The waiter frame of a step

`WaiterKept mem before after`: every row of `after` holding a nonzero IPv6
resolution marker held the same marker at the same place in `before`, in the
same generation. It carries `WaitersAccounted` from
`before` to `after` for any resolution log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- Every row with a nonzero waiter after the step was at the same place
before it, with the same generation and the same marker. -/
def WaiterKept (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem after i row → row.incarnation.wait_v6 ≠ 0#u128 →
    ∃ old, SlotSome mem before i old ∧ row.generation = old.generation ∧
      row.incarnation.wait_v6 = old.incarnation.wait_v6

theorem WaiterKept.of_taken {before after : Tcp M Bf Rn Rw Ow} {taken : Usize → Nat}
    (kept : RowsTaken mem taken before after) :
    WaiterKept mem before after := by
  intro i row present marked
  obtain ⟨old, slot, same⟩ := kept.back i row present
  exact ⟨old, slot, same.1.generation, same.1.same_wait marked⟩

theorem WaiterKept.of_rowsKept {before after : Tcp M Bf Rn Rw Ow} (kept : RowsKept mem before after) :
    WaiterKept mem before after := .of_taken (kept.taken (taken := 0))

theorem WaiterKept.refl (s : Tcp M Bf Rn Rw Ow) : WaiterKept mem s s := .of_rowsKept (.refl s)

theorem WaiterKept.trans {a b c : Tcp M Bf Rn Rw Ow}
    (first : WaiterKept mem a b) (second : WaiterKept mem b c) : WaiterKept mem a c := by
  intro i row present marked
  obtain ⟨mid, inMid, generation, token⟩ := second i row present marked
  obtain ⟨old, inOld, generation', token'⟩ := first i mid inMid (fun zero => marked (token.trans zero))
  exact ⟨old, inOld, generation.trans generation', token.trans token'⟩

theorem WaiterKept.of_rows {before after : Tcp M Bf Rn Rw Ow} (same : after.rows = before.rows) :
    WaiterKept mem before after := .of_rowsKept (.of_rows same)

/-- `row_mut`'s write-back of nothing where it read nothing keeps every row. -/
theorem WaiterKept.of_vacant (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (none, back))
    (written : after.rows = back none) : WaiterKept mem before after :=
  .of_rowsKept (.of_vacant laws select written)

/-- A step that keeps every other place, and leaves at `at_` a row with the waiter that was
there, or with none. -/
theorem WaiterKept.of_but {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (others : RowsKeptBut mem at_ before after)
    (one : ∀ row, SlotSome mem after at_ row → row.incarnation.wait_v6 ≠ 0#u128 →
      ∃ old, SlotSome mem before at_ old ∧ row.generation = old.generation ∧
        row.incarnation.wait_v6 = old.incarnation.wait_v6) : WaiterKept mem before after := by
  intro i row present marked
  by_cases chosen : i = at_
  · subst chosen
    exact one row present marked
  · obtain ⟨old, slot, same⟩ := others.back i row chosen present
    exact ⟨old, slot, same.generation, same.same_wait marked⟩

/-- `row_mut`'s write-back of a row where it read one: the row written keeps
the waiter of the row read, or holds none. -/
theorem WaiterKept.of_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (marker : TcpEffect.waiter row = TcpEffect.waiter old ∨ row.incarnation.wait_v6 = 0#u128) :
    WaiterKept mem before after := by
  refine .of_but (.of_write laws select written) fun found present marked => ?_
  obtain ⟨rfl, prior⟩ := (slot_write laws select written).2.1 found present
  rcases marker with kept | gone
  · exact ⟨old, prior, UScalar.eq_of_val_eq (congrArg (·.1) kept), congrArg (·.2.1) kept⟩
  · exact (marked gone).elim

/-- A waiter frame carries the resolution log's account of the waiters. -/
theorem WaitersAccounted.of_waiterKept {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (kept : WaiterKept mem before after) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  obtain ⟨old, inOld, generation, token⟩ := kept i row present marked
  have nameEq : slotRecordId i row = slotRecordId i old := by
    unfold slotRecordId
    rw [generation]
  rw [nameEq, token]
  exact accounted i old inOld (fun zero => marked (token.trans zero))

end TcpLayerTopJoin

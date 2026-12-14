import TcpLayer.Top.Join.ResolutionActiveFailure
import TcpLayer.Effect.Output.TickWaiter

/-! # The waiter frame of a step

`WaiterKept mem before after`: every row of `after` holding a nonzero IPv6
resolution marker held the same marker at the same place in `before`, in the
same generation (`TcpEffect.waiter`). It carries `WaitersAccounted` from
`before` to `after` for any resolution log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- Every row with a nonzero waiter after the step was at the same place
before it, with the same generation and the same marker. -/
def WaiterKept (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem after i row → row.incarnation.wait_v6 ≠ 0#u64 →
    ∃ old, SlotSome mem before i old ∧ TcpEffect.waiter old = TcpEffect.waiter row

theorem WaiterKept.refl (s : Tcp M Bf Rn Rw Ow) : WaiterKept mem s s :=
  fun _ row present _ => ⟨row, present, rfl⟩

theorem WaiterKept.trans {a b c : Tcp M Bf Rn Rw Ow}
    (first : WaiterKept mem a b) (second : WaiterKept mem b c) : WaiterKept mem a c := by
  intro i row present marked
  obtain ⟨mid, inMid, same⟩ := second i row present marked
  have midMarked : mid.incarnation.wait_v6 ≠ 0#u64 := by
    intro zero
    apply marked
    have tokens := congrArg Prod.snd same
    exact tokens.symm.trans zero
  obtain ⟨old, inOld, same'⟩ := first i mid inMid midMarked
  exact ⟨old, inOld, same'.trans same⟩

theorem WaiterKept.of_rows {before after : Tcp M Bf Rn Rw Ow} (same : after.rows = before.rows) :
    WaiterKept mem before after := by
  intro i row present _
  refine ⟨row, ?_, rfl⟩
  simpa only [SlotSome, same] using present

/-- `row_mut`'s write-back of nothing where it read nothing keeps every row. -/
theorem WaiterKept.of_vacant (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (none, back))
    (written : after.rows = back none) : WaiterKept mem before after :=
  WaiterKept.of_rows (written.trans (laws.rows.2.2.2 _ _ _ select))

/-- `row_mut`'s write-back of a row where it read one: the row written keeps
the waiter of the row read, or holds none. -/
theorem WaiterKept.of_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (marker : TcpEffect.waiter row = TcpEffect.waiter old ∨ row.incarnation.wait_v6 = 0#u64) :
    WaiterKept mem before after := by
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 before.rows at_ old back select row
  intro i found ⟨count, counted, inside, read⟩ marked
  have oldCount := sameCount.symm.trans (written ▸ counted)
  have read := (congrArg
    (fun table => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i) written).symm.trans read
  rw [readBack] at read
  by_cases chosen : i = at_
  · subst i
    rw [ite_eq_left rfl] at read
    obtain rfl := Option.some.inj (Library.ok_inj read)
    rcases marker with kept | gone
    · obtain ⟨entry, _, seen, readMut⟩ := laws.rows.1 before.rows at_
      have entryEq := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
      change entry = some old at entryEq
      rw [entryEq] at seen
      exact ⟨old, ⟨count, oldCount, inside, seen⟩, kept.symm⟩
    · exact (marked gone).elim
  · rw [ite_eq_right chosen] at read
    exact ⟨found, ⟨count, oldCount, inside, read⟩, rfl⟩

/-- `row_mut`'s write-back of what it read keeps every row. -/
theorem WaiterKept.of_same_back (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (o, back))
    (written : after.rows = back o) : WaiterKept mem before after := by
  cases o with
  | none => exact .of_vacant laws select written
  | some old => exact .of_write laws select written (Or.inl rfl)

/-- A waiter frame carries the resolution log's account of the waiters. -/
theorem WaitersAccounted.of_waiterKept {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (kept : WaiterKept mem before after) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  obtain ⟨old, inOld, same⟩ := kept i row present marked
  have gen : old.generation = row.generation := UScalar.eq_of_val_eq (congrArg Prod.fst same)
  have token : old.incarnation.wait_v6 = row.incarnation.wait_v6 := congrArg Prod.snd same
  have nameEq : slotRecordId i row = slotRecordId i old := by
    unfold slotRecordId
    rw [gen]
  rw [nameEq, ← token]
  exact accounted i old inOld (fun zero => marked (token.symm.trans zero))

end TcpLayerTopJoin

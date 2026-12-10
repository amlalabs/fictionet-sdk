import Library
import TcpLayer.Inv.TopInv.OfFrame

/-!
# The slots of the host a seated cookie confirmation leaves

The take writes one slot, `at_`: it held the listener `row` and holds the
seated connection's final row `c'`; the slot count and every other slot are
as they were. The record of the slot keeps its name: `c'` has the listener's
generation.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerCookieInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row c' : conn.Conn Bf Rn}

/-- A slot of the new host is `at_` with `c'` or an old slot. -/
theorem slot_back
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c')) :
    ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = c') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  intro i r0 ⟨n, hn, hlt, hr⟩
  by_cases hi : i = at_
  · subst hi
    rw [hs'_at] at hr
    exact Or.inl ⟨rfl, (Option.some.inj (Library.ok_inj hr)).symm⟩
  · rw [hs'_other i hi] at hr
    exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩

/-- A slot of the old host is `at_` with `row` or a slot of the new host. -/
theorem slot_fwd (hslot : SlotSome mem s at_ row)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  intro i r0 ⟨n, hn, hlt, hr⟩
  by_cases hi : i = at_
  · subst hi
    obtain ⟨_, _, _, hr0⟩ := hslot
    rw [hr0] at hr
    exact Or.inl ⟨rfl, (Option.some.inj (Library.ok_inj hr)).symm⟩
  · exact Or.inr ⟨hi, n, by rw [hs'_cnt]; exact hn, hlt, by rw [hs'_other i hi]; exact hr⟩

/-- Slot `at_` of the new host holds `c'`. -/
theorem slot_at (hslot : SlotSome mem s at_ row)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c')) :
    SlotSome mem s' at_ c' := by
  obtain ⟨n, hn, hlt, _⟩ := hslot
  exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩

/-- The new row keeps the record's name. -/
theorem recordId_eq (hgen : c'.generation = row.generation) :
    slotRecordId at_ c' = slotRecordId at_ row := by
  simp only [slotRecordId, hgen]

/-- Another slot's record is another record. -/
theorem other_id_ne (i : Usize) (r0 : conn.Conn Bf Rn) (hi : i ≠ at_) :
    slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

end TcpLayerCookieInv

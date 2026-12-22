import FictionetLayerTcpCounted.Match
import StorageLaws
import FictionetLayerTcp.Groups.Owed

/-! # A rows table whose rows all hold a property

`RowsHeld mem P n t`: the table `t` counts `n` places and each row in it
satisfies `P`. A row written back through `row_mut` keeps it when the new row
satisfies `P` (`RowsLawful`: the count and the other rows are unchanged). The
host-level work bounds carry it through the steps of an arrival. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type}

/-- The table `t` counts `n` places and each of its rows satisfies `P`. -/
def RowsHeld (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop) (n : Std.Usize)
    (t : Rw) : Prop :=
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n ∧
    ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) →
      P row

variable {mem : memory.Memory M Bf Rn Rw Ow} {P : conn.Conn Bf Rn → Prop} {n : Std.Usize}
  {t : Rw}

theorem RowsHeld.count (h : RowsHeld mem P n t) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n :=
  h.1

theorem RowsHeld.of_row_mut
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (h : RowsHeld mem P n t) {i : Std.Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) : P row := by
  obtain ⟨o, back', hrow, hmut⟩ := laws.1 t i
  rw [hr] at hmut
  simp only [ok.injEq, Prod.mk.injEq] at hmut
  obtain ⟨rfl, -⟩ := hmut
  exact h.2 i row hrow

theorem RowsHeld.write
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (h : RowsHeld mem P n t) {i : Std.Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (hp : P row') : RowsHeld mem P n (back (some row')) := by
  obtain ⟨hc, hrows⟩ := laws.2.1 t i row back hr row'
  refine ⟨hc.trans h.1, fun j r hj => ?_⟩
  rw [hrows j] at hj
  split at hj
  · simp only [ok.injEq, Option.some.injEq] at hj
    exact hj ▸ hp
  · exact h.2 j r hj

theorem RowsHeld.vacant
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (h : RowsHeld mem P n t) {i : Std.Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back)) :
    RowsHeld mem P n (back none) := by
  rw [laws.2.2.2 t i back hr]
  exact h

end fictionet_layer_tcp.Counted

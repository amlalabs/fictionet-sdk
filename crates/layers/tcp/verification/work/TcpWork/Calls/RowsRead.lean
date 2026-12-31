import StorageLaws
import FictionetLayerTcp.Groups.Owed
import CoreProofs.Lemmas.CountedBound

/-! # A row read through `row_mut` is the row `row` reads

On lawful rows (`RowsLawful`) both views read the same row: the bounds a
call's work reads of the row it takes are those of the row the state holds. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem rows_row_of_row_mut {R T : Type} {rows : fictionet_core.layer.Rows R T}
    (law : Machines.Storage.RowsLawful rows) {t : R} {i : Std.Usize} {x : T}
    {back : Option T → R} (h : rows.row_mut t i = ok (some x, back)) :
    rows.row t i = ok (some x) := by
  obtain ⟨o, back', hrow, hmut⟩ := law.1 t i
  rw [h, ok.injEq, Prod.mk.injEq] at hmut
  rw [hrow, ← hmut.1]

/-- The rows after a row is written back through `row_mut` with a row within a
bound of the rows before keep the bound. -/
theorem rows_written_le {M Buffer Runs Rows Owed : Type}
    {mem : memory.Memory M Buffer Runs Rows Owed}
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {table : Rows} {at_ : Std.Usize} {row : conn.Conn Buffer Runs}
    {back : Option (conn.Conn Buffer Runs) → Rows}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table at_ =
      ok (some row, back))
    (written : conn.Conn Buffer Runs) (size : conn.Conn Buffer Runs → Nat) {K : Nat}
    (bound : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i =
      ok (some conn) → size conn ≤ K)
    (kept : size row ≤ K → size written ≤ K) :
    ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some written)) i =
      ok (some conn) → size conn ≤ K := by
  intro i conn hrow
  rw [((law.2.1 table at_ row back read written).2 i)] at hrow
  by_cases hi : i = at_
  · simp only [hi, ↓reduceIte, ok.injEq, Option.some.injEq] at hrow
    subst hrow
    exact kept (bound at_ row (rows_row_of_row_mut law read))
  · simp only [hi, ↓reduceIte] at hrow
    exact bound i conn hrow

/-- Each row of `table` has at most `F` groups of sent packets. -/
abbrev PacketsLe {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (table : Rw) (F : Nat) : Prop :=
  ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some conn) →
    conn.flight.len.val ≤ F

end fictionet_layer_tcp.Counted

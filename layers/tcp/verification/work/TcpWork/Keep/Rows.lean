import FictionetLayerTcp.Groups.Prepared
import StorageLaws
import TcpWork.Keep.Shrinks

/-! # Every row of a table within what a plan reads

`RowsWork R E F S s`: each row of `s`'s table has `RowWork R E F S`. On
lawful rows (`RowsLawful`) a row read for writing is the row read, and
writing a row back changes only its own place: a table whose rows keep
`RowWork` keeps it when one row is written back with `RowWork`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type _}

/-- Every row of `s`'s table has `RowWork R E F S`. -/
def RowsWork (mem : memory.Memory M Bf Rn Rw Ow) (R E F S : Nat) (s : Tcp M Bf Rn Rw Ow) :
    Prop :=
  ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
    RowWork R E F S row

variable {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  {R E F S : Nat}

include hRows in
/-- A row read for writing is the row read. -/
theorem row_of_row_mut {t : Rw} {i : Usize} {o : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok o := by
  obtain ⟨o', back', hr, hm'⟩ := hRows.1 t i
  rw [hm] at hm'
  simp only [ok.injEq, Prod.mk.injEq] at hm'
  rw [hr, hm'.1]

include hRows in
/-- A row of a table whose rows keep `RowWork`, read for writing, has it. -/
theorem RowsWork.row_mut {s : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s) {i : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, back)) : RowWork R E F S row :=
  hW i row (row_of_row_mut hRows hm)

include hRows in
/-- Writing back a row with `RowWork` keeps `RowsWork`. -/
theorem RowsWork.back {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s) {i : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, back))
    (hrows : s'.rows = back (some row')) (hrow' : RowWork R E F S row') :
    RowsWork mem R E F S s' := by
  intro j r hj
  obtain ⟨-, hread⟩ := hRows.2.1 s.rows i row back hm row'
  rw [hrows, hread j] at hj
  by_cases hji : j = i
  · rw [if_pos hji] at hj
    simp only [ok.injEq, Option.some.injEq] at hj
    rw [← hj]
    exact hrow'
  · rw [if_neg hji] at hj
    exact hW j r hj

include hRows in
/-- Writing back nothing where there was no row keeps the table. -/
theorem RowsWork.back_none {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s) {i : Usize}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (none, back))
    (hrows : s'.rows = back none) : RowsWork mem R E F S s' := by
  intro j r hj
  rw [hrows, hRows.2.2.2 s.rows i back hm] at hj
  exact hW j r hj

/-- A table with the same rows keeps `RowsWork`. -/
theorem RowsWork.of_rows {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s)
    (hrows : s'.rows = s.rows) : RowsWork mem R E F S s' := by
  intro j r hj
  rw [hrows] at hj
  exact hW j r hj

include hRows in
/-- Writing a row back keeps the table's count. -/
theorem count_back {t : Rw} {i : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row')) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t :=
  (hRows.2.1 t i row back hm row').1

end fictionet_layer_tcp.Counted

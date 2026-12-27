import Library
import FictionetLayerTcp
import StorageLaws
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Data.General.Defs

/-! # Hosts the header-predicted branches write, read as `take_general`'s

* `obs_back`: a host with a row written back as it was reads the same.
* `obs_accept`: the host a header-predicted branch writes reads as the host
  `take_general` writes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false

namespace TcpLayerTopDataTakePredicted

open Library (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- A host with a row written back as it was reads the same. -/
theorem obs_back (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row, back)) :
    TcpObsEq mem { s1 with rows := back (some row) } s1 := by
  obtain ⟨o, back', hrow, hmut'⟩ := laws.rows.1 s1.rows at_
  rw [hmut] at hmut'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hmut')
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s1.rows at_ row back hmut row
  refine ⟨rfl, hcnt, fun j => ?_⟩
  rw [hread j]
  by_cases hj : j = at_
  · subst hj; simp [hrow]
  · simp [hj]

/-- The host the fast branch writes reads as the host `take_general` writes:
the same row in the slot, the other slots kept, and the host already owes the
reports and the negative advice `take_general` adds. -/
theorem obs_accept (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row X : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (rows2 : Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row, back))
    (hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ = ok (some X))
    (hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    (hrep : s1.reports_owed = false → row.reports.pending = false)
    (hadv : s1.advice_owed = false → row.retrans.negative_advice_owed = false)
    (hXrep : X.reports = row.reports) :
    TcpObsEq mem { s1 with rows := back (some X) }
      { s1 with
        rows := rows2
        reports_owed := s1.reports_owed || row.reports.pending || X.reports.pending
        advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } := by
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s1.rows at_ row back hmut X
  refine ⟨?_, by rw [hcnt, hcnt2], fun j => ?_⟩
  · rw [hXrep]
    cases hr : s1.reports_owed <;> cases ha : s1.advice_owed
    · simp [hrep hr, hadv ha]
    · simp [hrep hr]
    · simp [hadv ha]
    · simp
  · rw [hread j]
    by_cases hj : j = at_
    · subst hj; simp [hrow2]
    · simp only [hj, ↓reduceIte]; exact (hother2 j hj).symm

/-- Two hosts that hold the same row `X` at `at_` over `s1`'s other rows, and
owe the same reports and negative advice once `s1` is known to owe what its
row `row` owed, read the same. -/
theorem obs_rows (mem : memory.Memory M Bf Rn Rw Ow)
    (s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row X : conn.Conn Bf Rn) (rowsA rows2 : Rw)
    (hcntA : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsA =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hrowA : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsA at_ = ok (some X))
    (hotherA : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsA j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    (hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ = ok (some X))
    (hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    (hrep : s1.reports_owed = false → row.reports.pending = false)
    (hadv : s1.advice_owed = false → row.retrans.negative_advice_owed = false) :
    TcpObsEq mem { s1 with rows := rowsA, reports_owed := s1.reports_owed || X.reports.pending }
      { s1 with
        rows := rows2
        reports_owed := s1.reports_owed || row.reports.pending || X.reports.pending
        advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } := by
  refine ⟨?_, by rw [hcntA, hcnt2], fun j => ?_⟩
  · cases hr : s1.reports_owed <;> cases ha : s1.advice_owed
    · simp [hrep hr, hadv ha]
    · simp [hrep hr]
    · simp [hadv ha]
    · simp
  · by_cases hj : j = at_
    · subst hj; rw [hrowA, hrow2]
    · rw [hotherA j hj, hother2 j hj]

end TcpLayerTopDataTakePredicted

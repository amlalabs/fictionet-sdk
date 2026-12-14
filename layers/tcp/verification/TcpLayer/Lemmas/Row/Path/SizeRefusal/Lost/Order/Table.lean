import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Rel

/-! # Write-backs onto a table with one row's path MSS set

`prepare_path` reads the host a prepare leaves with the chosen row's path MSS
set as some table `t'` (`RowsPath at_ pm t t'`). The steps after it write the
chosen row back through the write-back `back` of the prepare's table `t`.

* `rowsPath_other`, `rowsPath_at`: what `t'` reads in each slot.
* `back_over_path`: `back` reads as a write-back of `t'` too.
* `pathBack`: a write-back of `t` that answers `t'` itself for the chosen row
  with its path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {at_ : Usize} {pm : U64} {t t' : Rw}

/-- `t'` reads as `t` in every other slot. -/
theorem rowsPath_other
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hP : RowsPath mem at_ pm t t') {j : Usize} (hj : j ≠ at_) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j := by
  obtain ⟨o, _, hr, _⟩ := lawful.1 t j
  rw [hP.row j o hr, hr]
  cases o with
  | none => rfl
  | some c => rw [Option.map_some, slotRow_ne pm hj]

/-- `t'` reads the chosen row with its path MSS set. -/
theorem rowsPath_at (hP : RowsPath mem at_ pm t t') {r : conn.Conn Bf Rn}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t at_ = ok (some r)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' at_ = ok (some (setPath pm r)) := by
  rw [hP.row at_ _ hr, Option.map_some, slotRow_at]

/-- A write-back of `t` at `at_` reads as one of `t'`. -/
theorem back_over_path
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hP : RowsPath mem at_ pm t t') (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j) :
    (∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t') ∧
    (∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j) := by
  refine ⟨fun x => (backCount x).trans hP.count.symm, fun x j => ?_⟩
  rw [backRow]
  by_cases hj : j = at_
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    exact (rowsPath_other lawful hP hj).symm

/-- A write-back of `t` at `at_` that answers `t'` for the row `t` holds there
with its path MSS set. -/
theorem pathBack
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hP : RowsPath mem at_ pm t t') {r : conn.Conn Bf Rn}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t at_ = ok (some r))
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j) :
    ∃ back₁ : Option (conn.Conn Bf Rn) → Rw,
      back₁ (some (setPath pm r)) = t' ∧
      (∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back₁ (some x)) =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t) ∧
      (∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back₁ (some x)) j =
        if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j) := by
  classical
  refine ⟨fun x => if x = some (setPath pm r) then t' else back x, by simp, fun x => ?_,
    fun x j => ?_⟩
  · by_cases hx : some x = some (setPath pm r)
    · simp only [hx, ↓reduceIte]; exact hP.count
    · simp only [hx, ↓reduceIte]; exact backCount x
  · by_cases hx : some x = some (setPath pm r)
    · simp only [hx, ↓reduceIte]
      obtain rfl := Option.some.inj hx
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte]; exact rowsPath_at hP hr
      · simp only [hj, ↓reduceIte]; exact rowsPath_other lawful hP hj
    · simp only [hx, ↓reduceIte]; exact backRow x j

end TcpLayerPrepareFrame

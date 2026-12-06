module

public import FictionetLayerTcp.Groups.assemble_merge_from_loop
public import CoreProofs.Lemmas.Loop.For
import Library

@[expose] public section

/-! # `assemble::merge_from`, the one place proofs read it

`merge_from` starts from `hi = max(end, rows[i].end)`, folds over
`rows[i + 1 .. len]` extending `hi` and counting every run whose start is
`≤ hi`, and removes those `gone` runs after `i`.

`merge_from_effect` states a run as `MergeFromRun`, with its scan loop stated
as `MergeFromLoopRun` (`Loop.LoopFold`). This is the only file that unfolds
`assemble.merge_from` or names `assemble.merge_from_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One fold step of `assemble::merge_from`'s scan at index `j`. -/
inductive MergeFromStep (rows : Slice assemble.Run) (j : Usize) (acc : U64 × Usize) :
    (U64 × Usize) → Prop
  | absorb {run : assemble.Run} {gone1 : Usize}
      (read : Slice.index_usize rows j = ok run)
      (overlap : run.start ≤ acc.1)
      (incGone : acc.2 + 1#usize = ok gone1) :
      MergeFromStep rows j acc (if run.end > acc.1 then run.end else acc.1, gone1)
  | keep {run : assemble.Run}
      (read : Slice.index_usize rows j = ok run)
      (disjoint : ¬ (run.start ≤ acc.1)) :
      MergeFromStep rows j acc acc

/-- A run of `assemble::merge_from`'s fold loop over `rows[j..len]`. -/
abbrev MergeFromLoopRun (rows : Slice assemble.Run) (len : Usize)
    (j : Usize) (acc out : U64 × Usize) : Prop :=
  Loop.LoopFold len (MergeFromStep rows) j acc out

private theorem merge_from_loop_iff (rows : Slice assemble.Run) (len : Usize)
    (j : Usize) (acc out : U64 × Usize) :
    assemble.merge_from_loop rows len acc.1 acc.2 j = ok out ↔
      MergeFromLoopRun rows len j acc out := by
  refine Loop.loopFold_iff (fun a idx => assemble.merge_from_loop rows len a.1 a.2 idx) len
    (MergeFromStep rows) ?_ ?_ j acc out
  · intro a idx r hge
    rcases a with ⟨hi, gone⟩
    dsimp only
    have hnot : ¬ (idx < len) := fun h => hge (by scalar_tac)
    conv_lhs => rw [assemble.merge_from_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro a idx idx1 r hlt hinc
    rcases a with ⟨hi, gone⟩
    dsimp only
    have hlt' : idx < len := by scalar_tac
    conv_lhs => rw [assemble.merge_from_loop]
    simp only [hlt', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨run, hread, h1⟩ := Library.bind_ok_inv h
      by_cases hov : run.start ≤ hi
      · simp only [hov, ↓reduceIte] at h1
        have hhi2 : (if run.end > hi then ok run.end else ok hi) =
            ok (if run.end > hi then run.end else hi) := by
          split <;> rfl
        obtain ⟨res, hres, h2⟩ := Library.bind_ok_inv h1
        rw [hhi2, bind_ok] at hres
        obtain ⟨gone1, hgone, hres_ok⟩ := Library.bind_ok_inv hres
        cases Library.ok_inj hres_ok
        simp only [uncurry_apply_pair] at h2
        obtain ⟨idx1', hinc', hrest⟩ := Library.bind_ok_inv h2
        rw [hinc] at hinc'
        cases Library.ok_inj hinc'
        exact ⟨(if run.end > hi then run.end else hi, gone1),
          .absorb hread hov hgone, hrest⟩
      · simp only [hov, ↓reduceIte, bind_ok, uncurry_apply_pair] at h1
        obtain ⟨idx1', hinc', hrest⟩ := Library.bind_ok_inv h1
        rw [hinc] at hinc'
        cases Library.ok_inj hinc'
        exact ⟨(hi, gone), .keep hread hov, hrest⟩
    · rintro ⟨acc1, hstep, hrest⟩
      match hstep with
      | .absorb (run := run) (read := hread) (overlap := hov) (incGone := hgone) =>
        rw [hread, bind_ok]
        simp only [hov, ↓reduceIte]
        have hhi2 : (if run.end > hi then ok run.end else ok hi) =
            ok (if run.end > hi then run.end else hi) := by
          split <;> rfl
        simp only [hhi2, bind_ok, hgone, uncurry_apply_pair, hinc]
        exact hrest
      | .keep (read := hread) (disjoint := hdisj) =>
        rw [hread, bind_ok]
        simp only [hdisj, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [hinc, bind_ok]
        exact hrest

/-- What a run of `assemble::merge_from` answers. -/
inductive MergeFromRun (rows : Slice assemble.Run) (len i : Usize) (stop : U64) :
    ((U64 × Usize) × Slice assemble.Run) → Prop
  | mk {r : assemble.Run} {hi hi1 : U64} {j gone left : Usize} {rows1 : Slice assemble.Run}
      (read : Slice.index_usize rows i = ok r)
      (hiInit : seq.max64 stop r.end = ok hi)
      (nextIdx : i + 1#usize = ok j)
      (loop : MergeFromLoopRun rows len j (hi, 0#usize) (hi1, gone))
      (removed : assemble.remove rows len j gone = ok (left, rows1)) :
      MergeFromRun rows len i stop ((hi1, left), rows1)

/-- `assemble::merge_from` answers `out` exactly when `MergeFromRun` says so. -/
theorem merge_from_effect (rows : Slice assemble.Run) (len i : Usize) (stop : U64)
    (out : (U64 × Usize) × Slice assemble.Run) :
    assemble.merge_from rows len i stop = ok out ↔ MergeFromRun rows len i stop out := by
  unfold assemble.merge_from
  constructor
  · intro h
    obtain ⟨r, hread, h1⟩ := Library.bind_ok_inv h
    obtain ⟨hi, hhi, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨j, hj, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨hi1, gone⟩, hloop, h4⟩ := Library.bind_ok_inv h3
    simp only [uncurry_apply_pair] at h4
    obtain ⟨i1, hi1', h5⟩ := Library.bind_ok_inv h4
    rw [hj] at hi1'
    cases Library.ok_inj hi1'
    obtain ⟨⟨left, rows1⟩, hrem, hok⟩ := Library.bind_ok_inv h5
    simp only [uncurry_apply_pair] at hok
    cases Library.ok_inj hok
    exact .mk hread hhi hj ((merge_from_loop_iff rows len j (hi, 0#usize) (hi1, gone)).mp hloop) hrem
  · intro run
    match run with
    | .mk (read := hread) (hiInit := hhi) (nextIdx := hj) (loop := hloop) (removed := hrem) =>
      rw [hread, bind_ok, hhi, bind_ok, hj, bind_ok]
      rw [(merge_from_loop_iff rows len _ _ _).mpr hloop, bind_ok]
      simp only [uncurry_apply_pair, bind_ok, hrem]

end TcpEffect

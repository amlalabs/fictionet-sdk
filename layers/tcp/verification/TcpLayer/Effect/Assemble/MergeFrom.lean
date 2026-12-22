module

public import FictionetLayerTcp.Groups.assemble_merge_from_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
import all FictionetLayerTcp.Groups.assemble_merge_from_loop

@[expose] public section

/-! # `assemble::merge_from`, the one place proofs read it

`merge_from` starts from `hi = max(end, rows[i].end)` and walks
`rows[i + 1 .. len]` while each run starts at or before `hi`, extending `hi`
and counting the absorbed runs in `gone`, stopping at `len` or at the first
run that starts past `hi`, and then removes those `gone` runs after `i`.

`merge_from_effect` states a run as `MergeFromRun`, with its scan loop stated
as `MergeFromLoopRun` (`Loop.LoopWhile`). This is the only file that unfolds
`assemble.merge_from` or names `assemble.merge_from_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One absorption round of `assemble::merge_from`'s scan loop. -/
inductive MergeFromStep (rows : Slice assemble.Run) (len : Usize) :
    (U64 × Usize × Usize) → (U64 × Usize × Usize) → Prop
  | mk {hi : U64} {gone j gone1 j1 : Usize} {run : assemble.Run}
      (below : j < len)
      (read : Slice.index_usize rows j = ok run)
      (touches : ¬ (run.start > hi))
      (incGone : gone + 1#usize = ok gone1)
      (incIdx : j + 1#usize = ok j1) :
      MergeFromStep rows len (hi, gone, j) (if run.end > hi then run.end else hi, gone1, j1)

/-- Termination of `assemble::merge_from`'s scan loop: past `len` or at a gap. -/
inductive MergeFromDone (rows : Slice assemble.Run) (len : Usize) :
    (U64 × Usize × Usize) → (U64 × Usize) → Prop
  | past {hi : U64} {gone j : Usize}
      (atEnd : ¬ (j < len)) :
      MergeFromDone rows len (hi, gone, j) (hi, gone)
  | gap {hi : U64} {gone j : Usize} {run : assemble.Run}
      (below : j < len)
      (read : Slice.index_usize rows j = ok run)
      (ahead : run.start > hi) :
      MergeFromDone rows len (hi, gone, j) (hi, gone)

/-- A run of `assemble::merge_from`'s scan loop from `j` and `acc` to `out`. -/
abbrev MergeFromLoopRun (rows : Slice assemble.Run) (len : Usize)
    (j : Usize) (acc out : U64 × Usize) : Prop :=
  Loop.LoopWhile (MergeFromStep rows len) (MergeFromDone rows len) (acc.1, acc.2, j) out

private theorem merge_from_loop_iff (rows : Slice assemble.Run) (len : Usize)
    (j : Usize) (acc out : U64 × Usize) :
    assemble.merge_from_loop rows len acc.1 acc.2 j = ok out ↔
      MergeFromLoopRun rows len j acc out := by
  rcases acc with ⟨hi, gone⟩
  dsimp only
  constructor
  · revert out
    revert j
    revert gone
    revert hi
    apply assemble.merge_from_loop.fixpoint_induct rows len
      (motive := fun f => ∀ hi gone j out, f hi gone j = ok out →
        MergeFromLoopRun rows len j (hi, gone) out)
    · exact Loop.answers_admissible3
        (fun hi gone j out => MergeFromLoopRun rows len j (hi, gone) out)
    · intro f ih hi gone j out h
      dsimp only at h
      by_cases hlt : j < len
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨run, hread, h1⟩ := Library.bind_ok_inv h
        by_cases hgap : run.start > hi
        · simp only [hgap, ↓reduceIte] at h1
          cases Library.ok_inj h1
          exact .done (.gap hlt hread hgap)
        · simp only [hgap, ↓reduceIte] at h1
          have hhi1 : (if run.end > hi then ok run.end else ok hi) =
              ok (if run.end > hi then run.end else hi) := by
            split <;> rfl
          rw [hhi1, bind_ok] at h1
          obtain ⟨gone1, hgone, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨j1, hj1, hrest⟩ := Library.bind_ok_inv h2
          exact .step (.mk hlt hread hgap hgone hj1) (ih _ gone1 j1 out hrest)
      · simp only [hlt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.past hlt)
  · intro run
    have hloop : ∀ (s : U64 × Usize × Usize) (out : U64 × Usize),
        Loop.LoopWhile (MergeFromStep rows len) (MergeFromDone rows len) s out →
        assemble.merge_from_loop rows len s.1 s.2.1 s.2.2 = ok out := by
      intro s out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .past (atEnd := hge) .. =>
          rw [assemble.merge_from_loop]
          simp only [hge, ↓reduceIte]
        | .gap (below := hlt) (read := hread) (ahead := hgap) .. =>
          rw [assemble.merge_from_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hgap]
      | step next _ ih =>
        match next with
        | .mk (hi := hi) (run := run) (below := hlt) (read := hread) (touches := htouch)
            (incGone := hgone) (incIdx := hj1) .. =>
          rw [assemble.merge_from_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, htouch]
          have hhi1 : (if run.end > hi then ok run.end else ok hi) =
              ok (if run.end > hi then run.end else hi) := by
            split <;> rfl
          rw [hhi1, bind_ok, hgone, bind_ok, hj1, bind_ok]
          exact ih
    exact hloop (hi, gone, j) out run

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
    | .mk (read := hread) (hiInit := hhi) (nextIdx := hj) (loop := hloop) (removed := hrem) .. =>
      rw [hread, bind_ok, hhi, bind_ok, hj, bind_ok]
      rw [(merge_from_loop_iff rows len _ _ _).mpr hloop, bind_ok]
      simp only [uncurry_apply_pair, bind_ok, hrem]

end TcpEffect

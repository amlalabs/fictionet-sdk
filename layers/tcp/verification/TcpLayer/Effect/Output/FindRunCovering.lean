import FictionetLayerTcp.Groups.output_find_run_covering_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `output::find_run_covering`, the one place proofs read it

`find_run_covering` searches `rows[..len]` for the first run covering `pos`
(`run.start ≤ pos` and `pos < run.end`), answering its index `j`, or `len` when
every index below `len` is passed over.

`find_run_covering_effect` states a run as `FindRunCoveringRun`, built from
`Loop.LoopFirst` over `[0, len)` via `Loop.loopSearch_iff` with
`FindRunCoveringSkip` and `FindRunCoveringHit`. This is the only file that
unfolds `output.find_run_covering` and `output.find_run_covering_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Row `j` is passed over: it reads from `rows` and does not cover `pos`. -/
inductive FindRunCoveringSkip (rows : Slice assemble.Run) (pos : U64) (j : Usize) : Prop
  | skip {run : assemble.Run}
      (read : Slice.index_usize rows j = ok run)
      (miss : ¬ (run.start.val ≤ pos.val ∧ pos.val < run.end.val)) :
      FindRunCoveringSkip rows pos j

/-- Row `j` hits: it reads from `rows` and covers `pos`. -/
private inductive FindRunCoveringHit (rows : Slice assemble.Run) (pos : U64) : Usize → Usize → Prop
  | hit {j : Usize} {run : assemble.Run}
      (read : Slice.index_usize rows j = ok run)
      (covers : run.start.val ≤ pos.val ∧ pos.val < run.end.val) :
      FindRunCoveringHit rows pos j j

/-- What a run of `find_run_covering` answered: the first index below `len`
whose run covers `pos`, or `len` when every index below `len` is passed over. -/
inductive FindRunCoveringRun (rows : Slice assemble.Run) (len : Usize) (pos : U64) : Usize → Prop
  /-- Index `j` below `len` reads a run covering `pos`, and every earlier index
  was passed over. -/
  | found {j : Usize} {run : assemble.Run}
      (below : j.val < len.val)
      (read : Slice.index_usize rows j = ok run)
      (covers : run.start.val ≤ pos.val ∧ pos.val < run.end.val)
      (before : ∀ k : Usize, k.val < j.val → FindRunCoveringSkip rows pos k) :
      FindRunCoveringRun rows len pos j
  /-- Every index below `len` was passed over, so `find_run_covering` answers
  `len`. -/
  | none
      (all : ∀ k : Usize, k.val < len.val → FindRunCoveringSkip rows pos k) :
      FindRunCoveringRun rows len pos len

/-- The answer is at most `len`. -/
theorem FindRunCoveringRun.le {rows : Slice assemble.Run} {len : Usize} {pos : U64} {r : Usize}
    (run : FindRunCoveringRun rows len pos r) : r.val ≤ len.val := by
  cases run with
  | found below => exact Nat.le_of_lt below
  | none => exact le_refl _

private theorem coversFlag_iff (run : assemble.Run) (pos : U64) :
    ((run.start <= pos) && (pos < run.end)) = true ↔
      run.start.val ≤ pos.val ∧ pos.val < run.end.val := by
  by_cases h1 : run.start.val ≤ pos.val <;> by_cases h2 : pos.val < run.end.val <;>
    simp [h1, h2, UScalar.le_equiv, UScalar.lt_equiv]

private theorem find_run_covering_loop_body (rows : Slice assemble.Run) (len : Usize) (pos : U64)
    (j : Usize) {run : assemble.Run} (below : j.val < len.val)
    (read : Slice.index_usize rows j = ok run) :
    output.find_run_covering_loop rows len pos j =
      (if (run.start <= pos) && (pos < run.end) then ok j
      else do
        let j1 ← j + 1#usize
        output.find_run_covering_loop rows len pos j1) := by
  have hlt : j < len := below
  conv_lhs => unfold output.find_run_covering_loop
  simp only [hlt, ↓reduceIte, read, bind_ok]

private theorem find_run_covering_loop_iff (rows : Slice assemble.Run) (len : Usize) (pos : U64) :
    ∀ start r,
      output.find_run_covering_loop rows len pos start = ok r ↔
        Loop.LoopFirst len (FindRunCoveringSkip rows pos) (FindRunCoveringHit rows pos) len
          start r := by
  apply Loop.loopSearch_iff (fun j => output.find_run_covering_loop rows len pos j) len
    (FindRunCoveringSkip rows pos) (FindRunCoveringHit rows pos) len
  · intro j r past
    have hge : ¬ j < len := past
    conv_lhs => unfold output.find_run_covering_loop
    simp only [hge, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro j j1 r below inc
    have hlt : j < len := below
    constructor
    · intro h
      have h0 := h
      conv_lhs at h0 => unfold output.find_run_covering_loop
      simp only [hlt, ↓reduceIte] at h0
      obtain ⟨run, read, -⟩ := Library.bind_ok_inv h0
      rw [find_run_covering_loop_body rows len pos j below read] at h
      by_cases hc : ((run.start <= pos) && (pos < run.end)) = true
      · simp only [hc, ↓reduceIte] at h
        cases Library.ok_inj h
        exact Or.inl (.hit read ((coversFlag_iff run pos).mp hc))
      · simp only [hc, inc, bind_ok] at h
        exact Or.inr ⟨.skip read (fun cov => hc ((coversFlag_iff run pos).mpr cov)), h⟩
    · rintro (hit | ⟨skip, rest⟩)
      · cases hit with
        | hit read covers =>
          have hcov := (coversFlag_iff _ pos).mpr covers
          rw [find_run_covering_loop_body rows len pos j below read]
          simp only [hcov, ↓reduceIte]
      · cases skip with
        | @skip run read miss =>
          have hmiss : ¬ (((run.start <= pos) && (pos < run.end)) = true) :=
            fun hc => miss ((coversFlag_iff run pos).mp hc)
          rw [find_run_covering_loop_body rows len pos j below read,
            ite_eq_right hmiss, inc, bind_ok]
          exact rest

/-- The effect lemma of `output::find_run_covering`, the only proof that unfolds
it (with `output.find_run_covering_loop`). -/
theorem find_run_covering_effect (rows : Slice assemble.Run) (len : Usize) (pos : U64)
    (r : Usize) :
    output.find_run_covering rows len pos = ok r ↔ FindRunCoveringRun rows len pos r := by
  unfold output.find_run_covering
  rw [find_run_covering_loop_iff]
  constructor
  · intro h
    cases h with
    | hit _ below before at_j =>
      cases at_j with
      | hit read covers =>
        exact .found below read covers (fun k hk => before k (Nat.zero_le _) hk)
    | none all =>
      exact .none (fun k hk => all k (Nat.zero_le _) hk)
  · intro run
    cases run with
    | found below read covers before =>
      exact .hit (Nat.zero_le _) below (fun k _ hk => before k hk) (.hit read covers)
    | none all =>
      exact .none (fun k _ hk => all k hk)

end TcpEffect

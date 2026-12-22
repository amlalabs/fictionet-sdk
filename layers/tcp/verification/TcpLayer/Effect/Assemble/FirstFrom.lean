module

public import FictionetLayerTcp.Groups.assemble_first_from_loop
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetLayerTcp.Groups.assemble_first_from_loop

@[expose] public section

/-! # `assemble::first_from`, the one place proofs read it

`first_from` scans `rows[0..len]` in order and answers the first index whose
run reaches `at` (`r.end ≥ at`), or `len` when every run ends below `at`.

`first_from_effect` states a run as `FirstFromRun` (via `Loop.LoopFirst`).
This is the only file that unfolds `assemble.first_from` or names
`assemble.first_from_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Index `i` is skipped by `first_from`: its run ends strictly below `at_`. -/
inductive FirstFromSkip (rows : Slice assemble.Run) (at_ : U64) (i : Usize) : Prop
  | mk {r : assemble.Run}
      (read : Slice.index_usize rows i = ok r)
      (below : ¬ (r.end ≥ at_)) :
      FirstFromSkip rows at_ i

/-- Index `i` hits in `first_from`: its run reaches `at_`, answering `i`. -/
inductive FirstFromHit (rows : Slice assemble.Run) (at_ : U64) (i : Usize) : Usize → Prop
  | mk {r : assemble.Run}
      (read : Slice.index_usize rows i = ok r)
      (reached : r.end ≥ at_) :
      FirstFromHit rows at_ i i

/-- A run of `assemble::first_from` over `rows[0..len]` from `at_`. -/
abbrev FirstFromRun (rows : Slice assemble.Run) (len : Usize) (at_ : U64) (out : Usize) : Prop :=
  Loop.LoopFirst len (FirstFromSkip rows at_) (FirstFromHit rows at_) len 0#usize out

private theorem first_from_loop_iff (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (start out : Usize) :
    assemble.first_from_loop rows len at_ start = ok out ↔
      Loop.LoopFirst len (FirstFromSkip rows at_) (FirstFromHit rows at_) len start out := by
  refine Loop.loopSearch_iff (assemble.first_from_loop rows len at_) len
    (FirstFromSkip rows at_) (FirstFromHit rows at_) len ?_ ?_ start out
  · intro i r hge
    have hnot : ¬ (i < len) := fun h => hge (by scalar_tac)
    conv_lhs => rw [assemble.first_from_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt hinc
    have hlt' : i < len := by scalar_tac
    conv_lhs => rw [assemble.first_from_loop]
    simp only [hlt', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨row, hread, h1⟩ := Library.bind_ok_inv h
      by_cases hreach : row.end ≥ at_
      · simp only [hreach, ↓reduceIte] at h1
        cases Library.ok_inj h1
        exact Or.inl (.mk hread hreach)
      · simp only [hreach, ↓reduceIte] at h1
        obtain ⟨i1', hinc', hrest⟩ := Library.bind_ok_inv h1
        rw [hinc] at hinc'
        cases Library.ok_inj hinc'
        exact Or.inr ⟨.mk hread hreach, hrest⟩
    · intro h
      exact h.elim
        (fun hhit => by
          match hhit with
          | .mk (read := hread) (reached := hreach) =>
            rw [hread, bind_ok]
            simp only [hreach, ↓reduceIte])
        (fun hsk => by
          obtain ⟨hskip, hrest⟩ := hsk
          match hskip with
          | .mk (read := hread) (below := hbelow) =>
            rw [hread, bind_ok]
            simp only [hbelow, ↓reduceIte, hinc, bind_ok]
            exact hrest)

/-- `assemble::first_from` answers `out` exactly when `FirstFromRun` says so. -/
theorem first_from_effect (rows : Slice assemble.Run) (len : Usize) (at_ : U64) (out : Usize) :
    assemble.first_from rows len at_ = ok out ↔ FirstFromRun rows len at_ out := by
  unfold assemble.first_from
  exact first_from_loop_iff rows len at_ 0#usize out

end TcpEffect

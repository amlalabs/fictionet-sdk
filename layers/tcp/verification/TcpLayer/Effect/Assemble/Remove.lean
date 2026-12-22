module

public import FictionetLayerTcp.Groups.assemble_remove_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
import all FictionetLayerTcp.Groups.assemble_remove_loop

@[expose] public section

/-! # `assemble::remove`, the one place proofs read it

`remove` deletes `count` runs starting at index `i` in `rows[0..len]`: if
`count = 0`, it returns `(len, rows)` unchanged; otherwise it shifts
`rows[i + count .. len]` left by `count` slots and returns
`(len - count, rows')`.

`remove_effect` states a run as `RemoveRun`, with its left-shift loop stated
as `RemoveShiftRun` (`Loop.LoopWhile`). This is the only file that unfolds
`assemble.remove` or names `assemble.remove_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One left-shift round of `assemble::remove`: copy `rows[k + count]` to `rows[k]`. -/
inductive RemoveShiftStep (len count : Usize) :
    (Slice assemble.Run × Usize) → (Slice assemble.Run × Usize) → Prop
  | mk {rows rows1 : Slice assemble.Run} {k idx k1 : Usize} {r : assemble.Run}
      (srcIdx : k + count = ok idx)
      (below : idx < len)
      (read : Slice.index_usize rows idx = ok r)
      (write : Slice.update rows k r = ok rows1)
      (inc : k + 1#usize = ok k1) :
      RemoveShiftStep len count (rows, k) (rows1, k1)

/-- Termination of `assemble::remove`'s shift loop: `k + count` has reached `len`. -/
inductive RemoveShiftDone (len count : Usize) :
    (Slice assemble.Run × Usize) → Slice assemble.Run → Prop
  | mk {rows : Slice assemble.Run} {k idx : Usize}
      (srcIdx : k + count = ok idx)
      (past : ¬ (idx < len)) :
      RemoveShiftDone len count (rows, k) rows

/-- A run of `assemble::remove`'s shift loop from `(rows, k)` to `out`. -/
abbrev RemoveShiftRun (len count : Usize) (rows : Slice assemble.Run) (k : Usize)
    (out : Slice assemble.Run) : Prop :=
  Loop.LoopWhile (RemoveShiftStep len count) (RemoveShiftDone len count) (rows, k) out

private theorem remove_loop_iff (len count : Usize) (rows : Slice assemble.Run) (k : Usize)
    (out : Slice assemble.Run) :
    assemble.remove_loop rows len count k = ok out ↔ RemoveShiftRun len count rows k out := by
  constructor
  · revert rows k out
    apply assemble.remove_loop.fixpoint_induct len count
      (motive := fun f => ∀ rows k out, f rows k = ok out → RemoveShiftRun len count rows k out)
    · exact Loop.answers_admissible2 (fun rows k out => RemoveShiftRun len count rows k out)
    · intro f ih rows k out h
      dsimp only at h
      obtain ⟨idx, hidx, h1⟩ := Library.bind_ok_inv h
      by_cases hlt : idx < len
      · simp only [hlt, ↓reduceIte] at h1
        obtain ⟨r, hread, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨rows1, hwrite, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨k1, hinc, hrest⟩ := Library.bind_ok_inv h3
        exact .step (.mk hidx hlt hread hwrite hinc) (ih rows1 k1 out hrest)
      · simp only [hlt, ↓reduceIte] at h1
        cases Library.ok_inj h1
        exact .done (.mk hidx hlt)
  · intro run
    have hloop : ∀ (p : Slice assemble.Run × Usize) (out : Slice assemble.Run),
        Loop.LoopWhile (RemoveShiftStep len count) (RemoveShiftDone len count) p out →
        assemble.remove_loop p.1 len count p.2 = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .mk (srcIdx := hidx) (past := hpast) =>
          rw [assemble.remove_loop, hidx, bind_ok]
          simp only [hpast, ↓reduceIte]
      | step next _ ih =>
        match next with
        | .mk (srcIdx := hidx) (below := hlt) (read := hread) (write := hwrite) (inc := hinc) =>
          rw [assemble.remove_loop, hidx, bind_ok]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hwrite, hinc]
          exact ih
    exact hloop (rows, k) out run

/-- What a run of `assemble::remove` answers. -/
inductive RemoveRun (rows : Slice assemble.Run) (len i count : Usize) :
    (Usize × Slice assemble.Run) → Prop
  | zero (isZero : count = 0#usize) :
      RemoveRun rows len i count (len, rows)
  | shifted {rows1 : Slice assemble.Run} {len1 : Usize}
      (nonZero : count ≠ 0#usize)
      (shift : RemoveShiftRun len count rows i rows1)
      (sub : len - count = ok len1) :
      RemoveRun rows len i count (len1, rows1)

/-- `assemble::remove` answers `out` exactly when `RemoveRun` says so. -/
theorem remove_effect (rows : Slice assemble.Run) (len i count : Usize)
    (out : Usize × Slice assemble.Run) :
    assemble.remove rows len i count = ok out ↔ RemoveRun rows len i count out := by
  unfold assemble.remove
  constructor
  · intro h
    by_cases h0 : count = 0#usize
    · simp only [h0, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .zero h0
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨rows1, hshift, h1⟩ := Library.bind_ok_inv h
      obtain ⟨len1, hsub, hok⟩ := Library.bind_ok_inv h1
      cases Library.ok_inj hok
      exact .shifted h0 ((remove_loop_iff len count rows i rows1).mp hshift) hsub
  · intro run
    match run with
    | .zero (isZero := h0) =>
      simp only [h0, ↓reduceIte]
    | .shifted (nonZero := hnz) (shift := hshift) (sub := hsub) =>
      simp only [hnz, ↓reduceIte]
      rw [(remove_loop_iff len count rows i _).mpr hshift, bind_ok, hsub, bind_ok]

end TcpEffect

module

public import FictionetLayerTcp.Groups.assemble_insert_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
import all FictionetLayerTcp.Groups.assemble_insert_loop

@[expose] public section

/-! # `assemble::insert`, the one place proofs read it

`insert` places a new run `(start, end)` at index `i` in `rows[0..len]`: if
the table is already at capacity (`len ≥ rows.len`), it leaves `rows`
unchanged and answers `((none, len), rows)`; otherwise it shifts `rows[i..len]`
right by one slot, writes the new run at `i`, and answers
`((some i, len + 1), rows')`.

`insert_effect` states a run as `InsertRun`, with its right-shift loop stated
as `InsertShiftRun` (`Loop.LoopWhile`). This is the only file that unfolds
`assemble.insert` or names `assemble.insert_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One backward shift round of `assemble::insert`: copy `rows[j - 1]` to `rows[j]`. -/
inductive InsertShiftStep (i : Usize) :
    (Slice assemble.Run × Usize) → (Slice assemble.Run × Usize) → Prop
  | mk {rows rows1 : Slice assemble.Run} {j j1 : Usize} {r : assemble.Run}
      (above : j > i)
      (dec : j - 1#usize = ok j1)
      (read : Slice.index_usize rows j1 = ok r)
      (write : Slice.update rows j r = ok rows1) :
      InsertShiftStep i (rows, j) (rows1, j1)

/-- Termination of `assemble::insert`'s shift loop: `j` has reached `i`. -/
inductive InsertShiftDone (i : Usize) :
    (Slice assemble.Run × Usize) → Slice assemble.Run → Prop
  | mk {rows : Slice assemble.Run} {j : Usize}
      (atBound : ¬ (j > i)) :
      InsertShiftDone i (rows, j) rows

/-- A run of `assemble::insert`'s shift loop from `(rows, j)` to `out`. -/
abbrev InsertShiftRun (i : Usize) (rows : Slice assemble.Run) (j : Usize)
    (out : Slice assemble.Run) : Prop :=
  Loop.LoopWhile (InsertShiftStep i) (InsertShiftDone i) (rows, j) out

private theorem insert_loop_iff (i : Usize) (rows : Slice assemble.Run) (j : Usize)
    (out : Slice assemble.Run) :
    assemble.insert_loop rows i j = ok out ↔ InsertShiftRun i rows j out := by
  constructor
  · revert rows j out
    apply assemble.insert_loop.fixpoint_induct i
      (motive := fun f => ∀ rows j out, f rows j = ok out → InsertShiftRun i rows j out)
    · exact Loop.answers_admissible2 (fun rows j out => InsertShiftRun i rows j out)
    · intro f ih rows j out h
      dsimp only at h
      by_cases hgt : j > i
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨j1, hdec, h1⟩ := Library.bind_ok_inv h
        obtain ⟨r, hread, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨rows1, hwrite, hrest⟩ := Library.bind_ok_inv h2
        exact .step (.mk hgt hdec hread hwrite) (ih rows1 j1 out hrest)
      · simp only [hgt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.mk hgt)
  · intro run
    have hloop : ∀ (p : Slice assemble.Run × Usize) (out : Slice assemble.Run),
        Loop.LoopWhile (InsertShiftStep i) (InsertShiftDone i) p out →
        assemble.insert_loop p.1 i p.2 = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .mk (atBound := hat) =>
          rw [assemble.insert_loop]
          simp only [hat, ↓reduceIte]
      | step next _ ih =>
        match next with
        | .mk (above := hgt) (dec := hdec) (read := hread) (write := hwrite) =>
          rw [assemble.insert_loop]
          simp only [hgt, ↓reduceIte, hdec, bind_ok, hread, hwrite]
          exact ih
    exact hloop (rows, j) out run

/-- What a run of `assemble::insert` answers. -/
inductive InsertRun (rows : Slice assemble.Run) (len i : Usize) (start stop : U64) :
    ((Option Usize × Usize) × Slice assemble.Run) → Prop
  | full (atCap : len ≥ Slice.len rows) :
      InsertRun rows len i start stop ((none, len), rows)
  | placed {rows1 rows2 : Slice assemble.Run} {len1 : Usize}
      (room : ¬ (len ≥ Slice.len rows))
      (shift : InsertShiftRun i rows len rows1)
      (write : Slice.update rows1 i ({ start, «end» := stop } : assemble.Run) = ok rows2)
      (inc : len + 1#usize = ok len1) :
      InsertRun rows len i start stop ((some i, len1), rows2)

/-- `assemble::insert` answers `out` exactly when `InsertRun` says so. -/
theorem insert_effect (rows : Slice assemble.Run) (len i : Usize) (start stop : U64)
    (out : (Option Usize × Usize) × Slice assemble.Run) :
    assemble.insert rows len i start stop = ok out ↔ InsertRun rows len i start stop out := by
  unfold assemble.insert
  constructor
  · intro h
    by_cases hfull : len ≥ Slice.len rows
    · simp only [hfull, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .full hfull
    · simp only [hfull, ↓reduceIte] at h
      obtain ⟨rows1, hshift, h1⟩ := Library.bind_ok_inv h
      obtain ⟨rows2, hwrite, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨len1, hinc, hok⟩ := Library.bind_ok_inv h2
      cases Library.ok_inj hok
      exact .placed hfull ((insert_loop_iff i rows len rows1).mp hshift) hwrite hinc
  · intro run
    match run with
    | .full (atCap := hfull) =>
      simp only [hfull, ↓reduceIte]
    | .placed (room := hroom) (shift := hshift) (write := hwrite) (inc := hinc) =>
      simp only [hroom, ↓reduceIte]
      rw [(insert_loop_iff i rows len _).mpr hshift, bind_ok, hwrite, bind_ok, hinc, bind_ok]

end TcpEffect

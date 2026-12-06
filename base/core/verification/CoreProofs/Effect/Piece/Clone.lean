module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Piece::clone`, the one place proofs read it

`Piece::clone` clones the buffer handle and copies the start and the end.

`clone_effect` states a run as `CloneRun`. It is the only proof that unfolds
`piece.Piece.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

/-- A run of `Piece::clone`. -/
inductive CloneRun (cl : core.clone.Clone B) (p : piece.Piece B) : piece.Piece B → Prop
  | cloned {bytes : B} (clone : cl.clone p.bytes = ok bytes) :
      CloneRun cl p (piece.Piece.mk bytes p.start p.end)

theorem clone_to_run {cl : core.clone.Clone B} {p r : piece.Piece B}
    (h : piece.Piece.Insts.CoreCloneClone.clone cl p = ok r) : CloneRun cl p r := by
  unfold piece.Piece.Insts.CoreCloneClone.clone at h
  obtain ⟨bytes, hcl, h⟩ := Library.bind_ok_inv h
  simp only [lift, core.clone.impls.CloneUsize.clone, bind_ok, ok.injEq] at h
  subst h
  exact .cloned hcl

theorem clone_of_run {cl : core.clone.Clone B} {p r : piece.Piece B} (run : CloneRun cl p r) :
    piece.Piece.Insts.CoreCloneClone.clone cl p = ok r := by
  cases run with
  | cloned clone =>
    unfold piece.Piece.Insts.CoreCloneClone.clone
    simp only [clone, lift, core.clone.impls.CloneUsize.clone, bind_ok]

theorem clone_effect (cl : core.clone.Clone B) (p r : piece.Piece B) :
    piece.Piece.Insts.CoreCloneClone.clone cl p = ok r ↔ CloneRun cl p r :=
  ⟨clone_to_run, clone_of_run⟩

end CoreEffect.Piece

module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Octets::clone`, the one place proofs read it

`Octets::clone` clones a range's piece (`Piece::clone`) and a short value
(`Short::clone`).

`clone_effect` states a run as `CloneRun`. It is the only proof that unfolds
`byte_stream.octets.Octets.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_core byte_stream.octets

set_option autoImplicit false

namespace CoreEffect.Octets

variable {B : Type}

/-- A run of `Octets::clone`: one constructor per variant. -/
inductive CloneRun (cl : core.clone.Clone B) : Octets B → Octets B → Prop
  | range {p p' : piece.Piece B} (clone : piece.Piece.Insts.CoreCloneClone.clone cl p = ok p') :
      CloneRun cl (.Range p) (.Range p')
  | short {s s' : Short} (clone : Short.Insts.CoreCloneClone.clone s = ok s') :
      CloneRun cl (.Short s) (.Short s')

theorem clone_to_run {cl : core.clone.Clone B} {o r : Octets B}
    (h : Octets.Insts.CoreCloneClone.clone cl o = ok r) : CloneRun cl o r := by
  unfold Octets.Insts.CoreCloneClone.clone at h
  cases o with
  | Range p =>
    obtain ⟨p', hp, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .range hp
  | Short s =>
    obtain ⟨s', hs, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .short hs

theorem clone_of_run {cl : core.clone.Clone B} {o r : Octets B} (run : CloneRun cl o r) :
    Octets.Insts.CoreCloneClone.clone cl o = ok r := by
  cases run with
  | range clone =>
    unfold Octets.Insts.CoreCloneClone.clone
    simp only [clone, bind_ok]
  | short clone =>
    unfold Octets.Insts.CoreCloneClone.clone
    simp only [clone, bind_ok]

theorem clone_effect (cl : core.clone.Clone B) (o r : Octets B) :
    Octets.Insts.CoreCloneClone.clone cl o = ok r ↔ CloneRun cl o r :=
  ⟨clone_to_run, clone_of_run⟩

end CoreEffect.Octets

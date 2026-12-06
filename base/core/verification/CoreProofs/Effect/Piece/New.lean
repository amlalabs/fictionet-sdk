module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Piece::new`, the one place proofs read it

`Piece::new` reads the buffer's bytes through `AsRef` and makes a piece of
the whole buffer, from `0` to its length.

`new_effect` states a run as `NewRun`. It is the only proof that unfolds
`piece.Piece.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

/-- A run of `Piece::new`. -/
inductive NewRun (inst : core.convert.AsRef B (Slice U8)) (bytes : B) : piece.Piece B → Prop
  | made {s : Slice U8} (as_ref : inst.as_ref bytes = ok s) :
      NewRun inst bytes (piece.Piece.mk bytes 0#usize (Slice.len s))

theorem new_to_run {inst : core.convert.AsRef B (Slice U8)} {bytes : B} {r : piece.Piece B}
    (h : piece.Piece.new inst bytes = ok r) : NewRun inst bytes r := by
  unfold piece.Piece.new at h
  obtain ⟨s, hs, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact .made hs

theorem new_of_run {inst : core.convert.AsRef B (Slice U8)} {bytes : B} {r : piece.Piece B}
    (run : NewRun inst bytes r) : piece.Piece.new inst bytes = ok r := by
  cases run with
  | made as_ref =>
    unfold piece.Piece.new
    simp only [as_ref, bind_ok]

theorem new_effect (inst : core.convert.AsRef B (Slice U8)) (bytes : B) (r : piece.Piece B) :
    piece.Piece.new inst bytes = ok r ↔ NewRun inst bytes r :=
  ⟨new_to_run, new_of_run⟩

end CoreEffect.Piece

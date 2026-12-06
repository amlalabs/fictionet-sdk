module

public import FictionetCore.Groups.piece_Piece_is_empty

@[expose] public section

/-! # `Piece::is_empty`, the one place proofs read it

`Piece::is_empty` answers whether the start is at or past the end.

`is_empty_eq` states the call. It is the only proof that unfolds
`piece.Piece.is_empty`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

theorem is_empty_eq (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) :
    piece.Piece.is_empty inst p = ok (decide (p.start ≥ p.end)) := by
  unfold piece.Piece.is_empty
  rfl

end CoreEffect.Piece

module

public import FictionetCore.Groups.piece_Piece_impl_start

@[expose] public section

/-! # `Piece::start`, the one place proofs read it

`Piece::start` answers the piece's start.

`start_eq` states the call. It is the only proof that unfolds
`piece.Piece.impl.start`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

theorem start_eq (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) :
    piece.Piece.impl.start inst p = ok p.start := by
  unfold piece.Piece.impl.start
  rfl

end CoreEffect.Piece

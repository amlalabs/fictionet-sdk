module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Piece::skip`, the one place proofs read it

`Piece::skip` moves the start on by `n`, or by the piece's length when that
is less, adding with saturation.

`skip_effect` states a run as `SkipRun`. It is the only proof that unfolds
`piece.Piece.skip`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

/-- A run of `Piece::skip`. -/
inductive SkipRun (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) (n : Usize) :
    piece.Piece B → Prop
  | skipped {len : Usize} (piece_len : piece.Piece.len inst p = ok len) :
      SkipRun inst p n
        { p with start := core.num.Usize.saturating_add p.start (core.cmp.impls.OrdUsize.min n len) }

theorem skip_to_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B} {n : Usize}
    {r : piece.Piece B} (h : piece.Piece.skip inst p n = ok r) : SkipRun inst p n r := by
  unfold piece.Piece.skip at h
  obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok, ok.injEq] at h
  subst h
  exact .skipped hlen

theorem skip_of_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B} {n : Usize}
    {r : piece.Piece B} (run : SkipRun inst p n r) : piece.Piece.skip inst p n = ok r := by
  cases run with
  | skipped piece_len =>
    unfold piece.Piece.skip
    simp only [piece_len, lift, bind_ok]

theorem skip_effect (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) (n : Usize)
    (r : piece.Piece B) : piece.Piece.skip inst p n = ok r ↔ SkipRun inst p n r :=
  ⟨skip_to_run, skip_of_run⟩

end CoreEffect.Piece

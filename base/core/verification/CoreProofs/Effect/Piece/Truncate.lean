module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Piece::truncate`, the one place proofs read it

`Piece::truncate` moves the end to `start + len` (adding with saturation)
when `len` is less than the piece's length, and otherwise leaves the piece
as it is.

`truncate_effect` states a run as `TruncateRun`. It is the only proof that
unfolds `piece.Piece.truncate`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

/-- A run of `Piece::truncate`: shortened, or kept. -/
inductive TruncateRun (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) (len : Usize) :
    piece.Piece B → Prop
  | shortened {cur : Usize} (piece_len : piece.Piece.len inst p = ok cur) (shorter : len < cur) :
      TruncateRun inst p len { p with «end» := core.num.Usize.saturating_add p.start len }
  | kept {cur : Usize} (piece_len : piece.Piece.len inst p = ok cur) (not_shorter : ¬ len < cur) :
      TruncateRun inst p len p

theorem truncate_to_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B} {len : Usize}
    {r : piece.Piece B} (h : piece.Piece.truncate inst p len = ok r) : TruncateRun inst p len r := by
  unfold piece.Piece.truncate at h
  obtain ⟨cur, hlen, h⟩ := Library.bind_ok_inv h
  by_cases hlt : len < cur
  · simp only [hlt, ↓reduceIte, lift, bind_ok, ok.injEq] at h
    subst h
    exact .shortened hlen hlt
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact .kept hlen hlt

theorem truncate_of_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B} {len : Usize}
    {r : piece.Piece B} (run : TruncateRun inst p len r) : piece.Piece.truncate inst p len = ok r := by
  cases run with
  | shortened piece_len shorter =>
    unfold piece.Piece.truncate
    simp only [piece_len, bind_ok, shorter, ↓reduceIte, lift]
  | kept piece_len not_shorter =>
    unfold piece.Piece.truncate
    simp only [piece_len, bind_ok, not_shorter, ↓reduceIte]

theorem truncate_effect (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) (len : Usize)
    (r : piece.Piece B) : piece.Piece.truncate inst p len = ok r ↔ TruncateRun inst p len r :=
  ⟨truncate_to_run, truncate_of_run⟩

end CoreEffect.Piece

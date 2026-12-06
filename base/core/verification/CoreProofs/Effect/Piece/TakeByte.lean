module

public import FictionetCore.Groups.piece_Piece_take_byte
public import Library

@[expose] public section

/-! # `Piece::take_byte`, the one place proofs read it

`Piece::take_byte` answers nothing and the piece as it was when the piece
is empty, when its start is not inside the buffer, or when the start cannot
move on; otherwise it answers the byte at the start and the piece with its
start one further.

`take_byte_effect` states a run as `TakeByteRun`. It is the only proof that
unfolds `piece.Piece.take_byte`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

/-- A run of `Piece::take_byte`: one constructor per outcome. -/
inductive TakeByteRun (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) :
    Option U8 × piece.Piece B → Prop
  | empty (is_empty : piece.Piece.is_empty inst p = ok true) : TakeByteRun inst p (none, p)
  | outside {s : Slice U8} (is_empty : piece.Piece.is_empty inst p = ok false)
      (as_ref : inst.as_ref p.bytes = ok s)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) s p.start = ok none) :
      TakeByteRun inst p (none, p)
  | at_limit {s : Slice U8} {b : U8} (is_empty : piece.Piece.is_empty inst p = ok false)
      (as_ref : inst.as_ref p.bytes = ok s)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) s p.start = ok (some b))
      (next : Usize.checked_add p.start 1#usize = none) :
      TakeByteRun inst p (none, p)
  | taken {s : Slice U8} {b : U8} {start : Usize} (is_empty : piece.Piece.is_empty inst p = ok false)
      (as_ref : inst.as_ref p.bytes = ok s)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) s p.start = ok (some b))
      (next : Usize.checked_add p.start 1#usize = some start) :
      TakeByteRun inst p (some b, { p with start })

theorem take_byte_to_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B}
    {r : Option U8 × piece.Piece B} (h : piece.Piece.take_byte inst p = ok r) :
    TakeByteRun inst p r := by
  unfold piece.Piece.take_byte at h
  obtain ⟨e, he, h⟩ := Library.bind_ok_inv h
  split at h
  · rename_i yes
    subst yes
    cases Library.ok_inj h
    exact .empty he
  · rename_i no
    obtain rfl : e = false := by simpa using no
    obtain ⟨s, hs, h⟩ := Library.bind_ok_inv h
    obtain ⟨o, ho, h⟩ := Library.bind_ok_inv h
    cases o with
    | none =>
      cases Library.ok_inj h
      exact .outside he hs ho
    | some b =>
      obtain ⟨o1, ho1, h⟩ := Library.bind_ok_inv h
      have hnext : Usize.checked_add p.start 1#usize = o1 := Library.ok_inj ho1
      cases o1 with
      | none =>
        cases Library.ok_inj h
        exact .at_limit he hs ho hnext
      | some start =>
        cases Library.ok_inj h
        exact .taken he hs ho hnext

theorem take_byte_of_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B}
    {r : Option U8 × piece.Piece B} (run : TakeByteRun inst p r) :
    piece.Piece.take_byte inst p = ok r := by
  cases run with
  | empty is_empty =>
    unfold piece.Piece.take_byte
    rw [is_empty, bind_ok, ite_eq_left rfl]
  | outside is_empty as_ref get =>
    unfold piece.Piece.take_byte
    rw [is_empty, bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [as_ref, get, bind_ok]
  | at_limit is_empty as_ref get next =>
    unfold piece.Piece.take_byte
    rw [is_empty, bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [as_ref, get, next, lift, bind_ok]
  | taken is_empty as_ref get next =>
    unfold piece.Piece.take_byte
    rw [is_empty, bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [as_ref, get, next, lift, bind_ok]

theorem take_byte_effect (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B)
    (r : Option U8 × piece.Piece B) :
    piece.Piece.take_byte inst p = ok r ↔ TakeByteRun inst p r :=
  ⟨take_byte_to_run, take_byte_of_run⟩

end CoreEffect.Piece

module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Piece::as_ref`, the one place proofs read it

`Piece::as_ref` reads the buffer's bytes through `AsRef` and answers the
part from the start to the end, or an empty slice when that range is not
inside the buffer.

`as_ref_effect` states a run as `AsRefRun`. It is the only proof that
unfolds `piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Piece

variable {B : Type}

/-- A run of `Piece::as_ref`: the range inside the buffer, or outside it. -/
inductive AsRefRun (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) : Slice U8 → Prop
  | inside {s bytes : Slice U8} (as_ref : inst.as_ref p.bytes = ok s)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := p.start, «end» := p.end } = ok (some bytes)) :
      AsRefRun inst p bytes
  | outside {s : Slice U8} (as_ref : inst.as_ref p.bytes = ok s)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := p.start, «end» := p.end } = ok none) :
      AsRefRun inst p (Array.to_slice (Std.Array.empty U8))

theorem as_ref_to_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B} {r : Slice U8}
    (h : piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref inst p = ok r) : AsRefRun inst p r := by
  unfold piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref at h
  obtain ⟨s, has_ref, h⟩ := Library.bind_ok_inv h
  obtain ⟨o, hget, h⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    cases Library.ok_inj h
    exact .outside has_ref hget
  | some bytes =>
    cases Library.ok_inj h
    exact .inside has_ref hget

theorem as_ref_of_run {inst : core.convert.AsRef B (Slice U8)} {p : piece.Piece B} {r : Slice U8}
    (run : AsRefRun inst p r) : piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref inst p = ok r := by
  cases run with
  | inside as_ref get =>
    unfold piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
    simp only [as_ref, get, bind_ok]
  | outside as_ref get =>
    unfold piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
    simp only [as_ref, get, bind_ok]

theorem as_ref_effect (inst : core.convert.AsRef B (Slice U8)) (p : piece.Piece B) (r : Slice U8) :
    piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref inst p = ok r ↔ AsRefRun inst p r :=
  ⟨as_ref_to_run, as_ref_of_run⟩

end CoreEffect.Piece

module

public import FictionetCore.Groups.piece_Piece

@[expose] public section

/-! # `Octets::bytes`, the one place proofs read it

`Octets::bytes` reads a range through `Piece::as_ref` and a short value
through `Short::bytes`.

`bytes_effect` states a run as `BytesRun`. It is the only proof that unfolds
`byte_stream.octets.Octets.bytes`. -/

open Aeneas Aeneas.Std Result
open fictionet_core byte_stream.octets

set_option autoImplicit false

namespace CoreEffect.Octets

variable {B : Type}

/-- A run of `Octets::bytes`: one constructor per variant. -/
inductive BytesRun (inst : core.convert.AsRef B (Slice U8)) : Octets B → Slice U8 → Prop
  | range {whole : piece.Piece B} {s : Slice U8}
      (as_ref : piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref inst whole = ok s) :
      BytesRun inst (.Range whole) s
  | short {sh : Short} {s : Slice U8} (bytes : Short.bytes sh = ok s) :
      BytesRun inst (.Short sh) s

theorem bytes_to_run {inst : core.convert.AsRef B (Slice U8)} {o : Octets B} {s : Slice U8}
    (h : Octets.bytes inst o = ok s) : BytesRun inst o s := by
  unfold Octets.bytes at h
  cases o with
  | Range whole => exact .range h
  | Short sh => exact .short h

theorem bytes_of_run {inst : core.convert.AsRef B (Slice U8)} {o : Octets B} {s : Slice U8}
    (run : BytesRun inst o s) : Octets.bytes inst o = ok s := by
  cases run with
  | range as_ref =>
    unfold Octets.bytes
    exact as_ref
  | short bytes =>
    unfold Octets.bytes
    exact bytes

theorem bytes_effect (inst : core.convert.AsRef B (Slice U8)) (o : Octets B) (s : Slice U8) :
    Octets.bytes inst o = ok s ↔ BytesRun inst o s :=
  ⟨bytes_to_run, bytes_of_run⟩

end CoreEffect.Octets

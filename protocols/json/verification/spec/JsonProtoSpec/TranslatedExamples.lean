module

import all JsonProtoSpec.Literal

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private def nullToken : Slice U8 :=
  Slice.from [110#u8, 117#u8, 108#u8, 108#u8] (by simp; scalar_tac)

private def shortToken : Slice U8 :=
  Slice.from [110#u8, 117#u8, 108#u8] (by simp; scalar_tac)

example : parse.literal nullToken 0#usize nullToken = ok (.Ok 4#usize) := by
  have present : LiteralAt nullToken nullToken 0 := by
    refine ⟨by simp, ?_⟩
    intro k _ _
    simp
  have checked := literal_spec nullToken nullToken 0#usize (by scalar_tac)
  cases result : parse.literal nullToken 0#usize nullToken with
  | ret outcome =>
    simp only [result, WP.spec_ok] at checked
    cases outcome with
    | Ok ending =>
      have endingVal : ending.val = 4 := by simpa [nullToken] using checked.1
      rw [show ending = 4#usize from UScalar.eq_of_val_eq endingVal]
    | Err _ => exact (checked.2 present).elim
  | vis e k => simp [result] at checked
  | div => simp [result] at checked

example : parse.literal shortToken 0#usize nullToken = ok (.Err Error.Syntax) := by
  have absent : ¬ LiteralAt shortToken nullToken 0 := by
    intro present
    have room := present.1
    simp [shortToken, nullToken] at room
  have checked := literal_spec shortToken nullToken 0#usize (by scalar_tac)
  cases result : parse.literal shortToken 0#usize nullToken with
  | ret outcome =>
    simp only [result, WP.spec_ok] at checked
    cases outcome with
    | Ok _ => exact (absent checked.2).elim
    | Err error => rw [show error = .Syntax from checked.1]
  | vis e k => simp [result] at checked
  | div => simp [result] at checked

end JsonProtoSpec.Runtime

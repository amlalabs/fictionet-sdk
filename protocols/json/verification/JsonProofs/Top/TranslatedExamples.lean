module

import all JsonProofs.Lemmas.Literal
import all JsonProofs.Lemmas.StringScan
import all JsonProofs.Lemmas.StringChunkReadiness
import JsonProofs.Lemmas.CanonicalScalarRoot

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

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private def escapedNewline : Slice U8 :=
  Slice.from [34#u8, 92#u8, 110#u8, 34#u8] (by simp; scalar_tac)

/-- The public canonical decoder returns one string row for a complete
short-escape token and gives it the independently read newline value. -/
example : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize escapedNewline ⟨4#usize, 0#usize, 0#usize, 1#usize⟩ = ok (.Ok document) ∧
    document.index.len.val = 1 ∧ Runtime.IndexedValue escapedNewline document.index 0#usize (.string ['\n']) := by
  exact Runtime.decode_canonical_string_root (input := escapedNewline)
    (fuel := 3) (source := "\\n\"".toList)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [Rfc.InteroperableScalar]) (by decide +kernel) (by decide +kernel)

private def mixedString : Slice U8 :=
  Slice.from [34#u8, 195#u8, 169#u8, 92#u8, 110#u8, 92#u8, 117#u8, 48#u8, 48#u8, 52#u8, 49#u8,
    92#u8, 117#u8, 68#u8, 56#u8, 51#u8, 68#u8, 92#u8, 117#u8, 68#u8, 69#u8, 48#u8, 48#u8,
    34#u8, 44#u8] (by simp; scalar_tac)

private def mixedSource : List Char := "é\\n\\u0041\\uD83D\\uDE00\",".toList

private def mixedMeaning : List Char := ['é', '\n', 'A', '😀']

private def mixedLimits : fictionet_proto_json.Limits := ⟨25#usize, 1#usize, 1#usize, 8#usize⟩

/-- The translated general parser decodes literal UTF-8, a short escape, a
BMP escape, and a surrogate pair in one string, leaving the comma unread. -/
example : ∃ ending first,
    parse.string mixedString 0#usize mixedLimits .Alternate = ok (.Ok ending) ∧
    NameScalars mixedString first mixedMeaning ∧
    (mixedString.val.drop ending.val).map (fun byte => UInt8.ofNat byte.val) = [44] := by
  have ready := parse_string_ready (canonical := false) (fuel := 24) (source := mixedSource)
    (chars := mixedMeaning) (rest := [',']) (input := mixedString) (start := 0#usize) (limits := mixedLimits)
    (extra := []) (by decide +kernel)
    (by simp [mixedMeaning]; unfold Rfc.InteroperableScalar; decide +kernel) (by decide +kernel)
    (by decide +kernel)
  obtain ⟨ending, first, parsed, _, meaning, remaining⟩ := ready
  exact ⟨ending, first, parsed, meaning, remaining⟩

private theorem advances (position next : Usize) (index : next.val = position.val + 1)
    (room : position.val + (1#usize).val ≤ Usize.max) : position + 1#usize = ok next := by
  have checked := Usize.add_spec (x := position) (y := 1#usize) room
  cases result : position + 1#usize with
  | ret ending =>
    rw [result, WP.spec_ok] at checked
    have same : ending = next := UScalar.eq_of_val_eq (checked.trans index.symm)
    rw [same]
  | vis _ _ => simp [result] at checked
  | div => simp [result] at checked

/-- The translated scanner accepts the short escape as one decoded UTF-8
byte with the canonical spelling. -/
example : lex.scan_string escapedNewline 0#usize 1#usize = ok (.Ok (4#usize, .Canonical)) := by
  apply (scan_string_iff ..).mpr
  refine ⟨1#usize, [10#u32], 1, ?_, ?_, ?_, by decide⟩
  · rw [lexerByteInBounds _ _ (by simp [escapedNewline])]
    rfl
  · exact advances 0#usize 1#usize rfl (by scalar_tac)
  · have head : lex.byte escapedNewline 1#usize = ok (.Ok 92#u8) := by
      rw [lexerByteInBounds _ _ (by simp [escapedNewline])]
      rfl
    have escape : lex.byte escapedNewline 2#usize = ok (.Ok 110#u8) := by
      rw [lexerByteInBounds _ _ (by simp [escapedNewline])]
      rfl
    have closing : lex.byte escapedNewline 3#usize = ok (.Ok 34#u8) := by
      rw [lexerByteInBounds _ _ (by simp [escapedNewline])]
      rfl
    have afterSlash := advances 1#usize 2#usize rfl (by scalar_tac)
    have afterEscape := advances 2#usize 3#usize rfl (by scalar_tac)
    have decoded : lex.scalar_at escapedNewline 1#usize =
        ok (.Ok (3#usize, 10#u32, .Canonical)) := by
      simp [lex.scalar_at, lex.escape_at, head, afterSlash, escape, afterEscape,
        core.result.Result.Insts.CoreOpsTry.branch]
      rfl
    have width : lex.utf8_width 10#u32 = ok 1#usize := by simp [lex.utf8_width]
    exact .scalar head (by decide) decoded width (.close closing (advances 3#usize 4#usize rfl (by scalar_tac)))

end JsonProtoSpec

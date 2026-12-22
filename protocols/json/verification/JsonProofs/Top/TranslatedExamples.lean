module

import all JsonProofs.Lemmas.Literal
import all JsonProofs.Lemmas.StringScan
import all JsonProofs.Lemmas.StringChunkReadiness
import JsonProofs.Lemmas.CanonicalScalarRoot
public import FictionetProtoJson.Groups.Document
public import FictionetProtoJson.Groups.Error
public import FictionetProtoJson.Groups.Limits
public import FictionetProtoJson.Groups.decode_canonical
public import FictionetProtoJson.Groups.lex_byte
public import FictionetProtoJson.Groups.lex_scalar_at
public import FictionetProtoJson.Groups.lex_scan_string_loop
public import FictionetProtoJson.Groups.lex_utf8_width
public import FictionetProtoJson.Groups.parse_literal_loop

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
    decode_canonical 1#usize escapedNewline (fictionet_proto_json.Limits.mk 4#usize 0#usize 0#usize 1#usize) = ok (.Ok document) ∧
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

private def mixedLimits : fictionet_proto_json.Limits :=
  fictionet_proto_json.Limits.mk 25#usize 1#usize 1#usize 8#usize

/-- The translated general parser decodes literal UTF-8, a short escape, a
BMP escape, and a surrogate pair in one string, leaving the comma unread. -/
example : ∃ ending first,
    ParseStringReady false mixedString 0#usize mixedLimits mixedMeaning [','] [] ending first := by
  exact parse_string_ready (canonical := false) (fuel := 24) (source := mixedSource)
    (chars := mixedMeaning) (rest := [',']) (input := mixedString) (start := 0#usize) (limits := mixedLimits)
    (extra := []) (by decide +kernel)
    (by simp [mixedMeaning]; unfold Rfc.InteroperableScalar; decide +kernel) (by decide +kernel)
    (by decide +kernel)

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
  refine ⟨{
    first := 1#usize
    scalars := [10#u32]
    size := 1
    opening := by
      rw [lexerByteInBounds _ _ (by simp [escapedNewline])]
      rfl
    advance := advances 0#usize 1#usize rfl (by scalar_tac)
    body := ?_
    fits := by decide
  }⟩
  have head : lex.byte escapedNewline 1#usize = ok (.Ok 92#u8) := by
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
    rw [scalar_at_escape escapedNewline 1#usize 2#usize head afterSlash]
    exact escape_at_short escapedNewline 2#usize 3#usize 110#u8 10#u32 .Canonical escape afterEscape
      (by simp [ShortEscapeByte])
  have width : lex.utf8_width 10#u32 = ok 1#usize := lexer_utf8_width_ascii 10#u32 (by decide)
  exact .scalar head (by decide) decoded width (.close closing (advances 3#usize 4#usize rfl (by scalar_tac)))

end JsonProtoSpec

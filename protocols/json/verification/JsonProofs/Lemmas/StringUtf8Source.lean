module

public import JsonProofs.Lemmas.StringUtf8Literal

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Witness for a non-escape literal scalar consumed by `lex.scalar_at`. -/
structure RawScalarSource (input : Slice U8) (start next : Usize) (code : U32) (spelling : Spelling) : Prop where
  lower : 32 ≤ code.val
  not_quote : code.val ≠ 34
  not_slash : code.val ≠ 92
  canonical : spelling = .Canonical
  advance : next.val = start.val + (Runtime.utf8Bytes code.val).length
  wire : ∃ rest, input.val.drop start.val = Runtime.utf8Bytes code.val ++ rest
  no_escape : ∀ byte ∈ Runtime.utf8Bytes code.val, byte ≠ 92#u8

private theorem octet_not_escape (value : Nat) (bound : value < 256) (other : value ≠ 92) :
    Runtime.octet value ≠ 92#u8 := by
  intro same
  apply other
  have exactVal := Runtime.octet_value bound
  rw [same] at exactVal
  exact exactVal.symm

private theorem continuations_no_escape (code count : Nat) :
    ∀ byte ∈ Runtime.continuations code count, byte ≠ 92#u8 := by
  induction count with
  | zero => simp [Runtime.continuations]
  | succ count ih =>
    intro byte member
    rcases List.mem_cons.mp member with same | tail
    · rw [same, Runtime.continuation]
      have bound := Nat.mod_lt (code / 2 ^ (6 * count)) (by decide : 0 < 64)
      exact octet_not_escape _ (by omega) (by omega)
    · exact ih byte tail

private theorem utf8Bytes_no_escape (code : Nat) (upper : code < 0x110000) (other : code ≠ 92) :
    ∀ byte ∈ Runtime.utf8Bytes code, byte ≠ 92#u8 := by
  unfold Runtime.utf8Bytes
  split
  · rename_i ascii
    intro byte member
    have same : byte = Runtime.octet code := by simpa using member
    exact same.symm ▸ octet_not_escape _ (by omega) other
  · split
    · rename_i two
      intro byte member
      rcases List.mem_cons.mp member with same | tail
      · rw [same]
        exact octet_not_escape _ (by omega) (by omega)
      · exact continuations_no_escape code 1 byte tail
    · split
      · rename_i three
        intro byte member
        rcases List.mem_cons.mp member with same | tail
        · rw [same]
          exact octet_not_escape _ (by omega) (by omega)
        · exact continuations_no_escape code 2 byte tail
      · intro byte member
        rcases List.mem_cons.mp member with same | tail
        · rw [same]
          exact octet_not_escape _ (by omega) (by omega)
        · exact continuations_no_escape code 3 byte tail

/-- A successful literal scalar read consumes exactly that scalar's UTF-8
encoding. The raw byte span has neither an escape introducer nor a quote
character as its decoded scalar. -/
theorem scalar_at_raw_source
    (successful : lex.scalar_at input start = ok (.Ok (next, code, spelling)))
    (read : lex.byte input start = ok (.Ok lead)) (notEscape : lead ≠ 92#u8) :
    RawScalarSource input start next code spelling := by
  have inside : start.val < input.length := by
    by_contra! outside
    rw [lexerByteOutOfBounds input start outside] at read
    cases ok_injective read
  have asRead : input.val[start.val] = lead :=
    core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input start inside).symm.trans read))
  have upper : code.val < 0x110000 := by
    have checked := scalar_at_progress input start
    rw [successful, WP.spec_ok] at checked
    obtain ⟨checked⟩ := checked
    have valid : Char.isValidCharNat code.val := checked.interoperable.1
    rcases valid with small | ⟨_, large⟩ <;> omega
  by_cases ascii : lead.val ≤ 127
  · have okAscii := scalar_at_ascii_of_ok input start next lead code spelling
      successful read inside ascii notEscape
    have raw : Runtime.utf8Bytes code.val = [lead] := by
      rw [Runtime.utf8Bytes, okAscii.code_val, ite_eq_left ascii]
      congr 1
      exact UScalar.eq_of_val_eq (Runtime.octet_value (by omega))
    exact
      { lower := okAscii.lower
        not_quote := okAscii.not_quote
        not_slash := okAscii.not_slash
        canonical := okAscii.canonical
        advance := by rw [raw]; exact okAscii.next_val
        wire := ⟨input.val.drop (start.val + 1), by
          rw [raw, List.drop_eq_getElem_cons inside, asRead]; rfl⟩
        no_escape := utf8Bytes_no_escape code.val upper okAscii.not_slash }
  · have source : input.val.drop start.val = lead :: input.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, asRead]
    have computed := scalar_at_leading input start lead _ source (Nat.lt_of_not_ge ascii)
    have checked := utf8_at_source input start lead inside asRead
    rw [← computed, successful, WP.spec_ok] at checked
    have large : 128 ≤ code.val := checked.lower
    exact
      { lower := by omega
        not_quote := by omega
        not_slash := by omega
        canonical := checked.canonical
        advance := checked.advance
        wire := checked.wire
        no_escape := utf8Bytes_no_escape code.val upper (by omega) }

/-- The same literal span decodes to that scalar in Lean's UTF-8 decoder. -/
theorem scalar_at_raw_decodes
    (successful : lex.scalar_at input start = ok (.Ok (next, code, spelling)))
    (read : lex.byte input start = ok (.Ok lead)) (notEscape : lead ≠ 92#u8) :
    ∃ scalar : Char, scalar.toNat = code.val ∧ next.val = start.val + scalar.utf8Size ∧
      ((input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val)).toByteArray.utf8DecodeChar? 0 =
        some scalar := by
  have raw := scalar_at_raw_source successful read notEscape
  obtain ⟨rest, wire⟩ := raw.wire
  have checked := scalar_at_progress input start
  rw [successful, WP.spec_ok] at checked
  obtain ⟨checked⟩ := checked
  have valid : InteroperableCode code := checked.interoperable
  let scalar := codeCharacter code valid
  have scalarVal : scalar.toNat = code.val := codeCharacter_toNat code valid
  have encoding : (Runtime.utf8Bytes code.val).map (fun byte => UInt8.ofNat byte.val) =
      String.utf8EncodeChar scalar := by
    rw [← scalarVal, Runtime.utf8Bytes_agrees]
  have width := congrArg List.length encoding
  simp only [List.length_map, String.length_utf8EncodeChar] at width
  refine ⟨scalar, scalarVal, by have := raw.advance; omega, ?_⟩
  rw [wire, List.map_append, encoding, List.toByteArray_append]
  exact ByteArray.utf8DecodeChar?_utf8EncodeChar_append

end JsonProtoSpec

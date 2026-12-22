module

public import FictionetProtoJson.Groups.encode_short_escape
public import JsonProofs.Record.Encode.Utf8Bytes
public import JsonProofs.Effect.Encode.Writer
public import JsonProofs.Effect.Encode.Utf8
public import FictionetProtoJson.Groups.encode_escaped
public import FictionetProtoJson.Groups.encode_open
public import FictionetProtoJson.Groups.encode_string_loop
import all FictionetProtoJson.Groups.encode_escaped
import all FictionetProtoJson.Groups.encode_short_escape
import all FictionetProtoJson.Groups.encode_string_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

theorem short_escape_emission (byte : U8) : Emits (encode.short_escape byte) [92#u8, byte] := by
  intro writer limit room
  simp only [List.length_cons, List.length_nil] at limit room
  obtain ⟨slash, wroteSlash, slashBytes⟩ := put_emission writer 92#u8 (by omega) (by omega)
  have ⟨position, length, maximum, _⟩ := slashBytes
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
  obtain ⟨next, wrote, bytes⟩ := put_emission slash byte (by rw [maximum]; omega) (by omega)
  refine ⟨next, ?_, slashBytes.append bytes⟩
  simp [encode.short_escape, wroteSlash, wrote, core.result.Result.Insts.CoreOpsTry.branch,
    writerRestore]
  rfl

/-- The canonical two-octet escapes for the JSON controls, quote, and backslash. -/
theorem escaped_short_emission (scalar : U32) (byte : U8)
    (short : (scalar, byte) ∈ [(8#u32, 98#u8), (9#u32, 116#u8), (10#u32, 110#u8),
      (12#u32, 102#u8), (13#u32, 114#u8), (34#u32, 34#u8), (92#u32, 92#u8)]) :
    Emits (encode.escaped scalar) [92#u8, byte] := by
  intro writer limit room
  obtain ⟨next, wrote, bytes⟩ := short_escape_emission byte writer limit room
  refine ⟨next, ?_, bytes⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at short
  rcases short with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [encode.escaped, wrote, writerRestore] <;> rfl

/-- Canonical encoding of any bounded Unicode scalar by `encode.escaped`. -/
theorem escaped_emission (scalar : U32) (bound : scalar.val < 0x110000) :
    Emits (encode.escaped scalar) (escapedBytes scalar.val) := by
  by_cases short : ∃ byte, (scalar, byte) ∈ [(8#u32, 98#u8), (9#u32, 116#u8),
      (10#u32, 110#u8), (12#u32, 102#u8), (13#u32, 114#u8), (34#u32, 34#u8), (92#u32, 92#u8)]
  · obtain ⟨byte, member⟩ := short
    have emitted := escaped_short_emission scalar byte member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact emitted
  have not8 : scalar ≠ 8#u32 := fun h => short ⟨98#u8, by simp [h]⟩
  have not9 : scalar ≠ 9#u32 := fun h => short ⟨116#u8, by simp [h]⟩
  have not10 : scalar ≠ 10#u32 := fun h => short ⟨110#u8, by simp [h]⟩
  have not12 : scalar ≠ 12#u32 := fun h => short ⟨102#u8, by simp [h]⟩
  have not13 : scalar ≠ 13#u32 := fun h => short ⟨114#u8, by simp [h]⟩
  have not34 : scalar ≠ 34#u32 := fun h => short ⟨34#u8, by simp [h]⟩
  have not92 : scalar ≠ 92#u32 := fun h => short ⟨92#u8, by simp [h]⟩
  have ordinary : shortEscapeByte scalar.val = none := by
    unfold shortEscapeByte
    split <;> try rfl
    all_goals exfalso
    all_goals first
      | exact not8 (UScalar.eq_of_val_eq (by assumption))
      | exact not9 (UScalar.eq_of_val_eq (by assumption))
      | exact not10 (UScalar.eq_of_val_eq (by assumption))
      | exact not12 (UScalar.eq_of_val_eq (by assumption))
      | exact not13 (UScalar.eq_of_val_eq (by assumption))
      | exact not34 (UScalar.eq_of_val_eq (by assumption))
      | exact not92 (UScalar.eq_of_val_eq (by assumption))
  intro writer limit room
  have nonnegative : 0#u32 ≤ scalar := by scalar_tac
  rw [encode.escaped, ite_eq_left nonnegative] <;> try assumption
  by_cases small : scalar.val < 32
  · have atMost : scalar ≤ 31#u32 := by scalar_tac
    rw [ite_eq_left atMost]
    simp only [escapedBytes, ordinary, small, ite_true] at limit room ⊢
    obtain ⟨next, call, bytes⟩ := control_escape_emission scalar small writer limit room
    exact ⟨next, by simp [call, writerRestore]; rfl, bytes⟩
  · have notControl : ¬ scalar ≤ 31#u32 := by scalar_tac
    rw [ite_eq_right notControl]
    simp only [escapedBytes, ordinary, small, ite_false] at limit room ⊢
    obtain ⟨next, call, bytes⟩ := utf8_emission scalar bound writer limit room
    exact ⟨next, by simp [call, writerRestore]; rfl, bytes⟩

/-- Byte traversal within a quoted span. Raw octets retain their spelling.
Escape sequences advance by the scalar decoder's consumed length and emit
that scalar's canonical spelling. -/
inductive StringEmissionBody (input : Slice U8) (escaping : U32 → List U8) (endQuote : Usize) :
    Usize → List U8 → Prop
  | endQuote : StringEmissionBody input escaping endQuote endQuote [34#u8]
  | raw {position next byte tail} (beforeQuote : position.val < endQuote.val)
      (read : Slice.index_usize input position = ok byte) (plain : byte ≠ 92#u8)
      (advance : position + 1#usize = ok next)
      (rest : StringEmissionBody input escaping endQuote next tail) :
      StringEmissionBody input escaping endQuote position (byte :: tail)
  | escaped {position next scalar tail} (beforeQuote : position.val < endQuote.val)
      (read : Slice.index_usize input position = ok 92#u8)
      (decode : lex.decode_scalar input position = ok (.Ok (next, scalar)))
      (rest : StringEmissionBody input escaping endQuote next tail) :
      StringEmissionBody input escaping endQuote position (escaping scalar ++ tail)

theorem string_loop_emission (input : Slice U8) (escaping : U32 → List U8)
    (emitScalar : ∀ position next scalar, lex.decode_scalar input position = ok (.Ok (next, scalar)) →
      Emits (encode.escaped scalar) (escaping scalar))
    {position endQuote payload} (body : StringEmissionBody input escaping endQuote position payload)
    (original writer : encode.Writer) (back : encode.Writer → Slice U8)
    (limit : writer.position.val + payload.length ≤ writer.bytes_max.val)
    (room : writer.position.val + payload.length ≤ writer.output.length) :
    ∃ next, encode.string_loop original back input writer position endQuote =
      ok (.Ok (), next, fun replacement => { original with output := back (writerRestore writer replacement) }) ∧
      WriterEmission writer next payload := by
  induction body generalizing writer back with
  | endQuote =>
    obtain ⟨next, wrote, emitted⟩ := put_emission writer 34#u8 (by simpa using limit) (by simpa using room)
    refine ⟨next, ?_, emitted⟩
    rw [encode.string_loop]
    simp [wrote, writerRestore]
  | @raw position next byte tail beforeQuote read plain advance rest ih =>
    have different : position ≠ endQuote := by intro same; subst position; omega
    simp only [List.length_cons] at limit room
    obtain ⟨written, wrote, emitted⟩ := put_emission writer byte (by omega) (by omega)
    have ⟨pos, length, maximum, _⟩ := emitted
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos
    obtain ⟨last, finished, suffix⟩ := ih written (fun w => back (writerRestore writer w))
      (by rw [maximum]; omega) (by omega)
    refine ⟨last, ?_, emitted.append suffix⟩
    rw [encode.string_loop]
    simpa [different, read, plain, wrote, advance, core.result.Result.Insts.CoreOpsTry.branch,
      writerRestore] using finished
  | @escaped position next scalar tail beforeQuote read decode rest ih =>
    have different : position ≠ endQuote := by intro same; subst position; omega
    simp only [List.length_append] at limit room
    obtain ⟨written, wrote, emitted⟩ := emitScalar position next scalar decode writer (by omega) (by omega)
    have ⟨pos, length, maximum, _⟩ := emitted
    obtain ⟨last, finished, suffix⟩ := ih written (fun w => back (writerRestore writer w))
      (by rw [maximum]; omega) (by omega)
    refine ⟨last, ?_, emitted.append suffix⟩
    rw [encode.string_loop]
    simpa [different, read, decode, wrote, core.result.Result.Insts.CoreOpsTry.branch,
      writerRestore] using finished

theorem string_emission (input : Slice U8) (escaping : U32 → List U8) (span : Span)
    (emitScalar : ∀ position next scalar, lex.decode_scalar input position = ok (.Ok (next, scalar)) →
      Emits (encode.escaped scalar) (escaping scalar))
    {position endQuote payload} (start : span.start + 1#usize = ok position)
    (ending : span.end - 1#usize = ok endQuote)
    (body : StringEmissionBody input escaping endQuote position payload) :
    Emits (encode.string input span) (34#u8 :: payload) := by
  intro writer limit room
  simp only [List.length_cons] at limit room
  obtain ⟨quoted, wrote, emitted⟩ := put_emission writer 34#u8 (by omega) (by omega)
  have ⟨pos, length, maximum, _⟩ := emitted
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos
  let back := fun w => (writerRestore writer w).output
  obtain ⟨next, finished, suffix⟩ := string_loop_emission input escaping emitScalar body writer quoted
    back (by rw [maximum]; omega) (by omega)
  refine ⟨next, ?_, emitted.append suffix⟩
  have entered : encode.string input span writer =
      encode.string_loop writer back input quoted position endQuote := by
    simp [encode.string, wrote, core.result.Result.Insts.CoreOpsTry.branch, start, ending, back]
  rw [entered, finished]
  rfl

end JsonProtoSpec.Runtime

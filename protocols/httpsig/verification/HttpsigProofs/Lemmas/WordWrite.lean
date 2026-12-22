module

public import HttpsigProofs.Lemmas.Bare
public import StructuredFields.ParsedValues
public import FictionetProtoHttpsig.Groups.sf_key_start
public import FictionetProtoHttpsig.Groups.sf_key_char
public import FictionetProtoHttpsig.Groups.sf_serialize_emit_key_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_bare
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_key_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_token_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_write_bare

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private abbrev WriteResult :=
  Result (core.result.Result Unit sf.Error × sf.payload.Writer × Slice U8)

private def writeSyntax (writer : sf.payload.Writer) (out : Slice U8) : WriteResult :=
  .ok (.Err .Syntax, writer, out)

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem write_word_tail (writer : sf.payload.Writer) (out bytes : Slice U8)
    (classify : U8 → Result Bool) (valid : Char → Bool) (loop : Usize → WriteResult)
    (agrees : ∀ byte, classify byte = .ok (valid (charOf byte)))
    (step : ∀ index, loop index = (do
      if index < Slice.len bytes then
        let byte ← Slice.index_usize bytes index
        let matched ← classify byte
        if matched then
          let next ← index + 1#usize
          loop next
        else writeSyntax writer out
      else sf.payload.Writer.copy writer out bytes))
    (rest : List U8) (index : Usize) (remaining : bytes.val.drop index.val = rest) :
    loop index =
      if (rest.map charOf).all valid then sf.payload.Writer.copy writer out bytes
      else writeSyntax writer out := by
  induction rest generalizing index with
  | nil =>
    have ended : ¬ index < Slice.len bytes := by
      rw [List.drop_eq_nil_iff] at remaining
      simpa using (show ¬ index.val < bytes.val.length by omega)
    rw [step index]
    simp [ended]
  | cons byte more ih =>
    have bound : index.val < bytes.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at remaining
    have inside : index < Slice.len bytes := by simpa using bound
    have read : Slice.index_usize bytes index = .ok byte := by
      have head := congrArg List.head? remaining
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.head?_cons] at head
      simp [Slice.index_usize, head]
    rw [step index]
    by_cases matched : valid (charOf byte) = true
    · obtain ⟨next, advanced, _, _, tail⟩ := advance_input bytes index byte more remaining
      simp [inside, read, agrees, matched, advanced, ih next tail]
    · simp [inside, read, agrees, matched]

private theorem write_word (writer : sf.payload.Writer) (out bytes : Slice U8)
    (initial : U8 → Result Bool) (start more : Char → Bool) (loop : Usize → WriteResult)
    (first : ∀ byte, initial byte = .ok (start (charOf byte)))
    (rejectEnd : start (charOf 0#u8) = false)
    (tail : ∀ rest, bytes.val.drop (1#usize).val = rest →
      loop 1#usize =
        if (rest.map charOf).all more then sf.payload.Writer.copy writer out bytes
        else writeSyntax writer out) :
    (do
      let byte ← sf.byte bytes 0#usize
      let valid ← initial byte
      if valid then loop 1#usize else writeSyntax writer out) =
    match bytes.val.map charOf with
    | [] => writeSyntax writer out
    | c :: rest => if start c && rest.all more then sf.payload.Writer.copy writer out bytes
      else writeSyntax writer out := by
  have peek := byte_from_drop bytes 0#usize
  cases shape : bytes.val with
  | nil => simp [peek, shape, first, rejectEnd]
  | cons c rest =>
    have body : bytes.val.drop (1#usize).val = rest := by simp [shape]
    cases accepted : start (charOf c) <;> simp [peek, shape, first, accepted, tail rest body]

/-- The translated Key writer rejects every invalid Key before writing.
    On valid Keys it forwards the complete octet sequence to the bounded
    writer. -/
theorem key_writer_refines (writer : sf.payload.Writer) (out key : Slice U8) :
    sf.serialize.emit_key writer out key =
      match StructuredFields.serializeKey (key.val.map charOf) with
      | none => .ok (.Err .Syntax, writer, out)
      | some _ => sf.payload.Writer.copy writer out key := by
  unfold sf.serialize.emit_key
  have checked := write_word writer out key sf.key_start StructuredFields.keyStart StructuredFields.keyChar
    (sf.serialize.emit_key_loop writer out key) (fun byte => (word_classifiers byte).1) (by decide)
    (fun rest eq => write_word_tail writer out key sf.key_char StructuredFields.keyChar
      (sf.serialize.emit_key_loop writer out key) (fun byte => (word_classifiers byte).2.1)
      (fun index => by rw [sf.serialize.emit_key_loop]; rfl) rest 1#usize eq)
  simp only [writeSyntax] at checked
  refine checked.trans ?_
  generalize key.val.map charOf = chars
  cases chars with
  | nil => rfl
  | cons c rest =>
    cases valid : StructuredFields.keyStart c && rest.all StructuredFields.keyChar <;>
      simp [StructuredFields.serializeKey, valid]

/-- The translated Token writer applies exactly the RFC Token grammar.
    On success the bounded writer copies the unchanged Token octets. -/
theorem token_writer_refines (writer : sf.payload.Writer) (out token : Slice U8) :
    sf.serialize.emit_token writer out token =
      match StructuredFields.serializeBare (.token (token.val.map charOf)) with
      | none => .ok (.Err .Syntax, writer, out)
      | some _ => sf.payload.Writer.copy writer out token := by
  unfold sf.serialize.emit_token
  have checked := write_word writer out token sf.token_start StructuredFields.tokenStart StructuredFields.tokenChar
    (sf.serialize.emit_token_loop writer out token) (fun byte => (word_classifiers byte).2.2.1) (by decide)
    (fun rest eq => write_word_tail writer out token sf.token_char StructuredFields.tokenChar
      (sf.serialize.emit_token_loop writer out token) (fun byte => (word_classifiers byte).2.2.2)
      (fun index => by rw [sf.serialize.emit_token_loop]; rfl) rest 1#usize eq)
  simp only [writeSyntax] at checked
  refine checked.trans ?_
  generalize token.val.map charOf = chars
  cases chars with
  | nil => rfl
  | cons c rest =>
    cases valid : StructuredFields.tokenStart c && rest.all StructuredFields.tokenChar <;>
      simp [StructuredFields.serializeBare, valid]

theorem token_canonical (value wire : List Char)
    (encoded : StructuredFields.serializeBare (.token value) = some wire) : value = wire := by
  cases value with
  | nil => simp [StructuredFields.serializeBare] at encoded
  | cons c rest =>
    simp only [StructuredFields.serializeBare] at encoded
    split at encoded
    · exact Option.some.inj encoded
    · contradiction

/-- With space for the Token, the public translated writer emits the RFC
    octets. Reading the written prefix returns the same Token and consumes
    the entire prefix. -/
theorem token_roundTrip (input out : Slice U8) (span : sf.Span) (value : List Char)
    (represented : BareRepresents input (.Token span) (.token value))
    (valid : StructuredFields.serializeBare (.token value) = some value)
    (room : value.length ≤ out.val.length) :
    ∃ (written : Usize) (encoded wire : Slice U8) (read : sf.Bare) (next : sf.Reader),
      sf.serialize.write_bare input (.Token span) out = .ok (.Ok written, encoded) ∧
      written.val = value.length ∧ encoded.val.length = out.val.length ∧
      wire.val = encoded.val.take written.val ∧ wire.val.map charOf = value ∧
      sf.Reader.bare ⟨0#usize, 0#usize⟩ wire = .ok (.Ok read, next) ∧
      next.at.val = written.val ∧ next.used = 0#usize ∧ BareRepresents wire read (.token value) := by
  obtain ⟨start, finish, valueEq⟩ := represented
  have selected := span_bounds span input
  rw [ite_eq_left ⟨start, finish⟩] at selected
  obtain ⟨wire, readSpan, slice, _⟩ := selected
  have chars : wire.val.map charOf = value := (congrArg (List.map charOf) slice).trans valueEq
  have size := congrArg List.length chars
  simp only [List.length_map] at size
  have emit := token_writer_refines ⟨0#usize⟩ out wire
  rw [chars, valid] at emit
  have copied := copy_capacity ⟨0#usize⟩ out wire (by simp)
  have space : (0#usize).val + wire.val.length ≤ out.val.length := by simp [size, room]
  rw [ite_eq_left space] at copied
  obtain ⟨stop, encoded, copy, stopAt, _, sameSize, copies⟩ := copied
  change stop.at.val = 0 + wire.val.length at stopAt
  have written : stop.at.val = wire.val.length := by omega
  have prefixWritten : wire.val = encoded.val.take stop.at.val := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < wire.val.length
    · rw [List.getElem?_take_of_lt (show i < stop.at.val by omega), copies]
      simp [inside]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
      simp only [List.length_take]
      omega
  have rfcBare : StructuredFields.bare (wire.val.map charOf) = some (.token value, []) := by
    rw [chars]
    simpa only [List.append_nil] using StructuredFields.token_prefix_roundTrip value value [] valid trivial
  obtain ⟨result, next, read, _, endBound, arena, agrees⟩ :=
    bare_refines wire ⟨0#usize, 0#usize⟩ (by simp)
  have inputHead : ((wire.val.drop (0#usize).val).map charOf) = wire.val.map charOf := by simp
  rw [inputHead, rfcBare] at agrees
  obtain ⟨bare, rfl, semantic, suffix⟩ := agrees
  have consumed := congrArg List.length suffix
  simp only [List.length_map, List.length_drop, List.length_nil] at consumed
  refine ⟨stop.at, encoded, wire, bare, next, ?_, written.trans size, sameSize, prefixWritten, chars,
    read, by omega, arena, semantic⟩
  simp [sf.serialize.write_bare, sf.serialize.emit_bare, readSpan, branch_ok, emit, copy]

/-- A Token returned by the translated Bare Item parser has a serializable
    RFC value and an exact source span. -/
theorem parsed_token_canonical (input : Slice U8) (reader next : sf.Reader) (span : sf.Span)
    (bound : reader.at.val ≤ input.val.length)
    (parsed : sf.Reader.bare reader input = .ok (.Ok (.Token span), next)) :
    ∃ value, BareRepresents input (.Token span) (.token value) ∧
      StructuredFields.serializeBare (.token value) = some value := by
  obtain ⟨result, after, run, _, _, _, agrees⟩ := bare_refines input reader bound
  rw [parsed] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases grammar : StructuredFields.bare ((input.val.drop reader.at.val).map charOf) with
  | none =>
    rw [grammar] at agrees
    contradiction
  | some pair =>
    obtain ⟨semantic, suffix⟩ := pair
    rw [grammar] at agrees
    obtain ⟨bare, same, model, _⟩ := agrees
    have wire : sf.Bare.Token span = bare := core.result.Result.Ok.inj same
    subst bare
    cases semantic <;> try contradiction
    rename_i value
    obtain ⟨canonical, serialized⟩ := StructuredFields.bare_parse_serializable _ _ _ grammar
    have equal := token_canonical value canonical serialized
    exact ⟨value, model, equal.symm ▸ serialized⟩

end HttpsigInterface

module

public import HttpsigProofs.Lemmas.DisplayUtf8
public import HttpsigProofs.Lemmas.Arena
public import FictionetProtoHttpsig.Groups.sf_Span_of
import all HttpsigProofs.Lemmas.DisplayString
import all HttpsigProofs.Lemmas.ByteSequenceDecode
public import FictionetProtoHttpsig.Groups.sf_payload_decode_payload
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_new
import all FictionetProtoHttpsig.Groups.sf_payload_decode_display_loop
import all FictionetProtoHttpsig.Groups.sf_payload_decode_payload

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem display_byte_final_quote (wire : List Char) :
    byteResult (wire ++ ['"']) = (byteResult wire).map (fun (value, tail) => (value, tail ++ ['"'])) := by
  cases wire with
  | nil => rfl
  | cons c rest =>
    by_cases pct : c = '%'
    · subst c
      cases rest with
      | nil => rfl
      | cons hi tail =>
        cases tail with
        | nil =>
          have quoteHex : StructuredFields.hex '"' = none := by decide +kernel
          cases high : StructuredFields.hex hi <;> simp [byteResult, high, quoteHex]
        | cons lo tail =>
          simp only [List.cons_append, byteResult.eq_1]
          cases StructuredFields.hex hi <;> cases StructuredFields.hex lo <;> rfl
    · by_cases quote : c = '"'
      · subst c
        rfl
      have eval : ∀ tail, byteResult (c :: tail) =
          if StructuredFields.visible c then some (c.toNat, tail) else none := by
        intro tail
        rw [byteResult.eq_4]
        · intros; simp_all
        · intros; simp_all
        · exact quote
      simp only [List.cons_append, eval]
      split <;> rfl

private theorem display_decode_step (wire : List Char) (value : List UInt8)
    (nonempty : wire ≠ []) (decoded : StructuredFields.parseDisplay (wire ++ ['"']) = some (value, [])) :
    ∃ octet tail more, byteResult wire = some (octet, tail) ∧
      StructuredFields.parseDisplay (tail ++ ['"']) = some (more, []) ∧
      value = UInt8.ofNat octet :: more := by
  have noQuote : (wire ++ ['"']).head? ≠ some '"' := by
    cases wire with
    | nil => contradiction
    | cons c tail =>
      intro quote
      have eq : c = '"' := Option.some.inj quote
      subst c
      simp [StructuredFields.parseDisplay] at decoded
  rw [parse_display_step _ noQuote, display_byte_final_quote] at decoded
  cases step : byteResult wire with
  | none => simp [step] at decoded
  | some pair =>
    obtain ⟨octet, tail⟩ := pair
    rw [step] at decoded
    change (StructuredFields.parseDisplay (tail ++ ['"'])).bind
      (fun (bytes, rest) => some (UInt8.ofNat octet :: bytes, rest)) = some (value, []) at decoded
    cases read : StructuredFields.parseDisplay (tail ++ ['"']) with
    | none => simp [read] at decoded
    | some pair =>
      obtain ⟨bytes, rest⟩ := pair
      rw [read] at decoded
      have parts : (UInt8.ofNat octet :: bytes, rest) = (value, []) := Option.some.inj decoded
      obtain ⟨byteEq, tailEq⟩ := Prod.mk.inj parts
      subst rest
      exact ⟨octet, tail, bytes, rfl, read, byteEq.symm⟩

private theorem decode_display_stores (bytes output : Slice U8) (cursor : Usize)
    (writer : sf.payload.Writer) (state : sf.payload.Utf8) (value : List UInt8)
    (decoded : StructuredFields.parseDisplay (((bytes.val.drop cursor.val).map charOf) ++ ['"']) =
      some (value, []))
    (valid : DisplayUtf8Valid state value) (within : cursor.val ≤ bytes.val.length)
    (writerBound : writer.at.val ≤ output.val.length) :
    StoresDigits output writer value (sf.payload.decode_display_loop bytes output writer cursor state) := by
  induction value generalizing cursor output writer state with
  | nil =>
    have stopped : ¬ cursor < Slice.len bytes := by
      intro active
      have inside : cursor.val < bytes.val.length := by
        simpa using (UScalar.lt_equiv _ _).mp active
      have nonempty : (bytes.val.drop cursor.val).map charOf ≠ [] := by
        intro empty
        exact (Nat.not_le_of_gt inside) (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty))
      obtain ⟨_, _, _, _, _, values⟩ := display_decode_step _ [] nonempty decoded
      contradiction
    have done : state.finish = .ok (.Ok ()) := valid
    refine ⟨.Ok writer.at, output, ?_, rfl, rfl, ?_⟩
    · rw [sf.payload.decode_display_loop]
      simp [stopped, done, bind_ok, push_branch_ok]
    · simp [writerBound]
  | cons byte more ih =>
    have inside : cursor.val < bytes.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past] at decoded
      simp [StructuredFields.parseDisplay] at decoded
    have active : cursor < Slice.len bytes := by simpa using inside
    have nonempty : (bytes.val.drop cursor.val).map charOf ≠ [] := by
      intro empty
      exact (Nat.not_le_of_gt inside) (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty))
    obtain ⟨code, rest, tail, step, remainder, values⟩ :=
      display_decode_step _ (byte :: more) nonempty decoded
    obtain ⟨rfl, rfl⟩ := List.cons.inj values
    obtain ⟨status, next, read, _, nextBound, checked⟩ :=
      display_byte_refines bytes cursor (bytes.val.drop cursor.val) rfl within
    rw [step] at checked
    obtain ⟨octet, rfl, rfl, _, suffix⟩ := checked
    obtain ⟨state', advances, tailValid⟩ := valid
    rw [octet_roundTrip] at advances
    rw [← suffix] at remainder
    have write := write_byte_capacity writer output octet
    by_cases room : writer.at.val < output.val.length
    · rw [ite_eq_left room] at write
      obtain ⟨nextWriter, nextOutput, written, writerStep, _, outputLen, outputEq⟩ := write
      have nextRoom : nextWriter.at.val ≤ nextOutput.val.length := by omega
      obtain ⟨status, after, continued, resultLen, resultBytes, resultStatus⟩ :=
        ih nextOutput next nextWriter state' remainder tailValid nextBound nextRoom
      refine ⟨status, after, ?_, resultLen.trans outputLen, ?_, ?_⟩
      · rw [sf.payload.decode_display_loop]
        simp [active, read, advances, bind_ok, branch_ok, written, continued]
      · rw [writeOctets, resultBytes, outputEq, writerStep, List.map_set]
        rfl
      · simp only [outputLen, writerStep] at resultStatus
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using resultStatus
    · rw [ite_eq_right room] at write
      refine ⟨.Err .Capacity, output, ?_, rfl, ?_, ?_⟩
      · rw [sf.payload.decode_display_loop]
        simp [active, read, advances, bind_ok, branch_ok, write, push_branch_full, push_residual_full]
      · symm
        apply writeOctets_full
        simp only [List.length_map]
        omega
      · simp
        omega

/-- Decoding the encoded span of an accepted Display String writes the RFC
    octets. A short slice stores the fitting prefix and reports capacity. -/
theorem display_decode_refines (input out : Slice U8) (span : sf.Span) (bytes : List UInt8)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length)
    (parsed : StructuredFields.parseDisplay
        (((input.val.drop span.start.val).take (span.end.val - span.start.val)).map charOf ++ ['"']) =
      some (bytes, []))
    (utf8 : (String.fromUTF8? bytes.toByteArray).isSome = true) :
    ∃ status after, sf.payload.decode_payload input (.Display span) out = .ok (status, after) ∧
      after.val.length = out.val.length ∧
      after.val.map (fun octet => UInt8.ofNat octet.val) =
        bytes.take out.val.length ++ (out.val.map (fun octet => UInt8.ofNat octet.val)).drop bytes.length ∧
      if bytes.length ≤ out.val.length then
        ∃ count, status = .Ok count ∧ count.val = bytes.length
      else status = .Err .Capacity := by
  have access := span_bounds span input
  rw [ite_eq_left (And.intro ordered inside)] at access
  obtain ⟨encoded, sliced, wire, _⟩ := access
  have valid := (displayUtf8Valid_iff_fromUTF8 bytes).mpr utf8
  have model : StructuredFields.parseDisplay ((encoded.val.map charOf) ++ ['"']) =
      some (bytes, []) := by
    simpa [wire, List.slice] using parsed
  obtain ⟨status, after, run, len, content, count⟩ :=
    decode_display_stores encoded out 0#usize ⟨0#usize⟩ ⟨0#u8, 128#u8, 191#u8⟩ bytes
      (by simpa using model) valid (by simp) (by simp)
  refine ⟨status, after, ?_, len, ?_, ?_⟩
  · simp [sf.payload.decode_payload, sliced, branch_ok, sf.payload.decode_display,
      sf.payload.Utf8.new, bind_ok, run]
  · unfold toByte at content
    simpa [writeOctets_zero] using content
  · simpa using count

end HttpsigInterface

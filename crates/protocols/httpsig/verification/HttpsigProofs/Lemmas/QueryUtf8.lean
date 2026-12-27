module

public import HttpsigProofs.Lemmas.QueryEncoding
public import FictionetProtoHttpsig.Groups.signature_query_Utf8Status
public import SignatureBase.QueryUtf8
import all HttpsigProofs.Lemmas.QueryEncoding
public import FictionetProtoHttpsig.Groups.signature_query_utf8_unit
import all FictionetProtoHttpsig.Groups.signature_query_Utf8Status
import all FictionetProtoHttpsig.Groups.signature_query_continuation
import all FictionetProtoHttpsig.Groups.signature_query_utf8_unit

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def translatedUtf8Status : SignatureBase.Utf8UnitStatus → signature.query.Utf8Status
  | .scalar => .Valid
  | .replacement => .Replace

private theorem checked_range (lo hi byte : Nat) :
    (if lo ≤ byte then if byte ≤ hi then Result.ok true else .ok false else .ok false) =
      .ok (decide (lo ≤ byte) && decide (byte ≤ hi)) := by
  by_cases lower : lo ≤ byte <;> by_cases upper : byte ≤ hi <;> simp [lower, upper]

/-- The first continuation octet uses the lead-dependent UTF-8 bounds.
    Later continuation octets use the full continuation range. -/
theorem query_utf8_continuation_refines (first : U8) (position : Usize) (byte : U8) :
    signature.query.continuation first position byte =
      .ok (SignatureBase.utf8Continuation first.val position.val byte.val) := by
  have atOne : position = 1#usize ↔ position.val = 1 := by
    simpa using (UScalar.eq_equiv position 1#usize)
  by_cases leading : position.val = 1
  · have machine := atOne.mpr leading
    subst position
    simp [signature.query.continuation, SignatureBase.utf8Continuation]
    split
    · exact checked_range 160 191 byte.val
    · exact checked_range 128 159 byte.val
    · exact checked_range 144 191 byte.val
    · exact checked_range 128 143 byte.val
    · rename_i _ noE0 noED noF0 noF4
      have bounds : SignatureBase.utf8ContinuationBounds first.val = (128, 191) := by
        unfold SignatureBase.utf8ContinuationBounds
        split
        · exact (noE0 (by apply UScalar.eq_imp; assumption)).elim
        · exact (noED (by apply UScalar.eq_imp; assumption)).elim
        · exact (noF0 (by apply UScalar.eq_imp; assumption)).elim
        · exact (noF4 (by apply UScalar.eq_imp; assumption)).elim
        · rfl
      simp only [bounds]
      exact checked_range 128 191 byte.val
  · have machine : position ≠ 1#usize := fun h => leading (atOne.mp h)
    simpa [signature.query.continuation, SignatureBase.utf8Continuation, leading, machine] using
      checked_range 128 191 byte.val

private theorem utf8_tail_loop_refines (bytes : Slice U8) (first : U8) (expected : Usize)
    (needed : Nat) : ∀ (index : Usize) (tail : List U8),
    expected.val = index.val + needed → index.val ≤ bytes.val.length → bytes.val.drop index.val = tail →
    let spec := SignatureBase.utf8TailExtent first.val index.val needed (tail.map queryByte)
    ∃ stop status, signature.query.utf8_tail_loop bytes first expected index = .ok (stop, status) ∧
      stop.val = spec.1 ∧ status = translatedUtf8Status spec.2 ∧
      index.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧ stop.val ≤ expected.val := by
  induction needed with
  | zero =>
    intro index tail width inside suffix spec
    have done : index = expected := by apply UScalar.eq_imp; omega
    refine ⟨index, .Valid, ?_, rfl, rfl, Nat.le_refl _, inside, by omega⟩
    rw [signature.query.utf8_tail_loop]
    simp [done]
  | succ needed ih =>
    intro index tail width inside suffix spec
    have notDone : index ≠ expected := fun h => by rw [h] at width; omega
    cases tail with
    | nil =>
      have ended : index = Slice.len bytes := by
        have past := List.drop_eq_nil_iff.mp suffix
        apply UScalar.eq_imp
        simpa using Nat.le_antisymm inside past
      refine ⟨index, .Replace, ?_, rfl, rfl, Nat.le_refl _, inside, by omega⟩
      rw [signature.query.utf8_tail_loop]
      have beforeExpected : bytes.val.length ≠ expected.val := by
        have length : index.val = bytes.val.length := by simp [ended]
        omega
      simp [beforeExpected, ended]
    | cons c rest =>
      obtain ⟨next, inc, nextVal, nextBound, dropNext⟩ := advance_input bytes index c rest suffix
      have beforeEnd : index ≠ Slice.len bytes := by
        intro same
        simp [same] at suffix
      have read := raw_byte_at bytes index c rest suffix
      cases accepted : SignatureBase.utf8Continuation first.val index.val c.val with
      | false =>
        refine ⟨index, .Replace, ?_, ?_, ?_, Nat.le_refl _, inside, by omega⟩
        · rw [signature.query.utf8_tail_loop]
          simp [notDone, beforeEnd, read, query_utf8_continuation_refines, accepted]
        · simp [spec, SignatureBase.utf8TailExtent, query_byte_val, accepted]
        · simp [spec, SignatureBase.utf8TailExtent, query_byte_val, accepted, translatedUtf8Status]
      | true =>
        obtain ⟨stop, status, run, stopVal, statusEq, advances, bound, within⟩ :=
          ih next rest (by omega) nextBound dropNext
        refine ⟨stop, status, ?_, ?_, ?_, by omega, bound, within⟩
        · rw [signature.query.utf8_tail_loop]
          simp [notDone, beforeEnd, read, query_utf8_continuation_refines, accepted, inc, run]
        · simpa [spec, SignatureBase.utf8TailExtent, query_byte_val, accepted, nextVal] using stopVal
        · simpa [spec, SignatureBase.utf8TailExtent, query_byte_val, accepted, nextVal] using statusEq

private def UnitExtent (bytes : Slice U8) (spec : Nat × SignatureBase.Utf8UnitStatus)
    (result : Result signature.query.Utf8Unit) : Prop :=
  ∃ unit, result = .ok unit ∧ unit.len_bytes.val = spec.1 ∧
    unit.status = translatedUtf8Status spec.2 ∧
    1 ≤ unit.len_bytes.val ∧ unit.len_bytes.val ≤ min 4 bytes.val.length

private theorem read_utf8_tail (bytes : Slice U8) (first : U8) (rest : List U8) (expected : Usize)
    (input : bytes.val = first :: rest) (width : 1 ≤ expected.val ∧ expected.val ≤ 4) :
    UnitExtent bytes (SignatureBase.utf8TailExtent first.val 1 (expected.val - 1) (rest.map queryByte))
      (signature.query.utf8_tail bytes first expected) := by
  have suffix : bytes.val.drop 1 = rest := by simp [input]
  obtain ⟨stop, status, run, stopVal, statusEq, advances, bound, within⟩ :=
    utf8_tail_loop_refines bytes first expected (expected.val - 1) 1#usize rest
      (by scalar_tac) (by simp [input]) suffix
  refine ⟨⟨stop, status⟩, by simp [signature.query.utf8_tail, run], stopVal, statusEq, ?_, ?_⟩
  · exact advances
  · exact Nat.le_min.mpr ⟨within.trans width.2, bound⟩

/-- The translated UTF-8 reader consumes exactly one scalar or one malformed
    subsequence, with the offending following octet left unread. The extent
    is positive and bounded by four and by the available input. -/
theorem query_utf8_unit_refines (bytes : Slice U8) (first : U8) (rest : List U8)
    (input : bytes.val = first :: rest) :
    ∃ unit, signature.query.utf8_unit bytes = .ok unit ∧
      unit.len_bytes.val = (SignatureBase.utf8UnitExtent (queryByte first) (rest.map queryByte)).1 ∧
      unit.status = translatedUtf8Status (SignatureBase.utf8UnitExtent (queryByte first) (rest.map queryByte)).2 ∧
      1 ≤ unit.len_bytes.val ∧ unit.len_bytes.val ≤ min 4 bytes.val.length := by
  change UnitExtent bytes (SignatureBase.utf8UnitExtent (queryByte first) (rest.map queryByte))
    (signature.query.utf8_unit bytes)
  have read := raw_byte_at bytes 0#usize first rest (by simpa using input)
  simp only [signature.query.utf8_unit, read, bind_ok, SignatureBase.utf8UnitExtent, query_byte_val]
  have oneFits : 1 ≤ min 4 bytes.val.length := by simp [input]
  by_cases ascii : first.val < 128
  · have small : first.val ≤ 127 := by omega
    simp only [show (0#u8 ≤ first) by scalar_tac, show (first ≤ 127#u8) by scalar_tac, ite_true, ascii]
    exact ⟨⟨1#usize, .Valid⟩, rfl, rfl, rfl, by decide, oneFits⟩
  · have large : ¬ first.val ≤ 127 := by omega
    by_cases two : 194 ≤ first.val ∧ first.val ≤ 223
    · simpa [ascii, large, two, two.1, two.2] using read_utf8_tail bytes first rest 2#usize input (by decide)
    · by_cases three : 224 ≤ first.val ∧ first.val ≤ 239
      · have afterTwo : 194 ≤ first.val := by omega
        have aboveTwo : ¬ first.val ≤ 223 := by omega
        simpa [ascii, large, two, three, afterTwo, aboveTwo, three.1, three.2] using
          read_utf8_tail bytes first rest 3#usize input (by decide)
      · by_cases four : 240 ≤ first.val ∧ first.val ≤ 244
        · have afterTwo : 194 ≤ first.val := by omega
          have aboveTwo : ¬ first.val ≤ 223 := by omega
          have afterThree : 224 ≤ first.val := by omega
          have aboveThree : ¬ first.val ≤ 239 := by omega
          simpa [ascii, large, two, three, four, afterTwo, aboveTwo, afterThree, aboveThree, four.1, four.2] using
            read_utf8_tail bytes first rest 4#usize input (by decide)
        · simp only [ascii, two, three, four, ite_false]
          refine ⟨⟨1#usize, .Replace⟩, ?_, rfl, rfl, by decide, oneFits⟩
          simp only [show 0#u8 ≤ first by scalar_tac, show ¬ first ≤ 127#u8 by scalar_tac,
            ite_true, ite_false, UScalar.le_equiv]
          split <;> (repeat' split) <;> (first | rfl | scalar_tac)

/-- The extent selected by the translated reader corresponds to the first
    scalar produced by the RFC form decoder's UTF-8 algorithm. Replacement
    status emits U+FFFD and decoding resumes immediately after that extent. -/
theorem query_utf8_unit_decodes (bytes : Slice U8) (first : U8) (rest : List U8)
    (input : bytes.val = first :: rest) :
    ∃ unit char, signature.query.utf8_unit bytes = .ok unit ∧
      SignatureBase.decodeUtf8 (bytes.val.map queryByte) .initial = char ::
        SignatureBase.decodeUtf8 ((bytes.val.drop unit.len_bytes.val).map queryByte) .initial ∧
      (unit.status = .Replace → char = '�') ∧
      1 ≤ unit.len_bytes.val ∧ unit.len_bytes.val ≤ min 4 bytes.val.length := by
  obtain ⟨unit, run, extent, status, positive, bound⟩ := query_utf8_unit_refines bytes first rest input
  obtain ⟨char, decoded, replacement⟩ := SignatureBase.decode_utf8_unit (queryByte first) (rest.map queryByte)
  refine ⟨unit, char, run, ?_, ?_, positive, bound⟩
  · rw [extent, List.map_drop, input, List.map_cons]
    exact decoded
  · intro replaced
    apply replacement
    have reflects (kind : SignatureBase.Utf8UnitStatus) (h : translatedUtf8Status kind = .Replace) :
        kind = .replacement := by
      cases kind with
      | scalar => cases h
      | replacement => rfl
    exact reflects _ (status.symm.trans replaced)

end HttpsigInterface

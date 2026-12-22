module

public import HttpsigProofs.Lemmas.QueryUtf8
public import HttpsigProofs.Lemmas.QueryWrite
import all HttpsigProofs.Lemmas.QueryEncoding
import all FictionetProtoHttpsig.Groups.signature_query_matches_encoded_loop
import all FictionetProtoHttpsig.Groups.signature_query_write_encoded_loop
public import FictionetProtoHttpsig.Groups.signature_query_matches_encoded_loop
public import FictionetProtoHttpsig.Groups.signature_query_write_encoded_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private def replacementOctets : Slice U8 :=
  Array.to_slice (Array.make 3#usize [239#u8, 191#u8, 189#u8])

private theorem query_utf8_payload (decoded : Slice U8) (index : Usize)
    (inside : index < Slice.len decoded) :
    ∃ suffix unit next payload char,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        decoded ⟨index⟩ = .ok suffix ∧
      signature.query.utf8_unit suffix = .ok unit ∧
      (show Result Usize from index + unit.len_bytes) = .ok next ∧
      (if (match unit.status with | .Valid => true | .Replace => false) then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          decoded ⟨index, next⟩
        else .ok replacementOctets) = .ok payload ∧
      index.val < next.val ∧ next.val ≤ decoded.val.length ∧
      payload.val = (String.utf8EncodeChar char).map queryOctet ∧
      SignatureBase.decodeUtf8 ((decoded.val.drop index.val).map queryByte) .initial =
        char :: SignatureBase.decodeUtf8 ((decoded.val.drop next.val).map queryByte) .initial := by
  obtain ⟨suffix, openSuffix, suffixEq, _⟩ := returns
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨index⟩ decoded (le_of_lt inside))
  change suffix.val = decoded.val.drop index.val at suffixEq
  cases suffixInput : suffix.val with
  | nil =>
    have h : index.val < decoded.val.length := inside
    rw [suffixInput] at suffixEq
    have past := List.drop_eq_nil_iff.mp suffixEq.symm
    omega
  | cons first rest =>
    obtain ⟨unit, readUnit, extent, status, pos, bound⟩ := query_utf8_unit_refines suffix first rest suffixInput
    have fits := (Nat.le_min.mp bound).2
    rw [suffixEq, List.length_drop] at fits
    have indexBound : index.val ≤ decoded.val.length := by exact Nat.le_of_lt inside
    have nextBound : index.val + unit.len_bytes.val ≤ decoded.val.length := by omega
    obtain ⟨next, add, nextEq⟩ := returns
      (Usize.add_spec (x := index) (y := unit.len_bytes) (nextBound.trans (Slice.length_ineq decoded)))
    have nextVal : next.val = index.val + unit.len_bytes.val := nextEq
    let spec := SignatureBase.utf8UnitExtent (queryByte first) (rest.map queryByte)
    have inputEq : (decoded.val.drop index.val).map queryByte = queryByte first :: rest.map queryByte := by
      rw [← suffixEq, suffixInput, List.map_cons]
    have restEq : (decoded.val.drop next.val).map queryByte =
        (queryByte first :: rest.map queryByte).drop spec.1 := by
      rw [← inputEq, ← extent, ← List.map_drop, List.drop_drop, nextVal]
    have start : index ≤ next := by change index.val ≤ next.val; omega
    have stop : next ≤ Slice.len decoded := by change next.val ≤ decoded.val.length; omega
    cases kind : spec.2 with
    | scalar =>
      obtain ⟨char, decode, bytes⟩ := SignatureBase.decode_utf8_scalar _ _ kind
      obtain ⟨payload, readPayload, payloadEq, _⟩ := returns
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨index, next⟩ decoded start stop)
      have valid : unit.status = .Valid := by rw [status]; change translatedUtf8Status spec.2 = _; rw [kind]; rfl
      refine ⟨suffix, unit, next, payload, char, openSuffix, readUnit, add,
        by simpa [valid] using readPayload, by omega, stop, ?_, ?_⟩
      · rw [bytes, ← inputEq, ← extent, ← List.map_take, List.map_map]
        simp only [Function.comp_def, query_octet_byte, List.map_id']
        rw [payloadEq]
        change (decoded.val.drop index.val).take (next.val - index.val) =
          (decoded.val.drop index.val).take unit.len_bytes.val
        congr 1
        omega
      · rwa [inputEq, restEq]
    | replacement =>
      obtain ⟨char, decode, replaced⟩ := SignatureBase.decode_utf8_unit (queryByte first) (rest.map queryByte)
      have replace : unit.status = .Replace := by rw [status]; change translatedUtf8Status spec.2 = _; rw [kind]; rfl
      rw [replaced kind] at decode
      refine ⟨suffix, unit, next, replacementOctets, '�', openSuffix, readUnit, add,
        by simp [replace], by omega, stop, rfl, ?_⟩
      rwa [inputEq, restEq]

/-- Canonical query octets obtained by UTF-8 encoding each decoded scalar
    and percent-escaping its bytes. -/
def queryEncodedText (text : List Char) : List U8 :=
  text.flatMap fun char => encodedQueryOctets ((String.utf8EncodeChar char).map queryOctet)

/-- The translated representation of the canonical octets is the UTF-8
    representation of the RFC form-encoded string. -/
theorem query_encoded_text_eq (text : List Char) :
    queryEncodedText text = (SignatureBase.encodeFormText text).toUTF8.toList.map queryOctet := by
  have byteOfOctet (byte : UInt8) : queryByte (queryOctet byte) = byte := by
    simp [queryByte, queryOctet]
  simp only [queryEncodedText, SignatureBase.encode_form_text_utf8, List.flatMap_assoc,
    encodedQueryOctets, List.flatMap_map, List.map_flatMap, byteOfOctet]

private theorem query_write_encoded_loop_refines (decoded out : Slice U8) (index pos : Usize)
    (room : pos.val + (queryEncodedText
      (SignatureBase.decodeUtf8 ((decoded.val.drop index.val).map queryByte) .initial)).length ≤
      out.val.length) :
    let wanted := queryEncodedText (SignatureBase.decodeUtf8 ((decoded.val.drop index.val).map queryByte) .initial)
    ∃ final stop, signature.query.write_encoded_loop decoded out index pos = .ok (.Ok stop, final) ∧
      stop.val = pos.val + wanted.length ∧ OutputAt out final pos.val wanted := by
  intro wanted
  by_cases active : index < Slice.len decoded
  · obtain ⟨suffix, unit, next, payload, char, openSuffix, readUnit, add, readPayload,
      advances, nextBound, payloadEq, decode⟩ := query_utf8_payload decoded index active
    let head := encodedQueryOctets payload.val
    let rest := queryEncodedText (SignatureBase.decodeUtf8 ((decoded.val.drop next.val).map queryByte) .initial)
    have wantedEq : wanted = head ++ rest := by
      dsimp [wanted]
      simp only [decode, head, payloadEq, rest, queryEncodedText, List.flatMap_cons]
    have roomHead : pos.val + head.length ≤ out.val.length := by
      change pos.val + wanted.length ≤ out.val.length at room
      rw [wantedEq, List.length_append] at room
      omega
    obtain ⟨mid, midPos, write, midVal, midLayout⟩ := query_write_unit_refines payload out pos roomHead
    have roomRest : midPos.val + rest.length ≤ mid.val.length := by
      change pos.val + wanted.length ≤ out.val.length at room
      rw [wantedEq, List.length_append] at room
      rw [midLayout.1]
      change midPos.val = pos.val + head.length at midVal
      omega
    obtain ⟨final, stop, run, stopVal, layout⟩ :=
      query_write_encoded_loop_refines decoded mid next midPos roomRest
    obtain ⟨_, branched, rfl⟩ := returns
      (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := signature.Error) ())
    refine ⟨final, stop, ?_, ?_, ?_⟩
    · rw [signature.query.write_encoded_loop]
      cases kind : unit.status <;>
        simp [kind, replacementOctets] at readPayload <;>
        simp [active, openSuffix, readUnit, add, kind, readPayload, write, branched, run]
    · rw [wantedEq, List.length_append, stopVal, midVal]
      exact Nat.add_assoc _ _ _
    · rw [wantedEq]
      exact outputAt_append midLayout (midVal ▸ layout)
  · have past : decoded.val.length ≤ index.val := Nat.le_of_not_gt active
    have wantedEq : wanted = [] := by simp [wanted, List.drop_eq_nil_of_le past, SignatureBase.decodeUtf8, queryEncodedText]
    refine ⟨out, pos, ?_, by simp [wantedEq], wantedEq ▸ outputAt_empty out pos.val⟩
    rw [signature.query.write_encoded_loop, ite_eq_right active]
termination_by decoded.val.length - index.val
decreasing_by omega

/-- Writing the UTF-8 decoded form value produces the canonical query
    octets at the start of the buffer and preserves the remaining bytes. -/
theorem query_write_encoded_refines (decoded out : Slice U8)
    (room : (queryEncodedText (SignatureBase.decodeUtf8 (decoded.val.map queryByte) .initial)).length ≤
      out.val.length) :
    let wanted := queryEncodedText (SignatureBase.decodeUtf8 (decoded.val.map queryByte) .initial)
    ∃ final stop, signature.query.write_encoded decoded out = .ok (.Ok stop, final) ∧
      stop.val = wanted.length ∧ OutputAt out final 0 wanted := by
  simpa [signature.query.write_encoded] using
    query_write_encoded_loop_refines decoded out 0#usize 0#usize (by simpa using room)

private theorem query_matches_encoded_loop_refines (decoded encoded : Slice U8) (index pos : Usize)
    (inputBound : index.val ≤ decoded.val.length) (outputBound : pos.val ≤ encoded.val.length) :
    signature.query.matches_encoded_loop decoded encoded index pos =
      .ok (decide (queryEncodedText (SignatureBase.decodeUtf8
        ((decoded.val.drop index.val).map queryByte) .initial) = encoded.val.drop pos.val)) := by
  by_cases done : index = Slice.len decoded
  · have empty : decoded.val.drop index.val = [] := List.drop_eq_nil_of_le (by simp [done])
    have endEq : pos = Slice.len encoded ↔ encoded.val.drop pos.val = [] := by
      rw [List.drop_eq_nil_iff, UScalar.eq_equiv]
      simp
      omega
    have endEqReverse : pos = Slice.len encoded ↔ [] = encoded.val.drop pos.val :=
      endEq.trans eq_comm
    rw [signature.query.matches_encoded_loop]
    simp [done, SignatureBase.decodeUtf8, queryEncodedText, endEqReverse]
  · have active : index < Slice.len decoded := by
      have different : index.val ≠ decoded.val.length := fun h => done (by
        apply UScalar.eq_imp
        simpa using h)
      change index.val < decoded.val.length
      omega
    obtain ⟨suffix, unit, next, payload, char, openSuffix, readUnit, add, readPayload,
      advances, nextBound, payloadEq, decode⟩ := query_utf8_payload decoded index active
    let head := encodedQueryOctets payload.val
    let rest := queryEncodedText (SignatureBase.decodeUtf8 ((decoded.val.drop next.val).map queryByte) .initial)
    have split : queryEncodedText (SignatureBase.decodeUtf8 ((decoded.val.drop index.val).map queryByte)
        .initial) = head ++ rest := by
      simp only [decode, head, payloadEq, rest, queryEncodedText, List.flatMap_cons]
    have compareResult := query_encoded_prefix_refines encoded payload pos outputBound
    change (if head <+: encoded.val.drop pos.val then
      ∃ stop, signature.query.encoded_prefix encoded pos payload = .ok (.Ok stop) ∧
        stop.val = pos.val + head.length else
      signature.query.encoded_prefix encoded pos payload = .ok (.Err .Invalid)) at compareResult
    rw [signature.query.matches_encoded_loop, split]
    by_cases hasPrefix : head <+: encoded.val.drop pos.val
    · obtain ⟨stop, run, stopVal⟩ := (ite_eq_left hasPrefix ▸ compareResult)
      have headBound := hasPrefix.length_le
      rw [List.length_drop] at headBound
      have stopBound : stop.val ≤ encoded.val.length := by omega
      have peeled : encoded.val.drop pos.val = head ++ encoded.val.drop stop.val := by
        have h := (List.prefix_iff_eq_append.mp hasPrefix).symm
        rwa [List.drop_drop, ← stopVal] at h
      have recurse := query_matches_encoded_loop_refines decoded encoded next stop nextBound stopBound
      simp only [peeled, List.append_right_inj]
      cases kind : unit.status <;>
        simp [kind, replacementOctets] at readPayload <;>
        simp [done, openSuffix, readUnit, add, kind, readPayload, run, recurse, rest]
    · have mismatch : head ++ rest ≠ encoded.val.drop pos.val := fun h => hasPrefix ⟨rest, h⟩
      have reject := ite_eq_right hasPrefix ▸ compareResult
      cases kind : unit.status <;>
        simp [kind, replacementOctets] at readPayload <;>
        simp [done, openSuffix, readUnit, add, kind, readPayload, reject, mismatch]
termination_by decoded.val.length - index.val
decreasing_by omega

/-- The translated comparator accepts exactly the canonical encoding of
    the decoded bytes, including the end of the encoded name. -/
theorem query_matches_encoded_refines (decoded encoded : Slice U8) :
    signature.query.matches_encoded decoded encoded = .ok
      (decide (queryEncodedText (SignatureBase.decodeUtf8 (decoded.val.map queryByte) .initial) =
        encoded.val)) := by
  simpa [signature.query.matches_encoded] using
    query_matches_encoded_loop_refines decoded encoded 0#usize 0#usize (by simp) (by simp)

end HttpsigInterface

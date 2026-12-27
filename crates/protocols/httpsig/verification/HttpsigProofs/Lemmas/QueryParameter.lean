module

public import HttpsigProofs.Lemmas.QueryUtf8Write
import all HttpsigProofs.Lemmas.QueryEncoding
import all FictionetProtoHttpsig.Groups.signature_query_write_param_loop
public import FictionetProtoHttpsig.Groups.signature_query_matches_encoded_loop
public import FictionetProtoHttpsig.Groups.signature_query_write_param_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private def formText (bytes : List U8) : String :=
  SignatureBase.encodeFormText (SignatureBase.decodeFormText (bytes.map queryByte))

def queryFormBytes (text : String) : List U8 := text.toUTF8.toList.map queryOctet

private theorem query_byte_octet (byte : UInt8) : queryByte (queryOctet byte) = byte := by
  simp [queryByte, queryOctet]

private theorem form_chunks_step (pending : List UInt8) (raw : List U8) :
    SignatureBase.encodedFormPairs.formChunks pending (raw.map queryByte) =
      (pending.reverse ++ (formChunk raw).map queryByte) ::
        (if (formChunk raw).length < raw.length then
          SignatureBase.encodedFormPairs.formChunks [] ((raw.drop ((formChunk raw).length + 1)).map queryByte)
         else []) := by
  induction raw generalizing pending with
  | nil => simp [SignatureBase.encodedFormPairs.formChunks, formChunk]
  | cons byte rest ih =>
    by_cases ampersand : byte = 38#u8
    · subst byte
      simp [formChunk, SignatureBase.encodedFormPairs.formChunks, show queryByte 38#u8 = 38 by rfl]
    · have lead : SignatureBase.encodedFormPairs.formChunks pending (queryByte byte :: rest.map queryByte) =
          SignatureBase.encodedFormPairs.formChunks (queryByte byte :: pending) (rest.map queryByte) := by
        rw [SignatureBase.encodedFormPairs.formChunks.eq_3]
        intro same
        apply ampersand
        rw [← query_octet_byte byte, same]
        rfl
      simp only [List.map_cons, lead, ih, formChunk, List.takeWhile_cons]
      have notAmp : ((byte != 38#u8) = true) := by simpa using ampersand
      simp [notAmp, List.reverse_cons, List.append_assoc]

private theorem formName_map (chunk : List U8) :
    (chunk.map queryByte).takeWhile (· != 61) = (formName chunk).map queryByte := by
  induction chunk with
  | nil => rfl
  | cons byte rest ih =>
    have eq : (queryByte byte != 61) = (byte != 61#u8) := by
      by_cases h : byte = 61#u8
      · subst byte; rfl
      · have different : queryByte byte ≠ 61 := by
          intro eq
          apply h
          rw [← query_octet_byte byte, eq]
          rfl
        have lhs : (queryByte byte != 61) = true := by simpa using different
        have rhs : (byte != 61#u8) = true := by simpa using h
        exact lhs.trans rhs.symm
    simp only [List.map_cons, List.takeWhile_cons, eq, formName] at ih ⊢
    split <;> simp [ih]

private theorem form_drop_skip (chunk : List U8) :
    chunk.drop ((formName chunk).length + (if (formName chunk).length < chunk.length then 1 else 0)) =
      chunk.drop ((formName chunk).length + 1) := by
  by_cases h : (formName chunk).length < chunk.length
  · simp [h]
  · have bound := Nat.le_of_not_gt h
    simp [h, List.drop_eq_nil_of_le bound, List.drop_eq_nil_of_le (Nat.le_succ_of_le bound)]

def queryParamValues (raw : List U8) (wanted : List U8) : List String :=
  (SignatureBase.encodedFormPairs (raw.map queryByte)).filterMap fun (n, v) =>
    if queryFormBytes n = wanted then some v else none

private theorem query_values_step (raw wanted : List U8) :
    let chunk := formChunk raw
    let nameBytes := formName chunk
    let value := formText (chunk.drop (nameBytes.length + (if nameBytes.length < chunk.length then 1 else 0)))
    let tail := raw.drop (chunk.length + 1)
    queryParamValues raw wanted =
      (if chunk ≠ [] ∧ queryFormBytes (formText nameBytes) = wanted then [value] else []) ++ queryParamValues tail wanted := by
  intro chunk nameBytes value tail
  have restEq : List.filterMap (fun chunk =>
      if chunk.isEmpty then none else
      some (SignatureBase.encodeFormText (SignatureBase.decodeFormText (chunk.takeWhile (· != 61))),
        SignatureBase.encodeFormText (SignatureBase.decodeFormText (chunk.drop ((chunk.takeWhile (· != 61)).length + 1)))))
      (if chunk.length < raw.length then SignatureBase.encodedFormPairs.formChunks [] (tail.map queryByte) else []) =
      SignatureBase.encodedFormPairs (tail.map queryByte) := by
    by_cases more : chunk.length < raw.length
    · simp [more, SignatureBase.encodedFormPairs]
    · have empty : tail = [] := List.drop_eq_nil_of_le (by omega)
      simp [more, empty, SignatureBase.encodedFormPairs, SignatureBase.encodedFormPairs.formChunks]
  unfold queryParamValues
  conv_lhs =>
    unfold SignatureBase.encodedFormPairs
    rw [form_chunks_step]
  simp only [List.reverse_nil, List.nil_append]
  change List.filterMap _ (List.filterMap _ (chunk.map queryByte ::
    (if chunk.length < raw.length then SignatureBase.encodedFormPairs.formChunks [] (tail.map queryByte) else []))) = _
  rw [List.filterMap_cons, restEq]
  by_cases empty : chunk = []
  · simp [empty]
  · have notEmpty : (chunk.map queryByte).isEmpty = false := by simp [empty]
    simp only [notEmpty, Bool.false_eq_true, ite_false, List.filterMap_cons,
      formName_map, List.length_map, ← List.map_drop, ← form_drop_skip, chunk, nameBytes, value, formText]
    by_cases same : queryFormBytes (formText nameBytes) = wanted <;>
      simp only [chunk, nameBytes, formText] at same empty <;> simp [same, empty]

private theorem query_decode_payload (raw scratch : Slice U8)
    (room : (SignatureBase.decodeFormOctets (raw.val.map queryByte)).length ≤ scratch.val.length) :
    ∃ size after payload,
      signature.query.decode_form raw scratch = .ok (.Ok size, after) ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨size⟩ after = .ok payload ∧
      after.val.length = scratch.val.length ∧
      SignatureBase.decodeUtf8 (payload.val.map queryByte) .initial =
        SignatureBase.decodeFormText (raw.val.map queryByte) := by
  obtain ⟨size, after, run, sizeEq, written⟩ := query_decode_form_refines raw scratch room
  have fits : size ≤ Slice.len after := by
    change size.val ≤ after.val.length
    rw [written.1, sizeEq]
    simpa using room
  obtain ⟨payload, read, prefixEq, _⟩ := returns
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨size⟩ after fits)
  refine ⟨size, after, payload, run, read, written.1, ?_⟩
  let bytes := (SignatureBase.decodeFormOctets (raw.val.map queryByte)).map queryOctet
  have takeEq : payload.val = bytes := by
    change payload.val = after.val.take size.val at prefixEq
    have width : size.val = bytes.length := sizeEq
    rw [prefixEq, outputAt_zero scratch after bytes written, width, List.take_append_length]
  simp only [takeEq, bytes, List.map_map, Function.comp_def, query_byte_octet, List.map_id',
    SignatureBase.decodeFormText]

private theorem query_pair_advance (query : Slice U8) (start stop : Usize)
    (active : start.val < query.val.length) (endBound : stop.val ≤ query.val.length)
    (endEq : stop.val = start.val + (formChunk (query.val.drop start.val)).length) :
    ∃ next, (if stop < Slice.len query then (show Result Usize from stop + 1#usize) else .ok stop) = .ok next ∧
      start.val < next.val ∧ next.val ≤ query.val.length ∧
      query.val.drop next.val = (query.val.drop start.val).drop ((formChunk (query.val.drop start.val)).length + 1) := by
  by_cases more : stop < Slice.len query
  · have room : stop.val + 1 ≤ Usize.max := (Nat.succ_le_of_lt more).trans (Slice.length_ineq query)
    obtain ⟨next, run, nextEq⟩ := returns (Usize.add_spec (x := stop) (y := 1#usize) (by simpa using room))
    change next.val = stop.val + 1 at nextEq
    refine ⟨next, by simpa only [ite_eq_left more] using run, by omega, ?_, ?_⟩
    · have bound : stop.val < query.val.length := more
      omega
    · rw [List.drop_drop, nextEq, endEq, Nat.add_assoc]
  · have atEnd : stop.val = query.val.length := by
      have past : query.val.length ≤ stop.val := Nat.le_of_not_gt more
      omega
    refine ⟨stop, by simp [more], by omega, endBound, ?_⟩
    rw [atEnd, List.drop_length, List.drop_drop, ← Nat.add_assoc, ← endEq]
    exact (List.drop_eq_nil_of_le (by omega)).symm

private theorem decode_form_length_le (raw : List UInt8) :
    (SignatureBase.decodeFormOctets raw).length ≤ raw.length := by
  fun_induction SignatureBase.decodeFormOctets raw <;> simp_all
  all_goals omega

/-- The scratch must fit each percent-decoded span read by the query scan. -/
def QueryParamScratchFits (wire : List U8) (capacity : Nat) : Prop :=
  ∀ start stop : Nat,
    (SignatureBase.decodeFormOctets ((wire.slice start stop).map queryByte)).length ≤ capacity

/-- Providing scratch the size of the raw query fits every decoded span. -/
theorem query_param_scratch_fits_of_length (wire : List U8) (capacity : Nat) (room : wire.length ≤ capacity) :
    QueryParamScratchFits wire capacity := by
  intro start stop
  apply (decode_form_length_le _).trans
  rw [List.length_map]
  change ((wire.drop start).take (stop - start)).length ≤ capacity
  simp only [List.length_take, List.length_drop]
  omega

/-- Only a unique matching value is written to the output buffer. -/
def QueryParamOutputFits (values : List String) (capacity : Nat) : Prop :=
  ∀ value, values = [value] → (queryFormBytes value).length ≤ capacity

def QueryParamResult (values : List String) (out after : Slice U8)
    (result : core.result.Result Usize signature.Error) : Prop :=
  match values with
  | [] => result = .Err .Missing ∧ after = out
  | [value] =>
      ∃ size, result = .Ok size ∧ size.val = (queryFormBytes value).length ∧ OutputAt out after 0 (queryFormBytes value)
  | _ :: _ :: _ => result = .Err .Duplicate ∧ after = out

private def matchCount : Option String → I32
  | none => 0#i32
  | some _ => 1#i32

private theorem add_i32_small (a b c : I32) (eq : a.val + b.val = c.val) :
    (show Result I32 from a + b) = .ok c := by
  obtain ⟨sum, run, val⟩ := returns (I32.add_spec (x := a) (y := b) (by scalar_tac) (by scalar_tac))
  have same : sum = c := by apply IScalar.eq_imp; exact val.trans eq
  simpa only [same] using run

private theorem query_write_param_loop_refines
    (query wanted scratch out : Slice U8) (start selectedStart selectedEnd : Usize) (prior : Option String)
    (startBound : start.val ≤ query.val.length)
    (ordered : selectedStart ≤ selectedEnd) (endBound : selectedEnd ≤ Slice.len query)
    (selected : ∀ text, prior = some text → text = formText (query.val.slice selectedStart.val selectedEnd.val))
    (scratchRoom : QueryParamScratchFits query.val scratch.val.length)
    (outRoom : QueryParamOutputFits (prior.toList ++ queryParamValues (query.val.drop start.val) wanted.val) out.val.length) :
    ∃ result work after,
      signature.query.write_param_loop query wanted scratch out start selectedStart selectedEnd (matchCount prior) =
        .ok (result, work, after) ∧
      QueryParamResult (prior.toList ++ queryParamValues (query.val.drop start.val) wanted.val) out after result ∧
      work.val.length = scratch.val.length := by
  by_cases done : start = Slice.len query
  · have empty : queryParamValues (query.val.drop start.val) wanted.val = [] := by
      simp [done, queryParamValues, SignatureBase.encodedFormPairs, SignatureBase.encodedFormPairs.formChunks]
    simp only [empty, List.append_nil] at outRoom ⊢
    cases prior with
    | none =>
      exact ⟨.Err .Missing, scratch, out,
        by rw [signature.query.write_param_loop]; simp [done, matchCount], ⟨rfl, rfl⟩, rfl⟩
    | some value =>
      obtain ⟨raw, sliceRaw, rawEq, _⟩ := returns
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨selectedStart, selectedEnd⟩ query ordered endBound)
      have room : (SignatureBase.decodeFormOctets (raw.val.map queryByte)).length ≤ scratch.val.length := by
        rw [rawEq]
        exact scratchRoom selectedStart.val selectedEnd.val
      obtain ⟨size, work, payload, decoded, take, workSize, text⟩ := query_decode_payload raw scratch room
      have encoding : queryEncodedText (SignatureBase.decodeUtf8 (payload.val.map queryByte) .initial) =
          queryFormBytes value := by
        rw [text, query_encoded_text_eq, selected value rfl, rawEq]
        rfl
      obtain ⟨after, stop, write, stopVal, output⟩ := query_write_encoded_refines payload out (by
        rw [encoding]
        exact outRoom value rfl)
      have readSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          query ⟨selectedStart, selectedEnd⟩ = .ok raw := sliceRaw
      obtain ⟨_, branch, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := signature.Error) size)
      refine ⟨.Ok stop, work, after, ?_, ⟨stop, rfl, ?_, ?_⟩, workSize⟩
      · rw [signature.query.write_param_loop]
        simp [done, matchCount, readSlice, decoded, branch, take, write, show (1#i32 : I32) ≠ 0#i32 by decide]
      · rwa [encoding] at stopVal
      · rwa [encoding] at output
  · have active : start.val < query.val.length := by
      have different : start.val ≠ query.val.length := fun h => done (by
        apply UScalar.eq_imp
        simpa using h)
      omega
    let suffix := query.val.drop start.val
    let chunk := formChunk suffix
    let nameBytes := formName chunk
    let value := formText (chunk.drop (nameBytes.length + (if nameBytes.length < chunk.length then 1 else 0)))
    obtain ⟨pair, readPair, stopEq, bound, equalsEq, valueEq⟩ := next_query_pair_refines query start startBound
    obtain ⟨pair2, readPair2, rawName, rawValue⟩ := next_query_pair_slices query start startBound
    have samePair : pair2 = pair := by
      rw [readPair] at readPair2
      exact (Result.ok.injEq.mp readPair2).symm
    subst pair2
    obtain ⟨next, move, advances, nextBound, nextEq⟩ := query_pair_advance query start pair.end active bound stopEq
    have model : queryParamValues suffix wanted.val =
        (if chunk ≠ [] ∧ queryFormBytes (formText nameBytes) = wanted.val then [value] else []) ++
          queryParamValues (query.val.drop next.val) wanted.val := by
      rw [nextEq]
      exact query_values_step suffix wanted.val
    have advanceRun (work : Slice U8) (s e : Usize) (count : I32) :
        (if pair.end < Slice.len query then do
          let cursor ← pair.end + 1#usize
          signature.query.write_param_loop query wanted work out cursor s e count
         else signature.query.write_param_loop query wanted work out pair.end s e count) =
          signature.query.write_param_loop query wanted work out next s e count := by
      by_cases more : pair.end < Slice.len query
      · simp only [ite_eq_left more] at move ⊢
        rw [move, bind_ok]
      · simp only [ite_eq_right more, Result.ok.injEq] at move ⊢
        rw [move]
    by_cases empty : chunk = []
    · have skip : pair.end = start := by
        apply UScalar.eq_imp
        rw [stopEq]
        simp [chunk, suffix, empty]
      have modelEq : queryParamValues suffix wanted.val = queryParamValues (query.val.drop next.val) wanted.val := by
        rw [model]
        simp [empty]
      change QueryParamOutputFits (prior.toList ++ queryParamValues suffix wanted.val) out.val.length at outRoom
      rw [modelEq] at outRoom
      obtain ⟨result, work, after, run, status, scratchSize⟩ :=
        query_write_param_loop_refines query wanted scratch out next selectedStart selectedEnd prior
          nextBound ordered endBound selected scratchRoom outRoom
      refine ⟨result, work, after, ?_, ?_, scratchSize⟩
      · rw [signature.query.write_param_loop]
        have advance := advanceRun scratch selectedStart selectedEnd (matchCount prior)
        rw [skip] at advance
        simp only [done, ite_false, readPair, bind_ok, skip, bne_self_eq_false, Bool.false_eq_true]
        rw [advance, run]
      · change QueryParamResult (prior.toList ++ queryParamValues suffix wanted.val) out after result
        rwa [modelEq]
    · have nonempty : pair.end ≠ start := by
        intro same
        rw [same] at stopEq
        have width : chunk.length = 0 := by change start.val = start.val + chunk.length at stopEq; omega
        exact empty (List.length_eq_zero_iff.mp width)
      have nameOrdered : start ≤ pair.equals := by
        change start.val ≤ pair.equals.val
        rw [equalsEq]
        omega
      have nameBound : pair.equals ≤ Slice.len query := by
        have within : nameBytes.length ≤ chunk.length := (List.takeWhile_prefix _).length_le
        change pair.equals.val ≤ query.val.length
        change pair.end.val = start.val + chunk.length at stopEq
        change pair.equals.val = start.val + nameBytes.length at equalsEq
        omega
      obtain ⟨raw, read, rawEq, _⟩ := returns
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start, pair.equals⟩ query nameOrdered nameBound)
      have room : (SignatureBase.decodeFormOctets (raw.val.map queryByte)).length ≤ scratch.val.length := by
        rw [rawEq]
        exact scratchRoom start.val pair.equals.val
      obtain ⟨size, work, payload, decoded, take, workSize, text⟩ := query_decode_payload raw scratch room
      have workRoom : QueryParamScratchFits query.val work.val.length := by rwa [workSize]
      have compare : signature.query.matches_encoded payload wanted =
          .ok (decide (queryFormBytes (formText nameBytes) = wanted.val)) := by
        rw [query_matches_encoded_refines, text, query_encoded_text_eq, rawEq, rawName]
        rfl
      obtain ⟨_, branch, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := signature.Error) size)
      rw [signature.query.write_param_loop]
      have pairActive : pair.end.val ≠ start.val := fun h => nonempty (by apply UScalar.eq_imp; exact h)
      simp [done, readPair, pairActive, read, decoded, branch, take, compare]
      simp only [UScalar.lt_equiv, Slice.len_val] at advanceRun
      by_cases same : queryFormBytes (formText nameBytes) = wanted.val
      · have modelEq : queryParamValues suffix wanted.val = value :: queryParamValues (query.val.drop next.val) wanted.val := by
          rw [model]
          simp [empty, same]
        change QueryParamOutputFits (prior.toList ++ queryParamValues suffix wanted.val) out.val.length at outRoom
        rw [modelEq] at outRoom
        cases prior with
        | none =>
          have valueOrdered : pair.value ≤ pair.end := by
            change pair.value.val ≤ pair.end.val
            have within : nameBytes.length ≤ chunk.length := (List.takeWhile_prefix _).length_le
            change pair.end.val = start.val + chunk.length at stopEq
            change pair.value.val = start.val + nameBytes.length +
              (if nameBytes.length < chunk.length then 1 else 0) at valueEq
            rw [stopEq, valueEq]
            split <;> omega
          have selectedValue (current : String) (found : some value = some current) :
              current = formText (query.val.slice pair.value.val pair.end.val) := by
            rw [← Option.some.inj found, rawValue]
          obtain ⟨result, nextScratch, after, run, status, scratchSize⟩ :=
            query_write_param_loop_refines query wanted work out next pair.value pair.end (some value)
              nextBound valueOrdered bound selectedValue workRoom outRoom
          have increment : (show Result I32 from (0#i32 : I32) + 1#i32) = .ok 1#i32 := add_i32_small _ _ _ (by decide)
          refine ⟨result, nextScratch, after, ?_, ?_, scratchSize.trans workSize⟩
          · simp only [same, ite_true, matchCount, increment, bind_ok,
              show ¬ (1 : Int) < (1#i32 : I32).val by decide, ite_false]
            rw [advanceRun]
            exact run
          · change QueryParamResult (Option.none.toList ++ queryParamValues suffix wanted.val) out after result
            rwa [modelEq]
        | some previous =>
          have increment : (show Result I32 from (1#i32 : I32) + 1#i32) = .ok 2#i32 := add_i32_small _ _ _ (by decide)
          refine ⟨.Err .Duplicate, work, out, ?_, ?_, workSize⟩
          · simp only [same, ite_true, matchCount, increment, bind_ok,
              show (1 : Int) < (2#i32 : I32).val by decide]
          · change QueryParamResult ((some previous).toList ++ queryParamValues suffix wanted.val) out out _
            rw [modelEq]
            exact ⟨rfl, rfl⟩
      · have modelEq : queryParamValues suffix wanted.val = queryParamValues (query.val.drop next.val) wanted.val := by
          rw [model]
          simp [same]
        change QueryParamOutputFits (prior.toList ++ queryParamValues suffix wanted.val) out.val.length at outRoom
        rw [modelEq] at outRoom
        obtain ⟨result, nextScratch, after, run, status, scratchSize⟩ :=
          query_write_param_loop_refines query wanted work out next selectedStart selectedEnd prior
            nextBound ordered endBound selected workRoom outRoom
        refine ⟨result, nextScratch, after, ?_, ?_, scratchSize.trans workSize⟩
        · simp only [same, ite_false]
          rw [advanceRun, run]
        · change QueryParamResult (prior.toList ++ queryParamValues suffix wanted.val) out after result
          rwa [modelEq]
termination_by query.val.length - start.val
decreasing_by all_goals omega

/-- The translated query parameter scan follows input order and distinguishes
    an absent name, a unique value, and a duplicate name. A unique value is
    written as canonical form octets, preserving the output suffix. -/
theorem query_write_param_refines (query wanted scratch out : Slice U8)
    (scratchRoom : QueryParamScratchFits query.val scratch.val.length)
    (outRoom : QueryParamOutputFits (queryParamValues query.val wanted.val) out.val.length) :
    ∃ result work after, signature.query.write_param query wanted scratch out = .ok (result, work, after) ∧
      QueryParamResult (queryParamValues query.val wanted.val) out after result ∧
      work.val.length = scratch.val.length := by
  simpa [signature.query.write_param, matchCount] using
    query_write_param_loop_refines query wanted scratch out 0#usize (Slice.len query) (Slice.len query) none
      (by simp) (by simp) (by simp) (by simp) scratchRoom (by simpa using outRoom)

end HttpsigInterface

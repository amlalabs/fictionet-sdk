module

public import HttpsigProofs.Lemmas.Interface
public import FictionetProtoHttpsig.Groups.signature_query_next_pair_loop
import all FictionetProtoHttpsig.Groups.signature_query_next_pair_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- WHATWG URL §5.1 first splits on ampersands, then splits each nonempty
    chunk on its first equals sign. These are offsets within one chunk. -/
def formChunk (wire : List U8) : List U8 := wire.takeWhile (· != 38#u8)

def formName (chunk : List U8) : List U8 := chunk.takeWhile (· != 61#u8)

private theorem form_name_bound (chunk : List U8) : (formName chunk).length ≤ chunk.length :=
  (List.takeWhile_prefix _).sublist.length_le

private theorem form_scan (query : Slice U8) (remaining : Nat) :
    ∀ (start equals : Usize), start.val ≤ query.val.length → query.val.length - start.val = remaining →
      let chunk := formChunk (query.val.drop start.val)
      let nameBytes := formName chunk
      ∃ stop found, signature.query.next_pair_loop query start equals = .ok (stop, found) ∧
        stop.val = start.val + chunk.length ∧ stop.val ≤ query.val.length ∧
        found.val = (if equals.val = query.val.length then
          if nameBytes.length < chunk.length then start.val + nameBytes.length else query.val.length
          else equals.val) := by
  induction remaining with
  | zero =>
    intro start equals valid done
    have ended : query.val.length = start.val := by omega
    have outside : ¬ start < Slice.len query := by simp [ended]
    have noBytes : query.val.drop start.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨start, equals, ?_, by simp [noBytes, formChunk], valid, ?_⟩
    · rw [signature.query.next_pair_loop.eq_1]
      simp [outside]
    · simp only [noBytes, formChunk, formName, List.takeWhile_nil, List.length_nil, Nat.lt_irrefl, ite_false]
      split <;> first | assumption | rfl
  | succ remaining ih =>
    intro start equals _ size
    have valid : start.val < query.val.length := by omega
    have within : start < Slice.len query := by simpa using valid
    obtain ⟨octet, read, found⟩ := returns (Slice.index_usize_spec query start valid)
    have suffix : query.val.drop start.val = octet :: query.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons valid, found]
    by_cases amp : octet = 38#u8
    · refine ⟨start, equals, ?_, by simp [formChunk, suffix, amp], valid.le, ?_⟩
      · rw [signature.query.next_pair_loop.eq_1]
        simp [within, read, amp]
      · simp only [suffix, amp, formChunk, bne_self_eq_false, List.takeWhile_cons, Bool.false_eq_true,
          ite_false, formName, List.takeWhile_nil, List.length_nil, Nat.lt_irrefl]
        split <;> first | assumption | rfl
    · have max := Slice.length_ineq query
      obtain ⟨next, increment, step⟩ :=
        returns (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = start.val + 1 := step
      let seen := if octet = 61#u8 ∧ equals = Slice.len query then start else equals
      obtain ⟨stop, located, run, stopVal, limit, location⟩ := ih next seen (by omega) (by omega)
      have tailChunk : formChunk (query.val.drop start.val) = octet :: formChunk (query.val.drop next.val) := by
        simp [formChunk, suffix, nextVal, amp]
      refine ⟨stop, located, ?_, ?_, limit, ?_⟩
      · rw [signature.query.next_pair_loop.eq_1]
        by_cases eq : octet = 61#u8 <;> by_cases fresh : equals = Slice.len query <;>
          simpa [within, read, amp, eq, fresh, increment, seen] using run
      · rw [tailChunk, stopVal, List.length_cons, nextVal]
        omega
      · have sentinel : equals = Slice.len query ↔ equals.val = query.val.length := by
          constructor
          · intro equal
            simp [equal]
          · intro equal
            apply UScalar.eq_imp
            simpa using equal
        rw [tailChunk, location]
        by_cases eq : octet = 61#u8
        · by_cases fresh : equals = Slice.len query
          · simp [seen, eq, fresh, formName, Nat.ne_of_lt valid]
          · simp [seen, eq, fresh, show equals.val ≠ query.val.length from fun h => fresh (sentinel.mpr h)]
        · by_cases fresh : equals.val = query.val.length
          · simp [seen, eq, fresh, formName, nextVal, Nat.add_assoc, Nat.add_comm 1]
          · simp [seen, eq, fresh]

/-- The translated query scanner returns exactly the bounds for the next
    ampersand-delimited chunk and the first equals sign within that chunk. An
    empty chunk has equal start and end offsets and the caller skips it. -/
theorem next_query_pair_refines (query : Slice U8) (start : Usize) (valid : start.val ≤ query.val.length) :
    let chunk := formChunk (query.val.drop start.val)
    let nameBytes := formName chunk
    ∃ pair, signature.query.next_pair query start = .ok pair ∧
      pair.end.val = start.val + chunk.length ∧ pair.end.val ≤ query.val.length ∧
      pair.equals.val = start.val + nameBytes.length ∧
      pair.value.val = start.val + nameBytes.length + (if nameBytes.length < chunk.length then 1 else 0) := by
  let chunk := formChunk (query.val.drop start.val)
  let nameBytes := formName chunk
  obtain ⟨stop, found, run, stopped, limit, located⟩ :=
    form_scan query (query.val.length - start.val) start (Slice.len query) valid rfl
  have stopVal : stop.val = start.val + chunk.length := stopped
  have foundVal : found.val = (if nameBytes.length < chunk.length then start.val + nameBytes.length else query.val.length) := by
    simpa [chunk, nameBytes] using located
  by_cases separated : nameBytes.length < chunk.length
  · simp only [ite_eq_left separated] at foundVal
    have foundInBounds : found.val < query.val.length := by omega
    have delimiter : found ≠ Slice.len query := by
      intro eq
      have same := congrArg (fun (i : Usize) => i.val) eq
      simp at same
      omega
    have max := Slice.length_ineq query
    obtain ⟨value, increment, step⟩ := returns (Usize.add_spec (x := found) (y := 1#usize) (by scalar_tac))
    refine ⟨⟨found, value, stop⟩, by simp [signature.query.next_pair, run, delimiter, increment], stopped, limit,
      foundVal, ?_⟩
    simpa [chunk, nameBytes, separated, foundVal] using step
  · simp only [ite_eq_right separated] at foundVal
    have sentinel : found = Slice.len query := by
      apply UScalar.eq_imp
      simpa using foundVal
    have equal : nameBytes.length = chunk.length := Nat.le_antisymm (form_name_bound chunk) (by omega)
    refine ⟨⟨stop, stop, stop⟩, by simp [signature.query.next_pair, run, sentinel], stopped, limit, ?_, ?_⟩
    · simpa [chunk, nameBytes, equal] using stopVal
    · simpa [chunk, nameBytes, separated, equal] using stopVal

/-- The spans selected by the translated scanner contain the raw name and
    value specified by the form parser before percent and UTF-8 decoding. -/
theorem next_query_pair_slices (query : Slice U8) (start : Usize) (valid : start.val ≤ query.val.length) :
    let suffix := query.val.drop start.val
    let chunk := formChunk suffix
    let nameBytes := formName chunk
    let skip := if nameBytes.length < chunk.length then 1 else 0
    ∃ pair, signature.query.next_pair query start = .ok pair ∧
      query.val.slice start.val pair.equals.val = nameBytes ∧
      query.val.slice pair.value.val pair.end.val = chunk.drop (nameBytes.length + skip) := by
  let suffix := query.val.drop start.val
  let chunk := formChunk suffix
  let nameBytes := formName chunk
  let skip := if nameBytes.length < chunk.length then 1 else 0
  obtain ⟨pair, run, atEnd, _, atEquals, atValue⟩ := next_query_pair_refines query start valid
  have endOffset : pair.end.val = start.val + chunk.length := atEnd
  have nameOffset : pair.equals.val = start.val + nameBytes.length := atEquals
  have valueOffset : pair.value.val = start.val + (nameBytes.length + skip) := by
    rw [← Nat.add_assoc]
    exact atValue
  have chunkPrefix : chunk <+: suffix := List.takeWhile_prefix _
  have namePrefix : nameBytes <+: suffix := (List.takeWhile_prefix _).trans chunkPrefix
  refine ⟨pair, run, ?_, ?_⟩
  · change suffix.take (pair.equals.val - start.val) = nameBytes
    rw [nameOffset, Nat.add_sub_cancel_left]
    obtain ⟨rest, split⟩ := namePrefix
    rw [← split, List.take_append_length]
  · have chunkTake : suffix.take chunk.length = chunk := by
      obtain ⟨rest, split⟩ := chunkPrefix
      rw [← split, List.take_append_length]
    change (query.val.drop pair.value.val).take (pair.end.val - pair.value.val) =
      chunk.drop (nameBytes.length + skip)
    rw [valueOffset, endOffset, Nat.add_sub_add_left, ← List.drop_drop, ← List.drop_take]
    change (suffix.take chunk.length).drop (nameBytes.length + skip) = _
    rw [chunkTake]

end HttpsigInterface

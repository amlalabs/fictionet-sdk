module

public import HttpsigProofs.Lemmas.QueryEncoding
public import HttpsigProofs.Lemmas.SignatureBuffer
public import FictionetProtoHttpsig.Groups.signature_query_to_hex
import all HttpsigProofs.Lemmas.QueryEncoding
public import FictionetProtoHttpsig.Groups.signature_query_encoded_prefix_loop
public import FictionetProtoHttpsig.Groups.signature_query_write_unit_loop
import all FictionetProtoHttpsig.Groups.signature_query_encoded_prefix_loop
import all FictionetProtoHttpsig.Groups.signature_query_to_hex
import all FictionetProtoHttpsig.Groups.signature_query_unchanged
import all FictionetProtoHttpsig.Groups.signature_query_write_unit_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

theorem query_unescaped_refines (byte : U8) :
    signature.query.unchanged byte = .ok (SignatureBase.formUnescaped (queryByte byte)) := by
  unfold SignatureBase.formUnescaped
  rw [query_byte_val]
  simp only [signature.query.unchanged]
  split <;> (repeat' split) <;> (first | rfl | congr 1)
  all_goals scalar_tac_preprocess
  all_goals simp_all [show ((42#8#uscalar : U8).val) = 42 by rfl,
    show ((45#8#uscalar : U8).val) = 45 by rfl, show ((46#8#uscalar : U8).val) = 46 by rfl,
    show ((95#8#uscalar : U8).val) = 95 by rfl]

/-- The translated nibble writer emits the corresponding uppercase hex
    digit for the whole four-bit domain. -/
theorem query_upper_hex_refines (nibble : U8) (within : nibble.val < 16) :
    ∃ digit, signature.query.to_hex nibble = .ok digit ∧
      digit.val = SignatureBase.upperHexValue nibble.val := by
  have positive : 0#u8 ≤ nibble := by scalar_tac
  by_cases decimal : nibble.val < 10
  · obtain ⟨digit, run, value⟩ := returns (U8.add_spec (x := 48#u8) (y := nibble) (by scalar_tac))
    have digitRange : nibble ≤ 9#u8 := by scalar_tac
    exact ⟨digit, by simp [signature.query.to_hex, positive, digitRange, run], by
      rw [SignatureBase.upperHexValue, ite_eq_left decimal]
      scalar_tac⟩
  · obtain ⟨offset, sub, offsetVal⟩ := returns (U8.sub_spec (x := nibble) (y := 10#u8) (by scalar_tac))
    obtain ⟨digit, run, value⟩ := returns (U8.add_spec (x := 65#u8) (y := offset) (by scalar_tac))
    have letter : ¬ nibble ≤ 9#u8 := by scalar_tac
    exact ⟨digit, by simp [signature.query.to_hex, positive, letter, sub, run], by
      rw [SignatureBase.upperHexValue, ite_eq_right decimal]
      scalar_tac⟩

def encodedQueryOctets (input : List U8) : List U8 :=
  input.flatMap fun byte => (SignatureBase.encodeFormByte (queryByte byte)).map queryOctet

theorem encoded_query_octets_bound (input : List U8) : (encodedQueryOctets input).length ≤ 3 * input.length := by
  induction input with
  | nil => exact Nat.le_refl _
  | cons byte rest bound =>
    change (((SignatureBase.encodeFormByte (queryByte byte)).map queryOctet) ++
      encodedQueryOctets rest).length ≤ _
    simp only [List.length_append, List.length_map, List.length_cons, SignatureBase.encodeFormByte]
    split <;> (simp only [List.length_cons, List.length_nil]; omega)

private theorem escaped_query_octet (byte : U8)
    (escape : SignatureBase.formUnescaped (queryByte byte) = false) :
    ∃ high highDigit lowDigit, (byte >>> 4#i32) = .ok high ∧
      signature.query.to_hex high = .ok highDigit ∧
      signature.query.to_hex (byte &&& 15#u8) = .ok lowDigit ∧
      (SignatureBase.encodeFormByte (queryByte byte)).map queryOctet = [37#u8, highDigit, lowDigit] := by
  obtain ⟨high, shift, highVal, _⟩ := returns (U8.ShiftRight_IScalar_spec byte (4#i32) (by decide) (by decide))
  have digitHigh : high.val = byte.val / 16 := by rw [highVal]; exact Nat.shiftRight_eq_div_pow _ 4
  have digitLow : (byte &&& 15#u8).val = byte.val % 16 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod byte.val 4
  have hiSmall : high.val < 16 := by rw [digitHigh]; scalar_tac
  have loSmall : (byte &&& 15#u8).val < 16 := by rw [digitLow]; omega
  obtain ⟨highDigit, writeHigh, highValue⟩ := query_upper_hex_refines high hiSmall
  obtain ⟨lowDigit, writeLow, lowValue⟩ := query_upper_hex_refines (byte &&& 15#u8) loSmall
  refine ⟨high, highDigit, lowDigit, shift, writeHigh, writeLow, ?_⟩
  rw [digitHigh] at highValue
  rw [digitLow] at lowValue
  simp only [SignatureBase.encodeFormByte, escape, Bool.false_eq_true, ite_false, query_byte_val,
    ← highValue, ← lowValue, List.map_cons, List.map_nil]
  change [queryOctet 37, queryOctet (queryByte highDigit), queryOctet (queryByte lowDigit)] = _
  rw [query_octet_byte, query_octet_byte]
  rfl

private theorem write_unit_loop_refines (bytes : Slice U8) (input : List U8) :
    ∀ (index pos : Usize) (out : Slice U8), bytes.val.drop index.val = input →
      pos.val + (encodedQueryOctets input).length ≤ out.val.length →
      ∃ final stop, signature.query.write_unit_loop bytes out pos index = .ok (.Ok (), final, stop) ∧
        stop.val = pos.val + (encodedQueryOctets input).length ∧
        OutputAt out final pos.val (encodedQueryOctets input) := by
  induction input with
  | nil =>
    intro index pos out suffix _
    have past := List.drop_eq_nil_iff.mp suffix
    have atEnd : ¬ index < Slice.len bytes := by simpa using Nat.not_lt_of_ge past
    exact ⟨out, pos, by rw [signature.query.write_unit_loop]; simp [atEnd], rfl, outputAt_empty out _⟩
  | cons byte rest ih =>
    intro index pos out suffix room
    let encoded := (SignatureBase.encodeFormByte (queryByte byte)).map queryOctet
    let tail := encodedQueryOctets rest
    have shape : encodedQueryOctets (byte :: rest) = encoded ++ tail := rfl
    rw [shape, List.length_append] at room
    obtain ⟨next, inc, _, _, tailInput⟩ := advance_input bytes index byte rest suffix
    have active : index < Slice.len bytes := by
      change index.val < bytes.val.length
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at suffix
    have byteRead := raw_byte_at bytes index byte rest suffix
    have branch : core.result.Result.Insts.CoreOpsTry.branch (.Ok (E := signature.Error) ()) =
        .ok (.Continue ()) := by
      obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec
        (E := signature.Error) ())
      exact run
    have appendRefines (payload : Slice U8) (eq : payload.val = encoded) :
        ∃ mid endPos final stop, signature.append out pos payload = .ok (.Ok (), mid, endPos) ∧
          signature.query.write_unit_loop bytes mid endPos next = .ok (.Ok (), final, stop) ∧
          stop.val = pos.val + (encodedQueryOctets (byte :: rest)).length ∧
          OutputAt out final pos.val (encodedQueryOctets (byte :: rest)) := by
      obtain ⟨mid, endPos, wrote, posEq, layout⟩ :=
        signature_append_refines out payload pos (by rw [eq]; omega)
      rw [eq] at posEq layout
      have left : endPos.val + tail.length ≤ mid.val.length := by rw [posEq, layout.1]; omega
      obtain ⟨final, stop, run, size, placed⟩ := ih next endPos mid tailInput left
      change stop.val = endPos.val + tail.length at size
      refine ⟨mid, endPos, final, stop, wrote, run, ?_, ?_⟩
      · rw [shape, List.length_append, size, posEq]; omega
      · rw [shape]
        exact outputAt_append layout (posEq ▸ placed)
    cases escape : SignatureBase.formUnescaped (queryByte byte) with
    | true =>
      have encodedOne : encoded = [byte] := by
        simp [encoded, SignatureBase.encodeFormByte, escape, query_octet_byte]
      let payload := Array.to_slice (Array.make 1#usize [byte])
      obtain ⟨mid, endPos, final, stop, wrote, run, size, layout⟩ :=
        appendRefines payload (by rw [encodedOne]; rfl)
      refine ⟨final, stop, ?_, size, layout⟩
      rw [signature.query.write_unit_loop]
      simp [active, byteRead, query_unescaped_refines, escape, payload, lift, wrote, branch, inc, run]
    | false =>
      obtain ⟨high, hi, lo, shifted, encodedHi, encodedLo, escaped⟩ := escaped_query_octet byte escape
      let payload := Array.to_slice (Array.make 3#usize [37#u8, hi, lo])
      obtain ⟨mid, endPos, final, stop, wrote, run, size, layout⟩ :=
        appendRefines payload (by rw [show encoded = _ from escaped]; rfl)
      refine ⟨final, stop, ?_, size, layout⟩
      rw [signature.query.write_unit_loop]
      simp [active, byteRead, query_unescaped_refines, escape, shifted, encodedHi, encodedLo,
        payload, lift, wrote, branch, inc, run]

/-- The translated cursor writer copies unescaped octets and writes `%HH`
    for all others. Every octet outside the written extent is preserved. -/
theorem query_write_unit_refines (input out : Slice U8) (pos : Usize)
    (room : pos.val + (encodedQueryOctets input.val).length ≤ out.val.length) :
    ∃ final stop, signature.query.write_unit input out pos = .ok (.Ok (), final, stop) ∧
      stop.val = pos.val + (encodedQueryOctets input.val).length ∧
      OutputAt out final pos.val (encodedQueryOctets input.val) :=
  write_unit_loop_refines input input.val 0#usize pos out (by simp) room

/-- Exact comparator result at a caller's current encoded-name cursor. -/
def QueryPrefixMatches (encoded : Slice U8) (pos : Usize) (bytes : List U8)
    (result : Result (core.result.Result Usize signature.Error)) : Prop :=
  let wanted := encodedQueryOctets bytes
  if wanted <+: encoded.val.drop pos.val then
    ∃ stop, result = .ok (.Ok stop) ∧ stop.val = pos.val + wanted.length
  else result = .ok (.Err .Invalid)

private theorem prefix_append_cancel (head left right : List U8) :
    head ++ left <+: head ++ right ↔ left <+: right := by
  constructor
  · rintro ⟨tail, same⟩
    exact ⟨tail, (List.append_right_inj head).mp (by simpa [List.append_assoc] using same)⟩
  · rintro ⟨tail, rfl⟩
    exact ⟨tail, List.append_assoc _ _ _⟩

private theorem prefix_prepend (encoded : Slice U8) (pos next : Usize) (head : U8) (rest segment : List U8)
    (value : (SignatureBase.encodeFormByte (queryByte head)).map queryOctet = segment)
    (input : encoded.val.drop pos.val = segment ++ encoded.val.drop next.val)
    (advance : next.val = pos.val + segment.length)
    {result : Result (core.result.Result Usize signature.Error)}
    (agrees : QueryPrefixMatches encoded next rest result) :
    QueryPrefixMatches encoded pos (head :: rest) result := by
  have shape : encodedQueryOctets (head :: rest) = segment ++ encodedQueryOctets rest := by
    change (SignatureBase.encodeFormByte (queryByte head)).map queryOctet ++ encodedQueryOctets rest = _
    rw [value]
  simp only [QueryPrefixMatches, shape, input, prefix_append_cancel, List.length_append] at ⊢
  unfold QueryPrefixMatches at agrees
  by_cases good : encodedQueryOctets rest <+: encoded.val.drop next.val
  · rw [ite_eq_left good] at agrees ⊢
    obtain ⟨stop, written, exactLen⟩ := agrees
    exact ⟨stop, written, by omega⟩
  · rw [ite_eq_right good] at agrees ⊢
    exact agrees

private theorem prefix_reject (encoded : Slice U8) (pos : Usize) (head : U8) (rest segment : List U8)
    (value : (SignatureBase.encodeFormByte (queryByte head)).map queryOctet = segment)
    (different : ¬ segment <+: encoded.val.drop pos.val) :
    QueryPrefixMatches encoded pos (head :: rest) (.ok (.Err .Invalid)) := by
  have shape : encodedQueryOctets (head :: rest) = segment ++ encodedQueryOctets rest := by
    change (SignatureBase.encodeFormByte (queryByte head)).map queryOctet ++ encodedQueryOctets rest = _
    rw [value]
  have mismatch : ¬ encodedQueryOctets (head :: rest) <+: encoded.val.drop pos.val := by
    rw [shape]
    rintro ⟨tail, found⟩
    exact different ⟨encodedQueryOctets rest ++ tail, (List.append_assoc _ _ _).symm.trans found⟩
  simp [QueryPrefixMatches, mismatch]

private theorem next_match_index (encoded : Slice U8) (pos : Usize) (width : Usize)
    (fits : pos.val + width.val ≤ encoded.val.length) :
    ∃ next : Usize, (pos + width) = Result.ok next ∧
      next.val = pos.val + width.val ∧ next.val ≤ encoded.val.length := by
  obtain ⟨next, run, value⟩ := returns (Usize.add_spec (x := pos) (y := width)
    (fits.trans (Slice.length_ineq encoded)))
  exact ⟨next, run, value, by omega⟩

private theorem prefix_three_bytes (wire : List U8) (room : 3 ≤ wire.length) :
    ∃ first second third rest, wire = first :: second :: third :: rest := by
  cases wire with
  | nil => simp at room
  | cons first rest =>
    cases rest with
    | nil => simp at room
    | cons second rest =>
      cases rest with
      | nil => simp at room
      | cons third rest => exact ⟨first, second, third, rest, rfl⟩

private theorem compare_prefix_loop (encoded bytes : Slice U8) (input : List U8) :
    ∀ (index pos : Usize), bytes.val.drop index.val = input → pos.val ≤ encoded.val.length →
      QueryPrefixMatches encoded pos input (signature.query.encoded_prefix_loop encoded bytes index pos) := by
  induction input with
  | nil =>
    intro index pos suffix bound
    have past := List.drop_eq_nil_iff.mp suffix
    have atEnd : ¬ index < Slice.len bytes := by simpa using Nat.not_lt_of_ge past
    rw [signature.query.encoded_prefix_loop]
    simp [atEnd, QueryPrefixMatches, encodedQueryOctets]
  | cons byte rest ih =>
    intro index pos suffix bound
    have source := raw_byte_at bytes index byte rest suffix
    have reading : index < Slice.len bytes := by
      change index.val < bytes.val.length
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at suffix
    obtain ⟨nextIndex, incIndex, _, _, tailInput⟩ := advance_input bytes index byte rest suffix
    cases escape : SignatureBase.formUnescaped (queryByte byte) with
    | true =>
      have unescaped : (SignatureBase.encodeFormByte (queryByte byte)).map queryOctet = [byte] := by
        simp [SignatureBase.encodeFormByte, escape, query_octet_byte]
      cases wire : encoded.val.drop pos.val with
      | nil =>
        have ended : pos = Slice.len encoded := by
          have past := List.drop_eq_nil_iff.mp wire
          apply UScalar.eq_imp
          simpa using Nat.le_antisymm bound past
        rw [signature.query.encoded_prefix_loop]
        simp only [ite_eq_left reading, source, bind_ok, query_unescaped_refines, escape, ite_true, ended]
        apply prefix_reject _ _ _ _ _ unescaped
        simp
      | cons actual tail =>
        have atByte := raw_byte_at encoded pos actual tail wire
        obtain ⟨nextPos, incPos, size, nextBound, remains⟩ := advance_input encoded pos actual tail wire
        have beforeEnd : pos ≠ Slice.len encoded := by
          intro ended
          simp [ended] at wire
        by_cases equal : actual = byte
        · subst actual
          rw [signature.query.encoded_prefix_loop]
          simp only [ite_eq_left reading, source, bind_ok, query_unescaped_refines, escape, ite_true,
            ite_eq_right beforeEnd, atByte, bne_self_eq_false, Bool.false_eq_true, ite_false, incPos, incIndex]
          exact prefix_prepend encoded pos nextPos byte rest [byte] unescaped (by rw [wire, remains]; rfl)
            size (ih nextIndex nextPos tailInput nextBound)
        · rw [signature.query.encoded_prefix_loop]
          have differs : actual.val ≠ byte.val := fun eq => equal (UScalar.eq_imp _ _ eq)
          simp [reading, source, query_unescaped_refines, escape, beforeEnd, atByte, differs]
          apply prefix_reject _ _ _ _ _ unescaped
          rw [wire]
          rintro ⟨other, same⟩
          exact equal (List.cons.inj same).1.symm
    | false =>
      obtain ⟨high, hi, lo, shifted, encodeHi, encodeLo, escaped⟩ := escaped_query_octet byte escape
      let wire := encoded.val.drop pos.val
      obtain ⟨available, subtract, amount⟩ := returns
        (Usize.sub_spec (x := Slice.len encoded) (y := pos) (by simpa using bound))
      have capacity : available.val = wire.length := by simp [wire, amount.1]
      by_cases short : available.val < 3
      · rw [signature.query.encoded_prefix_loop]
        simp [reading, source, query_unescaped_refines, escape, subtract, short]
        apply prefix_reject _ _ _ _ _ escaped
        intro matched
        have size := matched.length_le
        change 3 ≤ wire.length at size
        omega
      · obtain ⟨x, y, z, remainder, pieces⟩ := prefix_three_bytes wire (by omega)
        have inputEq : encoded.val.drop pos.val = x :: y :: z :: remainder := pieces
        have readFirst := raw_byte_at encoded pos x (y :: z :: remainder) inputEq
        obtain ⟨one, addOne, oneVal, _, afterOne⟩ := advance_input encoded pos x (y :: z :: remainder) inputEq
        obtain ⟨two, _, twoVal, _, afterTwo⟩ := advance_input encoded one y (z :: remainder) afterOne
        obtain ⟨three, _, threeVal, endBound, afterThree⟩ := advance_input encoded two z remainder afterTwo
        obtain ⟨two', addTwo, twoEq, _⟩ := next_match_index encoded pos 2#usize (by scalar_tac)
        obtain ⟨three', addThree, threeEq, _⟩ := next_match_index encoded pos 3#usize (by scalar_tac)
        have second : two' = two := by apply UScalar.eq_imp; scalar_tac
        have third : three' = three := by apply UScalar.eq_imp; scalar_tac
        subst two'
        subst three'
        have readSecond := raw_byte_at encoded one y (z :: remainder) afterOne
        have readThird := raw_byte_at encoded two z remainder afterTwo
        by_cases matchFirst : x.val = 37 <;> by_cases matchSecond : y.val = hi.val <;>
          by_cases matchThird : z.val = lo.val
        · have eqFirst : x = 37#u8 := by apply UScalar.eq_imp; exact matchFirst
          have eqSecond : y = hi := by apply UScalar.eq_imp; exact matchSecond
          have eqThird : z = lo := by apply UScalar.eq_imp; exact matchThird
          subst x y z
          rw [signature.query.encoded_prefix_loop]
          simp [reading, source, query_unescaped_refines, escape, subtract, short, readFirst,
            addOne, readSecond, shifted, encodeHi, addTwo, readThird, lift, encodeLo, addThree, incIndex]
          exact prefix_prepend encoded pos three byte rest [37#u8, hi, lo] escaped
            (by rw [inputEq, afterThree]; rfl) (by scalar_tac) (ih nextIndex three tailInput endBound)
        all_goals
          rw [signature.query.encoded_prefix_loop]
          simp_all [query_unescaped_refines, lift, Nat.not_lt_of_ge]
          apply prefix_reject _ _ _ _ _ escaped
          rw [inputEq]
          rintro ⟨other, same⟩
          have firstEq := (List.cons.inj same).1
          have secondEq := (List.cons.inj (List.cons.inj same).2).1
          have thirdEq := (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).1
          first
          | exact matchFirst (congrArg UScalar.val firstEq.symm)
          | exact matchSecond (congrArg UScalar.val secondEq.symm)
          | exact matchThird (congrArg UScalar.val thirdEq.symm)

/-- The translated comparator reads exactly the canonical encoded prefix.
    It reports Invalid for a mismatch or a name that ends too early. -/
theorem query_encoded_prefix_refines (encoded bytes : Slice U8) (pos : Usize)
    (bound : pos.val ≤ encoded.val.length) :
    QueryPrefixMatches encoded pos bytes.val (signature.query.encoded_prefix encoded pos bytes) :=
  compare_prefix_loop encoded bytes bytes.val 0#usize pos (by simp) bound

end HttpsigInterface

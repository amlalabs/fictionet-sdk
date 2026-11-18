module

public import HttpsigInterface.Copy
public import HttpsigInterface.Lexical
public import FictionetProtoHttpsig.Groups.sf_serialize_write_bare
public import FictionetProtoHttpsig.Groups.sf_Span_of
import all HttpsigInterface.ByteSequenceDecode
import all HttpsigInterface.ByteSequence

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private def closingBytes (rest : Nat) : List U8 :=
  if rest = 2 then [61#u8, 61#u8, 58#u8]
  else if rest = 3 then [61#u8, 58#u8]
  else [58#u8]

private def OutputAt (out result : Slice U8) (start : Nat) (bytes : List U8) : Prop :=
  result.val.length = out.val.length ∧
    ∀ pos, result.val[pos]? = if start ≤ pos ∧ pos < start + bytes.length
      then bytes[pos - start]? else out.val[pos]?

private theorem push_output (writer : sf.payload.Writer) (out : Slice U8) (byte : U8)
    (room : writer.at.val < out.val.length) :
    ∃ next result, sf.payload.Writer.push writer out byte = .ok (.Ok (), next, result) ∧
      next.at.val = writer.at.val + 1 ∧ OutputAt out result writer.at.val [byte] := by
  have step := write_byte_capacity writer out byte
  rw [ite_eq_left room] at step
  obtain ⟨next, result, run, cursor, _, len, eq⟩ := step
  refine ⟨next, result, run, cursor, len, ?_⟩
  intro pos
  rw [eq]
  by_cases here : pos = writer.at.val
  · subst pos
    simp [List.getElem?_set_self room]
  · have outside : ¬(writer.at.val ≤ pos ∧ pos < writer.at.val + [byte].length) := by
      simp
      omega
    rw [List.getElem?_set_ne (Ne.symm here), ite_eq_right outside]

private theorem finish_base64_writes (writer : sf.payload.Writer) (out : Slice U8) (rest : Usize)
    (valid : rest.val = 0 ∨ rest.val = 2 ∨ rest.val = 3)
    (room : writer.at.val + (closingBytes rest.val).length ≤ out.val.length) :
    ∃ next result, sf.payload.finish_base64 writer out rest = .ok (.Ok (), next, result) ∧
      next.at.val = writer.at.val + (closingBytes rest.val).length ∧
      OutputAt out result writer.at.val (closingBytes rest.val) := by
  rcases valid with zero | two | three
  · have fits : writer.at.val < out.val.length := by simp [closingBytes, zero] at room; omega
    obtain ⟨next, result, run, cursor, layout⟩ := push_output writer out 58#u8 fits
    exact ⟨next, result, by simpa [sf.payload.finish_base64, zero] using run,
      by simpa [closingBytes, zero] using cursor, by simpa [closingBytes, zero] using layout⟩
  · let pad := Array.to_slice (Array.make 3#usize [61#u8, 61#u8, 58#u8])
    have eq : pad.val = closingBytes rest.val := by
      rw [closingBytes, ite_eq_left two]
      rfl
    have fits : writer.at.val + pad.val.length ≤ out.val.length := by rwa [eq]
    have copied := copy_capacity writer out pad (by omega)
    rw [ite_eq_left fits] at copied
    obtain ⟨next, result, run, cursor, _, len, write⟩ := copied
    refine ⟨next, result, ?_, by simpa [eq] using cursor, len, by simpa [eq] using write⟩
    simp [sf.payload.finish_base64, two, lift]
    exact run
  · let pad := Array.to_slice (Array.make 2#usize [61#u8, 58#u8])
    have eq : pad.val = closingBytes rest.val := by
      simp [closingBytes, three]
      rfl
    have fits : writer.at.val + pad.val.length ≤ out.val.length := by rwa [eq]
    have copied := copy_capacity writer out pad (by omega)
    rw [ite_eq_left fits] at copied
    obtain ⟨next, result, run, cursor, _, len, write⟩ := copied
    refine ⟨next, result, ?_, by simpa [eq] using cursor, len, by simpa [eq] using write⟩
    simp [sf.payload.finish_base64, three, lift]
    exact run

private theorem alphabet_index (index : Usize) (bound : index.val < 64) :
    ∃ byte, Array.index_usize sf.payload.BASE64 index = .ok byte ∧
      charOf byte = StructuredFields.base64Char index.val := by
  obtain ⟨byte, run, indexed⟩ := returns (Array.index_usize_spec sf.payload.BASE64 index (by simpa))
  refine ⟨byte, run, ?_⟩
  rw [indexed]
  let chars := sf.payload.BASE64.val
  have checked : ∀ i : Fin 64, charOf chars[i.val]! = StructuredFields.base64Char i.val := by
    change ∀ i : Fin 64, charOf sf.payload.BASE64.val[i.val]! = StructuredFields.base64Char i.val
    simp only [sf.payload.BASE64]
    decide +kernel
  let i : Fin 64 := ⟨index.val, bound⟩
  have within : index.val < sf.payload.BASE64.val.length := by simpa using bound
  have verified := checked i
  change charOf sf.payload.BASE64.val[index.val]! = StructuredFields.base64Char index.val at verified
  rw [getElem!_pos sf.payload.BASE64.val index.val within] at verified
  exact verified

private def cleanDigit (rest value : Nat) : Nat :=
  if rest = 2 then value / 16 * 16
  else if rest = 3 then value / 4 * 4
  else value

private def cleanDigits (rest : Nat) : List Nat → List Char
  | [] => []
  | [digit] => [StructuredFields.base64Char (cleanDigit rest digit)]
  | digit :: next :: more => StructuredFields.base64Char digit :: cleanDigits rest (next :: more)

private def paddingChars (rest : Nat) : List Char :=
  if rest = 2 then ['=', '='] else if rest = 3 then ['='] else []

private def canonicalBody (digits : List Nat) : List Char :=
  cleanDigits (digits.length % 4) digits ++ paddingChars (digits.length % 4)

private theorem canonicalBody_four (a b c d : Nat) (tail : List Nat) :
    canonicalBody (a :: b :: c :: d :: tail) =
      StructuredFields.base64Char a :: StructuredFields.base64Char b ::
      StructuredFields.base64Char c :: StructuredFields.base64Char d :: canonicalBody tail := by
  have rem : (a :: b :: c :: d :: tail).length % 4 = tail.length % 4 := by simp; omega
  unfold canonicalBody
  rw [rem]
  cases tail <;> simp [cleanDigits, cleanDigit, paddingChars]

private theorem encode_byte1_nat (a b : Nat) (ha : a < 64) (hb : b < 64) :
    (StructuredFields.byte1 a b).toNat = a * 4 + b / 16 := by
  change (a * 4 + b / 16) % 256 = _
  apply Nat.mod_eq_of_lt
  omega

private theorem encode_byte2_nat (b c : Nat) (hc : c < 64) :
    (StructuredFields.byte2 b c).toNat = b % 16 * 16 + c / 4 := by
  change (b % 16 * 16 + c / 4) % 256 = _
  apply Nat.mod_eq_of_lt
  omega

private theorem encode_byte3_nat (c d : Nat) (hd : d < 64) :
    (StructuredFields.byte3 c d).toNat = c % 4 * 64 + d := by
  change (c % 4 * 64 + d) % 256 = _
  apply Nat.mod_eq_of_lt
  omega

private theorem sextet_lt64 (c : Char) (n : Nat) (decoded : StructuredFields.sextet c = some n) :
    n < 64 := by
  unfold StructuredFields.sextet at decoded
  split at decoded
  · rename_i range
    simp only [Bool.and_eq_true, decide_eq_true_eq] at range
    obtain ⟨low, high⟩ := range
    change 65 ≤ c.toNat at low
    change c.toNat ≤ 90 at high
    simp only [Option.some.injEq, show 'A'.toNat = 65 from rfl] at decoded
    omega
  · split at decoded
    · rename_i range
      simp only [StructuredFields.lower, Bool.and_eq_true, decide_eq_true_eq] at range
      obtain ⟨low, high⟩ := range
      change 97 ≤ c.toNat at low
      change c.toNat ≤ 122 at high
      simp only [Option.some.injEq, show 'a'.toNat = 97 from rfl] at decoded
      omega
    · split at decoded
      · rename_i range
        simp only [StructuredFields.digits, Bool.and_eq_true, decide_eq_true_eq] at range
        obtain ⟨low, high⟩ := range
        change 48 ≤ c.toNat at low
        change c.toNat ≤ 57 at high
        simp only [Option.some.injEq, show '0'.toNat = 48 from rfl] at decoded
        omega
      · split at decoded
        · simp_all
        · split at decoded <;> simp_all

private theorem canonical_two_digits (a b : Nat) (ha : a < 64) (hb : b < 64) :
    StructuredFields.encode64 [StructuredFields.byte1 a b] = canonicalBody [a, b] := by
  rw [StructuredFields.encode64.eq_2, encode_byte1_nat a b ha hb]
  have h1 : (a * 4 + b / 16) / 4 = a := by omega
  have h2 : (a * 4 + b / 16) % 4 * 16 = b / 16 * 16 := by omega
  rw [h1, h2]
  rfl

private theorem canonical_three_digits (a b c : Nat) (ha : a < 64) (hb : b < 64) (hc : c < 64) :
    StructuredFields.encode64 [StructuredFields.byte1 a b, StructuredFields.byte2 b c] =
      canonicalBody [a, b, c] := by
  rw [StructuredFields.encode64.eq_3, encode_byte1_nat a b ha hb, encode_byte2_nat b c hc]
  have h1 : (a * 4 + b / 16) / 4 = a := by omega
  have h2 : (a * 4 + b / 16) % 4 * 16 + (b % 16 * 16 + c / 4) / 16 = b := by omega
  have h3 : (b % 16 * 16 + c / 4) % 16 * 4 = c / 4 * 4 := by omega
  rw [h1, h2, h3]
  rfl

private theorem canonical_four_digits (a b c d : Nat) (tail : List UInt8)
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    StructuredFields.encode64
      (StructuredFields.byte1 a b :: StructuredFields.byte2 b c :: StructuredFields.byte3 c d :: tail) =
      StructuredFields.base64Char a :: StructuredFields.base64Char b ::
      StructuredFields.base64Char c :: StructuredFields.base64Char d :: StructuredFields.encode64 tail := by
  rw [StructuredFields.encode64.eq_4, encode_byte1_nat a b ha hb,
    encode_byte2_nat b c hc, encode_byte3_nat c d hd]
  have h1 : (a * 4 + b / 16) / 4 = a := by omega
  have h2 : (a * 4 + b / 16) % 4 * 16 + (b % 16 * 16 + c / 4) / 16 = b := by omega
  have h3 : (b % 16 * 16 + c / 4) % 16 * 4 + (c % 4 * 64 + d) / 64 = c := by omega
  have h4 : (c % 4 * 64 + d) % 64 = d := by omega
  rw [h1, h2, h3, h4]

private theorem decoded_canonical_body (wire : List Char) :
    ∀ value, StructuredFields.decode64 wire = some value →
      StructuredFields.encode64 value = canonicalBody (wire.filterMap StructuredFields.sextet) := by
  fun_induction StructuredFields.decode64 wire
  case case1 =>
    intro value h
    cases h
    rfl
  case case2 a b =>
    intro value h
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [ha, hb] at h ⊢
    subst value
    exact canonical_two_digits _ _ (sextet_lt64 _ _ ha) (sextet_lt64 _ _ hb)
  case case3 a b =>
    intro value h
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [ha, hb, show StructuredFields.sextet '=' = none from rfl] at h ⊢
    subst value
    exact canonical_two_digits _ _ (sextet_lt64 _ _ ha) (sextet_lt64 _ _ hb)
  case case4 a b =>
    intro value h
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [ha, hb, show StructuredFields.sextet '=' = none from rfl] at h ⊢
    subst value
    exact canonical_two_digits _ _ (sextet_lt64 _ _ ha) (sextet_lt64 _ _ hb)
  case case5 a b c _ =>
    intro value h
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;> simp [ha, hb, hc] at h ⊢
    subst value
    exact canonical_three_digits _ _ _ (sextet_lt64 _ _ ha) (sextet_lt64 _ _ hb) (sextet_lt64 _ _ hc)
  case case6 a b c _ =>
    intro value h
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;>
      simp [ha, hb, hc, show StructuredFields.sextet '=' = none from rfl] at h ⊢
    subst value
    exact canonical_three_digits _ _ _ (sextet_lt64 _ _ ha) (sextet_lt64 _ _ hb) (sextet_lt64 _ _ hc)
  case case7 a b c d rest _ _ ih =>
    intro value h
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;> cases hd : StructuredFields.sextet d <;>
      simp [ha, hb, hc, hd] at h ⊢
    cases decoded : StructuredFields.decode64 rest with
    | none => simp [decoded] at h
    | some more =>
      simp [decoded] at h
      subst value
      rw [canonicalBody_four, canonical_four_digits _ _ _ _ _
        (sextet_lt64 _ _ ha) (sextet_lt64 _ _ hb) (sextet_lt64 _ _ hc) (sextet_lt64 _ _ hd),
        ih more decoded]
  case case8 =>
    intro value h
    cases h

private theorem original_digit (raw digit : U8) (matched : MatchesDigit raw digit) :
    charOf raw = StructuredFields.base64Char digit.val := by
  let byte (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, sextetValue (byte i) < 64 →
      charOf (byte i) = StructuredFields.base64Char (sextetValue (byte i)) := by decide +kernel
  let i : Fin 256 := ⟨raw.val, by scalar_tac⟩
  have eq : byte i = raw := by
    apply UScalar.eq_imp
    simp [byte, i]
  obtain ⟨translated, run, value⟩ := sextet_translation raw
  have same : translated = digit := Result.ok_injective (run.symm.trans matched.1)
  rw [same] at value
  simpa [eq, ← value] using checked i (by rw [eq, ← value]; exact matched.2)

private theorem masked_digit (digit mask : U8) (value : Nat)
    (maskedVal : (digit &&& mask).val = value) (bound : value < 64) :
    ∃ byte, (do
      let masked ← lift (digit &&& mask)
      let index ← lift (UScalar.cast .Usize masked)
      Array.index_usize sf.payload.BASE64 index) = .ok byte ∧
      charOf byte = StructuredFields.base64Char value := by
  let index := UScalar.cast .Usize (digit &&& mask)
  have idx : index.val = value := by
    dsimp only [index]
    rw [UScalar.cast_val_eq, maskedVal]
    apply Nat.mod_eq_of_lt
    scalar_tac
  obtain ⟨byte, read, eq⟩ := alphabet_index index (idx ▸ bound)
  refine ⟨byte, ?_, eq.trans (congrArg StructuredFields.base64Char idx)⟩
  simpa [lift, index] using read

private def selectLast (rest : Usize) (raw : U8) : Result U8 := do
  match rest.val with
  | 2 =>
    let digit ← sf.payload.sextet raw
    let masked ← lift (digit &&& 48#u8)
    let index ← lift (UScalar.cast .Usize masked)
    Array.index_usize sf.payload.BASE64 index
  | 3 =>
    let digit ← sf.payload.sextet raw
    let masked ← lift (digit &&& 60#u8)
    let index ← lift (UScalar.cast .Usize masked)
    Array.index_usize sf.payload.BASE64 index
  | _ => .ok raw

private theorem selectLast_char (rest : Usize) (raw digit : U8) (matched : MatchesDigit raw digit) :
    ∃ byte, selectLast rest raw = .ok byte ∧
      charOf byte = StructuredFields.base64Char (cleanDigit rest.val digit.val) := by
  have checked : ∀ d : Fin 64,
      (d.val &&& 48) = d.val / 16 * 16 ∧ (d.val &&& 60) = d.val / 4 * 4 := by decide +kernel
  have masks := checked ⟨digit.val, matched.2⟩
  by_cases two : rest.val = 2
  · have value : (digit &&& 48#u8).val = digit.val / 16 * 16 := by simpa using masks.1
    obtain ⟨byte, run, eq⟩ := masked_digit digit 48#u8 _ value (by have h := matched.2; omega)
    refine ⟨byte, ?_, by simpa [cleanDigit, two] using eq⟩
    simp [selectLast, two, matched.1, lift] at run ⊢
    exact run
  · by_cases three : rest.val = 3
    · have value : (digit &&& 60#u8).val = digit.val / 4 * 4 := by simpa using masks.2
      obtain ⟨byte, run, eq⟩ := masked_digit digit 60#u8 _ value (by have h := matched.2; omega)
      refine ⟨byte, ?_, by simpa [cleanDigit, three] using eq⟩
      simp [selectLast, three, matched.1, lift] at run ⊢
      exact run
    · refine ⟨raw, ?_, ?_⟩
      · unfold selectLast
        split <;> simp_all
      · simpa [cleanDigit, two, three] using original_digit raw digit matched

private theorem outputAt_prepend (out mid result : Slice U8) (start : Nat)
    (head : U8) (tail : List U8)
    (first : OutputAt out mid start [head])
    (follow : OutputAt mid result (start + 1) tail) :
    OutputAt out result start (head :: tail) := by
  refine ⟨follow.1.trans first.1, ?_⟩
  intro pos
  rw [follow.2, first.2]
  by_cases here : pos = start
  · subst pos
    simp
  · by_cases later : start + 1 ≤ pos ∧ pos < start + 1 + tail.length
    · have inside : start ≤ pos ∧ pos < start + (head :: tail).length := by simp; omega
      have offset : pos - start = (pos - (start + 1)) + 1 := by omega
      rw [ite_eq_left later, ite_eq_left inside, offset]
      rfl
    · have outsideFirst : ¬(start ≤ pos ∧ pos < start + [head].length) := by simp; omega
      have outside : ¬(start ≤ pos ∧ pos < start + (head :: tail).length) := by simp; omega
      rw [ite_eq_right later, ite_eq_right outsideFirst, ite_eq_right outside]

private theorem outputAt_zero (out result : Slice U8) (wire : List U8)
    (written : OutputAt out result 0 wire) :
    result.val = wire ++ out.val.drop wire.length := by
  apply List.ext_getElem?
  intro pos
  rw [written.2]
  by_cases inside : pos < wire.length
  · simp [inside, List.getElem?_append_left]
  · rw [List.getElem?_append_right (by omega)]
    simp [inside, List.getElem?_drop, show wire.length + (pos - wire.length) = pos by omega]

private def closingChars (rest : Nat) : List Char := paddingChars rest ++ [':']

private theorem closingBytes_chars (rest : Nat) :
    (closingBytes rest).map charOf = closingChars rest := by
  by_cases two : rest = 2
  · simp [closingBytes, closingChars, paddingChars, two, show charOf 61#u8 = '=' from rfl,
      show charOf 58#u8 = ':' from rfl]
  · by_cases three : rest = 3
    · simp [closingBytes, closingChars, paddingChars, three, show charOf 61#u8 = '=' from rfl,
        show charOf 58#u8 = ':' from rfl]
    · simp [closingBytes, closingChars, paddingChars, two, three, show charOf 58#u8 = ':' from rfl]

private def frontDigit (rest digit : Nat) (tail : List Nat) : Char :=
  if tail = [] then StructuredFields.base64Char (cleanDigit rest digit)
  else StructuredFields.base64Char digit

private theorem cleanDigits_cons (rest digit : Nat) (tail : List Nat) :
    cleanDigits rest (digit :: tail) = frontDigit rest digit tail :: cleanDigits rest tail := by
  cases tail <;> rfl

private theorem emit_base64_loop_writes (wire out : Slice U8) (writer : sf.payload.Writer)
    (cursor finish rest : Usize) (digits raw tail : List U8)
    (matched : List.Forall₂ MatchesDigit raw digits)
    (suffix : wire.val.drop cursor.val = raw ++ tail)
    (extent : cursor.val + raw.length = finish.val)
    (restCases : rest.val = 0 ∨ rest.val = 2 ∨ rest.val = 3)
    (room : writer.at.val + raw.length + (closingBytes rest.val).length ≤ out.val.length) :
    ∃ next result written,
      sf.payload.emit_base64_loop writer out wire finish rest cursor = .ok (.Ok (), next, result) ∧
      next.at.val = writer.at.val + raw.length + (closingBytes rest.val).length ∧
      OutputAt out result writer.at.val written ∧
      written.map charOf = cleanDigits rest.val (digits.map UScalar.val) ++ closingChars rest.val := by
  induction matched generalizing cursor out writer with
  | nil =>
    have stops : ¬cursor < finish := by
      rw [UScalar.lt_equiv]
      simp at extent
      omega
    obtain ⟨next, result, run, count, output⟩ :=
      finish_base64_writes writer out rest restCases (by simpa using room)
    refine ⟨next, result, closingBytes rest.val, ?_, by simpa using count, output, ?_⟩
    · rw [sf.payload.emit_base64_loop]
      simp [stops, run]
    · simpa [cleanDigits] using closingBytes_chars rest.val
  | @cons first digit raw digits matched restMatched ih =>
    have active : cursor < finish := (UScalar.lt_equiv _ _).mpr (by simp at extent; omega)
    have inside : cursor.val < wire.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at suffix
    obtain ⟨selected, read, readEq⟩ := returns (Slice.index_usize_spec wire cursor inside)
    have indexed : selected = first :=
      readEq.trans (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).1
    rw [indexed] at read
    have maxWire := Slice.length_ineq wire
    obtain ⟨following, inc, incremented⟩ := returns
      (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
    have position : following.val = cursor.val + 1 := incremented
    have nextSuffix : wire.val.drop following.val = raw ++ tail := by
      rw [position]
      exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).2
    have nextExtent : following.val + raw.length = finish.val := by simp at extent; omega
    have len : raw.length = digits.length := restMatched.length_eq
    have ending : following = finish ↔ digits.map UScalar.val = [] := by
      constructor
      · intro eq
        have cursorEq := congrArg UScalar.val eq
        have empty : digits.length = 0 := by omega
        simp [List.length_eq_zero_iff.mp empty]
      · intro eq
        have empty := congrArg List.length eq
        simp only [List.length_map, List.length_nil] at empty
        apply UScalar.eq_imp
        omega
    have finalDigit :
        ∃ emitted, (if following = finish then selectLast rest first else .ok first) = .ok emitted ∧
          charOf emitted = frontDigit rest.val digit.val (digits.map UScalar.val) := by
      by_cases endNow : following = finish
      · obtain ⟨octet, run, eq⟩ := selectLast_char rest first digit matched
        exact ⟨octet, by rwa [ite_eq_left endNow],
          by simpa [frontDigit, ending.mp endNow] using eq⟩
      · have nonempty := fun h => endNow (ending.mpr h)
        exact ⟨first, by rw [ite_eq_right endNow],
          by rw [frontDigit, ite_eq_right nonempty]; exact original_digit first digit matched⟩
    obtain ⟨emitted, selected, charEq⟩ := finalDigit
    have fits : writer.at.val < out.val.length := by simp at room; omega
    obtain ⟨nextWriter, nextOut, write, writerEq, firstLayout⟩ := push_output writer out emitted fits
    obtain ⟨next, result, written, continued, count, format, chars⟩ :=
      ih nextOut nextWriter following nextSuffix nextExtent (by
        rw [writerEq, firstLayout.1]
        simp only [List.length_cons] at room
        omega)
    have spanLayout := outputAt_prepend _ _ _ _ _ _ firstLayout
      (by simpa only [writerEq] using format)
    refine ⟨next, result, emitted :: written, ?_, ?_, spanLayout, ?_⟩
    · rw [sf.payload.emit_base64_loop]
      simp [active, read, inc]
      change Bind.bind (if following = finish then selectLast rest first else .ok first) (fun emitted => do
        let (response, nextWriter, nextOut) ← sf.payload.Writer.push writer out emitted
        let cf ← core.result.Result.Insts.CoreOpsTry.branch response
        match cf with
        | .Continue _ => sf.payload.emit_base64_loop nextWriter nextOut wire finish rest following
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame sf.Error) residual
          .ok (err, nextWriter, nextOut)) = .ok (.Ok (), next, result)
      simp [selected, write, branch_ok, continued]
    · simp only [List.length_cons]
      omega
    · simp only [List.map_cons, cleanDigits_cons, charEq, chars, List.cons_append]

private theorem cleanDigits_length (rest : Nat) (digits : List Nat) :
    (cleanDigits rest digits).length = digits.length := by
  fun_induction cleanDigits rest digits <;> simp_all

private theorem emit_base64_writes (wire out : Slice U8) (writer : sf.payload.Writer)
    (value : List UInt8)
    (decoded : StructuredFields.decode64 (wire.val.map charOf) = some value)
    (room : writer.at.val + (StructuredFields.encode64 value).length + 2 ≤ out.val.length) :
    ∃ stop encoded written, sf.payload.emit_base64 writer out wire = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + written.length ∧ OutputAt out encoded writer.at.val written ∧
      written.map charOf = ':' :: StructuredFields.encode64 value ++ [':'] := by
  obtain ⟨status, validated, accepted⟩ := base64_digits_refines wire
  rw [decoded] at accepted
  obtain ⟨finish, rfl, finishLength, within⟩ := accepted
  have scans := scan64_facts (StructuredFields.takeWhile_sound digit64 (wire.val.map charOf))
  rcases splitDigits : StructuredFields.takeWhile digit64 (wire.val.map charOf) with
    ⟨unstyled, pads⟩
  rw [splitDigits] at scans
  have model := (decode64_shape (wire.val.map charOf)).mp (by simp [decoded])
  unfold WellPadded64 at model
  rw [splitDigits] at model
  change finish.val = (StructuredFields.takeWhile digit64 (wire.val.map charOf)).1.length
    at finishLength
  rw [splitDigits] at finishLength
  let raw := wire.val.take finish.val
  let remaining := wire.val.drop finish.val
  have wireParts : wire.val = raw ++ remaining := (List.take_append_drop _ _).symm
  have source : raw.map charOf = unstyled := by
    change (wire.val.take finish.val).map charOf = unstyled
    rw [List.map_take, finishLength, scans.1, List.take_left]
  obtain ⟨digits, digitMatch, values⟩ := translated_digits raw (by simpa [source] using scans.2)
  have rawLength : raw.length = finish.val := by simp [raw, Nat.min_eq_left within]
  have valsLength : (digits.map UScalar.val).length = finish.val := by
    rw [List.length_map, ← digitMatch.length_eq, rawLength]
  have canonical := decoded_canonical_body _ _ decoded
  rw [scans.1, List.filterMap_append, erase_padding pads model.1, List.append_nil,
    ← source, ← values] at canonical
  obtain ⟨rest, modulus, remainder⟩ := returns
    (Usize.rem_spec finish (y := 4#usize) (by decide))
  have mod : rest.val = finish.val % 4 := remainder
  have noOne : rest.val ≠ 1 := by
    rw [mod, finishLength]
    exact model.2.1
  have casesRest : rest.val = 0 ∨ rest.val = 2 ∨ rest.val = 3 := by
    have bound : rest.val < 4 := mod ▸ Nat.mod_lt _ (by decide)
    omega
  have exactBody : StructuredFields.encode64 value =
      cleanDigits rest.val (digits.map UScalar.val) ++ paddingChars rest.val := by
    simpa only [canonicalBody, valsLength, ← mod] using canonical
  have padLen : (closingBytes rest.val).length = (paddingChars rest.val).length + 1 := by
    have eq := congrArg List.length (closingBytes_chars rest.val)
    simpa only [List.length_map, closingChars, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] using eq
  have wireLen : (StructuredFields.encode64 value).length + 1 =
      raw.length + (closingBytes rest.val).length := by
    simp only [exactBody, List.length_append, cleanDigits_length, valsLength, padLen, rawLength]
    omega
  obtain ⟨start, opened, push, startEq, opening⟩ := push_output writer out 58#u8 (by omega)
  obtain ⟨next, encoded, body, continued, count, output, bodyChars⟩ :=
    emit_base64_loop_writes wire opened start 0#usize finish rest digits raw remaining digitMatch
      (by simpa using wireParts) (by simpa using rawLength) casesRest (by
        rw [startEq, opening.1]
        omega)
  have bodyLength : body.length = raw.length + (closingBytes rest.val).length := by
    have eq := congrArg List.length bodyChars
    simp only [List.length_map, List.length_append, cleanDigits_length,
      valsLength, closingChars, List.length_cons, List.length_nil, Nat.zero_add] at eq
    omega
  refine ⟨next, encoded, 58#u8 :: body, ?_, ?_, ?_, ?_⟩
  · simp [sf.payload.emit_base64, validated, branch_ok, modulus, push, continued]
  · simp only [List.length_cons]
    omega
  · exact outputAt_prepend _ _ _ _ _ _ opening (by simpa only [startEq] using output)
  · simp only [bodyChars, List.map_cons, show charOf 58#u8 = ':' from rfl, exactBody,
      closingChars, List.cons_append, List.append_assoc]

/-- With sufficient storage, serializing a valid Byte Sequence span emits the
    canonical RFC representation and preserves the unused output suffix. -/
theorem byte_sequence_write_refines (input out : Slice U8) (span : sf.Span) (value : List UInt8)
    (bounds : span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length)
    (decoded : StructuredFields.decode64
      ((input.val.slice span.start.val span.end.val).map charOf) = some value)
    (room : (StructuredFields.encode64 value).length + 2 ≤ out.val.length) :
    ∃ count encoded written,
      sf.serialize.write_bare input (.Bytes span) out = .ok (.Ok count, encoded) ∧
      count.val = written.length ∧
      encoded.val = written ++ out.val.drop written.length ∧
      StructuredFields.serializeBare (.bytes value) = some (written.map charOf) := by
  have access := span_bounds span input
  rw [ite_eq_left bounds] at access
  obtain ⟨wire, sliced, body, _⟩ := access
  have wireDecoded : StructuredFields.decode64 (wire.val.map charOf) = some value := by
    simpa only [body] using decoded
  obtain ⟨stop, encoded, written, emitted, count, layout, chars⟩ :=
    emit_base64_writes wire out ⟨0#usize⟩ value wireDecoded (by simpa using room)
  refine ⟨stop.at, encoded, written, ?_, ?_, ?_, ?_⟩
  · simp [sf.serialize.write_bare, sf.serialize.emit_bare, sliced, branch_ok, emitted]
  · simpa using count
  · exact outputAt_zero out encoded written layout
  · simp [StructuredFields.serializeBare, chars]

/-- A valid Byte Sequence span serializes canonically, parses through the
    translated Bare Item reader, and decodes into caller storage unchanged. -/
theorem byte_sequence_roundTrip (input out decodedOut : Slice U8)
    (span : sf.Span) (value : List UInt8)
    (bounds : span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length)
    (decoded : StructuredFields.decode64
      ((input.val.slice span.start.val span.end.val).map charOf) = some value)
    (wireRoom : (StructuredFields.encode64 value).length + 2 ≤ out.val.length)
    (payloadRoom : value.length ≤ decodedOut.val.length) :
    ∃ count encoded written next parsedSpan payloadCount payload,
      sf.serialize.write_bare input (.Bytes span) out = .ok (.Ok count, encoded) ∧
      count.val = written.length ∧ encoded.val = written ++ out.val.drop written.length ∧
      StructuredFields.serializeBare (.bytes value) = some (written.map charOf) ∧
      sf.Reader.bare ⟨0#usize, 0#usize⟩ encoded = .ok (.Ok (.Bytes parsedSpan), next) ∧
      next.at.val = count.val ∧ next.used = 0#usize ∧
      sf.payload.decode_payload encoded (.Bytes parsedSpan) decodedOut =
        .ok (.Ok payloadCount, payload) ∧
      payloadCount.val = value.length ∧
      payload.val.map (fun octet => UInt8.ofNat octet.val) =
        value ++ (decodedOut.val.map (fun octet => UInt8.ofNat octet.val)).drop value.length := by
  obtain ⟨count, encoded, written, writtenRun, countEq, layout, canonical⟩ :=
    byte_sequence_write_refines input out span value bounds decoded wireRoom
  have writtenChars : written.map charOf = ':' :: StructuredFields.encode64 value ++ [':'] := by
    exact (Option.some.inj (show some (':' :: StructuredFields.encode64 value ++ [':']) =
      some (written.map charOf) from canonical)).symm
  let suffix := out.val.drop written.length
  have initial : (encoded.val.map charOf).head? = some ':' := by
    rw [layout, List.map_append, writtenChars]
    rfl
  have parsed : StructuredFields.bare (encoded.val.map charOf) =
      some (.bytes value, suffix.map charOf) := by
    rw [layout, List.map_append]
    exact StructuredFields.bytes_prefix_roundTrip value _ _ canonical
  rcases contents : encoded.val with _ | ⟨first, body⟩
  · simp [contents] at initial
  have firstChar : charOf first = ':' := by simpa [contents] using initial
  have colon : first = 58#u8 := (byte64 first).2.2.mp firstChar
  have opening : encoded.val.drop (0#usize).val = 58#u8 :: body := by
    rw [show (0#usize).val = 0 from rfl, List.drop_zero, contents, colon]
  rw [contents, List.map_cons, firstChar] at parsed
  obtain ⟨item, next, read, used, _, nextBound, agreement⟩ :=
    byte_sequence_refines_bounded ⟨0#usize, 0#usize⟩ encoded body opening
  rw [parsed] at agreement
  obtain ⟨start, stop, itemEq, _, offsets, stopEq, _, tailEq, valueEq⟩ := agreement
  have cursor : next.at.val = count.val := by
    have tailLength := congrArg List.length tailEq
    simp only [List.length_map, List.length_drop, suffix] at tailLength
    have wireLength := congrArg List.length writtenChars
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at wireLength
    have totalLength := congrArg List.length layout
    simp only [List.length_append, List.length_drop] at totalLength
    omega
  have inBounds : start.val ≤ stop.val ∧ stop.val ≤ encoded.val.length := ⟨offsets, by omega⟩
  have decodedPayload := byte_sequence_decode_refines encoded decodedOut ⟨start, stop⟩
  rw [ite_eq_left inBounds] at decodedPayload
  unfold StoresByteSequence at decodedPayload
  change StructuredFields.decode64
      (((encoded.val.drop start.val).take (stop.val - start.val)).map charOf) = some value at valueEq
  rw [show List.slice start.val stop.val encoded.val =
    (encoded.val.drop start.val).take (stop.val - start.val) from rfl, valueEq] at decodedPayload
  obtain ⟨status, payload, result, _, octets, category⟩ := decodedPayload
  simp only [ite_eq_left payloadRoom] at category
  obtain ⟨payloadCount, rfl, length⟩ := category
  exact ⟨count, encoded, written, next, ⟨start, stop⟩, payloadCount, payload, writtenRun,
    countEq, layout, canonical, itemEq ▸ read, cursor, used, result, length,
    by simpa [List.take_of_length_le payloadRoom] using octets⟩

end HttpsigInterface

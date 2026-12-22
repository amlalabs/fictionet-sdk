module

public import HttpsigProofs.Lemmas.QueryForm
public import HttpsigProofs.Lemmas.Copy
public import HttpsigProofs.Lemmas.Framing
public import SignatureBase.Query
public import FictionetProtoHttpsig.Groups.signature_query_parse_hex
public import FictionetProtoHttpsig.Groups.signature_query_decode_form_loop
import all FictionetProtoHttpsig.Groups.signature_query_decode_form_loop
import all FictionetProtoHttpsig.Groups.signature_query_parse_hex

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def queryByte (byte : U8) : UInt8 := UInt8.ofNat byte.val

def queryOctet (byte : UInt8) : U8 := U8.ofNatCore byte.toNat byte.toNat_lt

private theorem query_byte_val (c : U8) : (queryByte c).toNat = c.val := by
  simp [queryByte, Nat.mod_eq_of_lt (show c.val < 256 by scalar_tac)]

private theorem query_byte_eq (c : U8) (d : UInt8) : queryByte c = d ↔ c.val = d.toNat := by
  rw [← UInt8.toNat_inj, query_byte_val]

private theorem query_octet_byte (c : U8) : queryOctet (queryByte c) = c := by
  apply UScalar.eq_imp
  exact query_byte_val c

/-- The translated hex parser accepts both letter cases and uses 16 as
    its non-hex sentinel. -/
theorem query_hex_refines (c : U8) :
    ∃ octet, signature.query.parse_hex c = .ok octet ∧
      octet.val = (SignatureBase.decodeFormOctets.hex (queryByte c)).getD 16 := by
  unfold SignatureBase.decodeFormOctets.hex
  rw [query_byte_val]
  by_cases digit : 48 ≤ c.val ∧ c.val ≤ 57
  · obtain ⟨n, run, value⟩ := returns (U8.sub_spec (x := c) (y := 48#u8) (by scalar_tac))
    exact ⟨n, by simp [signature.query.parse_hex, digit.1, digit.2, run], by simp [digit, value.1]⟩
  · by_cases upper : 65 ≤ c.val ∧ c.val ≤ 70
    · have afterDigits : 48 ≤ c.val := by omega
      have aboveDigits : ¬ c.val ≤ 57 := by omega
      have beforeLower : ¬ 97 ≤ c.val := by omega
      obtain ⟨d, sub, difference⟩ := returns (U8.sub_spec (x := c) (y := 65#u8) (by scalar_tac))
      obtain ⟨n, add, value⟩ := returns (U8.add_spec (x := d) (y := 10#u8) (by scalar_tac))
      exact ⟨n, by simp [signature.query.parse_hex, afterDigits, aboveDigits, beforeLower,
        upper.1, upper.2, sub, add, bind_ok], by simp [digit, upper, value, difference.1]⟩
    · by_cases lower : 97 ≤ c.val ∧ c.val ≤ 102
      · have afterDigits : 48 ≤ c.val := by omega
        have aboveDigits : ¬ c.val ≤ 57 := by omega
        obtain ⟨d, sub, difference⟩ := returns (U8.sub_spec (x := c) (y := 97#u8) (by scalar_tac))
        obtain ⟨n, add, value⟩ := returns (U8.add_spec (x := d) (y := 10#u8) (by scalar_tac))
        exact ⟨n, by simp [signature.query.parse_hex, afterDigits, aboveDigits, lower.1, lower.2,
          sub, add, bind_ok], by simp [digit, upper, lower, value, difference.1]⟩
      · refine ⟨16#u8, ?_, by simp [digit, upper, lower]⟩
        simp only [signature.query.parse_hex]
        split <;> (repeat' split) <;> (first | rfl | scalar_tac)

/-- The choice of one decoded byte and the final index it consumes. The
    translated loop writes the byte and advances both cursors afterwards. -/
private def formByteStep (raw : Slice U8) (index : Usize) : Result (U8 × Usize) := do
  let b ← Slice.index_usize raw index
  if b = 43#u8 then .ok (32#u8, index)
  else if b = 37#u8 then
    let room ← Slice.len raw - index
    if room ≥ 3#usize then
      let hiIndex ← index + 1#usize
      let hi ← Slice.index_usize raw hiIndex
      let high ← signature.query.parse_hex hi
      let lowIndex ← index + 2#usize
      let lo ← Slice.index_usize raw lowIndex
      let low ← signature.query.parse_hex lo
      if high < 16#u8 then
        if low < 16#u8 then
          let upper ← high <<< 4#i32
          .ok (upper ||| low, lowIndex)
        else .ok (b, index)
      else .ok (b, index)
    else .ok (b, index)
  else .ok (b, index)

private theorem update_decoded_byte (raw out : Slice U8) (pos index : Usize)
    (inside : index < Slice.len raw) (room : pos ≠ Slice.len out) :
    signature.query.decode_form_loop raw out pos index = (do
      let (value, last) ← formByteStep raw index
      let stored ← Slice.update out pos value
      let nextPos ← pos + 1#usize
      let nextIndex ← last + 1#usize
      signature.query.decode_form_loop raw stored nextPos nextIndex) := by
  rw [signature.query.decode_form_loop]
  simp only [ite_eq_left inside, ite_eq_right room, formByteStep, Aeneas.Std.bind_assoc]
  congr 1
  funext b
  split
  · simp [bind_ok]
  · split
    · simp only [Aeneas.Std.bind_assoc]
      congr 1
      funext available
      split
      · simp only [Aeneas.Std.bind_assoc]
        congr 1
        funext hiIndex
        congr 1
        funext hi
        congr 1
        funext high
        congr 1
        funext lowIndex
        congr 1
        funext lo
        congr 1
        funext low
        split
        · split
          · simp [bind_ok, lift]
          · simp [bind_ok]
        · simp [bind_ok]
      · simp [bind_ok]
    · simp [bind_ok]

private theorem raw_byte_at (raw : Slice U8) (index : Usize) (byte : U8) (rest : List U8)
    (suffix : raw.val.drop index.val = byte :: rest) :
    Slice.index_usize raw index = .ok byte := by
  have inside : index.val < raw.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at suffix
  have eq := (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).1
  simp [Slice.index_usize, inside, eq]

private theorem combine_form_hex (high low : U8) (hi : high.val < 16) (lo : low.val < 16) :
    ∃ shifted, (high <<< 4#i32) = .ok shifted ∧ (queryByte (shifted ||| low)) =
      UInt8.ofNat (16 * high.val + low.val) := by
  obtain ⟨shifted, run, val, _⟩ := returns (U8.ShiftLeft_IScalar_spec high (4#i32) (by decide) (by decide))
  refine ⟨shifted, run, ?_⟩
  apply UInt8.toNat_inj.mp
  rw [query_byte_val, UScalar.val_or, val, show (4#i32).toNat = 4 by decide,
    show U8.size = 256 by simp [U8.size, U8.numBits, UScalarTy.numBits], UInt8.toNat_ofNat']
  have width : high.val <<< 4 < 256 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt width, ← Nat.shiftLeft_add_eq_or_of_lt (i := 4) (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : 16 * high.val + low.val < 256)]
  omega

private theorem percent_room (raw : Slice U8) (index : Usize) (byte : U8) (rest : List U8)
    (suffix : raw.val.drop index.val = byte :: rest) :
    ∃ room : Usize, (Slice.len raw - index) = Result.ok room ∧ room.val = rest.length + 1 := by
  have size := congrArg List.length suffix
  simp only [List.length_drop, List.length_cons] at size
  obtain ⟨room, run, val⟩ := returns (Usize.sub_spec (x := Slice.len raw) (y := index) (by simpa using
    (show index.val ≤ raw.val.length by omega)))
  have width : room.val = raw.val.length - index.val := by simpa using val.1
  exact ⟨room, run, by omega⟩

private theorem query_hex_bound (byte : U8) (n : Nat)
    (hex : SignatureBase.decodeFormOctets.hex (queryByte byte) = some n) : n < 16 := by
  unfold SignatureBase.decodeFormOctets.hex at hex
  rw [query_byte_val] at hex
  repeat' split at hex
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hex
  all_goals omega

private def FormStepRefines (raw : Slice U8) (index : Usize) (byte : U8) (rest : List U8) : Prop :=
    ∃ value last remaining, formByteStep raw index = .ok (value, last) ∧
      index.val ≤ last.val ∧ last.val < raw.val.length ∧ raw.val.drop (last.val + 1) = remaining ∧
      remaining.length < (byte :: rest).length ∧
      SignatureBase.decodeFormOctets ((byte :: rest).map queryByte) =
        queryByte value :: SignatureBase.decodeFormOctets (remaining.map queryByte)

private theorem form_classify (raw : Slice U8) (index : Usize) (byte : U8) (rest : List U8)
    (suffix : raw.val.drop index.val = byte :: rest) : FormStepRefines raw index byte rest := by
  have initial := raw_byte_at raw index byte rest suffix
  have tail : raw.val.drop (index.val + 1) = rest := by rw [← List.drop_drop, suffix]; rfl
  have inside : index.val < raw.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at suffix
  have literal (run : formByteStep raw index = .ok (byte, index))
      (value : SignatureBase.decodeFormOctets ((byte :: rest).map queryByte) =
        queryByte byte :: SignatureBase.decodeFormOctets (rest.map queryByte)) :
      FormStepRefines raw index byte rest :=
    ⟨byte, index, rest, run, Nat.le_refl index.val, inside, tail, Nat.lt_succ_self rest.length, value⟩
  by_cases plus : byte = 43#u8
  · subst byte
    refine ⟨32#u8, index, rest, by simp [formByteStep, initial], Nat.le_refl _, inside, tail,
      Nat.lt_succ_self rest.length, ?_⟩
    change SignatureBase.decodeFormOctets (43 :: rest.map queryByte) = _
    rfl
  by_cases escape : byte = 37#u8
  · subst byte
    obtain ⟨room, available, size⟩ := percent_room raw index 37#u8 rest suffix
    cases rest with
    | nil =>
      have short : ¬ 3 ≤ room.val := by simp at size; omega
      exact literal (by simp [formByteStep, initial, available, short]) rfl
    | cons hi rest =>
      cases rest with
      | nil =>
        have short : ¬ 3 ≤ room.val := by simp at size; omega
        exact literal (by simp [formByteStep, initial, available, short]) rfl
      | cons lo rest =>
        have long : 3 ≤ room.val := by simp at size; omega
        obtain ⟨hiIndex, advanceHi, hiVal, _, hiSuffix⟩ :=
          advance_input raw index 37#u8 (hi :: lo :: rest) suffix
        obtain ⟨loIndex, _, loVal, _, loSuffix⟩ :=
          advance_input raw hiIndex hi (lo :: rest) hiSuffix
        have roomMax := Slice.length_ineq raw
        have loInside : loIndex.val < raw.val.length := by
          by_contra! past
          simp [List.drop_eq_nil_of_le past] at loSuffix
        obtain ⟨loOffset, moveTwo, loOffsetVal⟩ := returns (Usize.add_spec (x := index) (y := 2#usize)
          (by scalar_tac))
        have offsetEq : loOffset = loIndex := by apply UScalar.eq_imp; scalar_tac
        subst loOffset
        have hiRead := raw_byte_at raw hiIndex hi (lo :: rest) hiSuffix
        have loRead := raw_byte_at raw loIndex lo rest loSuffix
        obtain ⟨high, highRun, highVal⟩ := query_hex_refines hi
        obtain ⟨low, lowRun, lowVal⟩ := query_hex_refines lo
        have bodyTail : raw.val.drop (loIndex.val + 1) = rest := by
          rw [← List.drop_drop, loSuffix]; rfl
        cases highHex : SignatureBase.decodeFormOctets.hex (queryByte hi) with
        | none =>
          have invalid : ¬ high.val < 16 := by simp [highHex] at highVal; omega
          exact literal (by simp [formByteStep, initial, available, advanceHi, hiRead, highRun,
            moveTwo, loRead, lowRun, invalid]) (by
            change SignatureBase.decodeFormOctets (37 :: queryByte hi :: queryByte lo :: rest.map queryByte) = _
            rw [SignatureBase.decodeFormOctets.eq_3, highHex]
            rfl)
        | some a =>
          have aBound := query_hex_bound hi a highHex
          have aVal : high.val = a := by simpa [highHex] using highVal
          have validHigh : high.val < 16 := by omega
          cases lowHex : SignatureBase.decodeFormOctets.hex (queryByte lo) with
          | none =>
            have invalid : ¬ low.val < 16 := by simp [lowHex] at lowVal; omega
            exact literal (by simp [formByteStep, initial, available, advanceHi, hiRead, highRun,
              moveTwo, loRead, lowRun, invalid]) (by
              change SignatureBase.decodeFormOctets (37 :: queryByte hi :: queryByte lo :: rest.map queryByte) = _
              rw [SignatureBase.decodeFormOctets.eq_3, highHex, lowHex]
              rfl)
          | some b =>
            have bBound := query_hex_bound lo b lowHex
            have bVal : low.val = b := by simpa [lowHex] using lowVal
            have validLow : low.val < 16 := by omega
            obtain ⟨shift, run, decoded⟩ := combine_form_hex high low validHigh validLow
            refine ⟨shift ||| low, loIndex, rest, ?_, by omega, loInside, bodyTail,
              by simp only [List.length_cons]; omega, ?_⟩
            · simp [formByteStep, initial, available, long, advanceHi, hiRead, highRun,
                moveTwo, loRead, lowRun, validHigh, validLow, run]
            · change SignatureBase.decodeFormOctets (37 :: queryByte hi :: queryByte lo :: rest.map queryByte) = _
              rw [SignatureBase.decodeFormOctets.eq_3, highHex, lowHex, decoded, aVal, bVal]
  · have plusByte : queryByte byte ≠ 43 := by
      intro eq
      apply plus
      apply UScalar.eq_imp
      exact (query_byte_eq _ _).mp eq
    have pctByte : queryByte byte ≠ 37 := by
      intro eq
      apply escape
      apply UScalar.eq_imp
      exact (query_byte_eq _ _).mp eq
    apply literal (by simp [formByteStep, initial, plus, escape])
    simp only [List.map_cons]
    rw [SignatureBase.decodeFormOctets.eq_4]
    · exact plusByte
    · intros; simp_all

private theorem form_store (out : Slice U8) (pos : Usize) (value : U8)
    (room : pos.val < out.val.length) :
    ∃ mid, Slice.update out pos value = .ok mid ∧ OutputAt out mid pos.val [value] := by
  obtain ⟨mid, run, eq⟩ := returns (Slice.update_spec out pos value room)
  have changeAt : mid.val = out.val.set pos.val value := by simp [eq]
  refine ⟨mid, run, by simp [changeAt], ?_⟩
  intro i
  rw [changeAt]
  by_cases here : i = pos.val
  · subst i
    simp [List.getElem?_set_self room]
  · have outside : ¬ (pos.val ≤ i ∧ i < pos.val + [value].length) := by simp; omega
    rw [List.getElem?_set_ne (Ne.symm here), ite_eq_right outside]

private theorem form_decode_loop (raw : Slice U8) (fuel : Nat) (input : List U8)
    (inputWidth : input.length ≤ fuel) :
    ∀ (index pos : Usize) (out : Slice U8), raw.val.drop index.val = input →
      pos.val ≤ out.val.length →
      let decoded := (SignatureBase.decodeFormOctets (input.map queryByte)).map queryOctet
      let room := out.val.length - pos.val
      ∃ result final, signature.query.decode_form_loop raw out pos index = .ok (result, final) ∧
        OutputAt out final pos.val (decoded.take room) ∧
        (if decoded.length ≤ room then ∃ stop, result = .Ok stop ∧ stop.val = pos.val + decoded.length
         else result = .Err .Capacity) := by
  induction fuel using Nat.strongRecOn generalizing input with
  | ind fuel ih =>
    intro index pos out tail posBound decoded room
    cases input with
    | nil =>
      have empty := List.drop_eq_nil_iff.mp tail
      have stop : ¬ index < Slice.len raw := by simpa using Nat.not_lt_of_ge empty
      refine ⟨.Ok pos, out, by rw [signature.query.decode_form_loop]; simp [stop], ?_, ?_⟩
      · simpa [decoded, SignatureBase.decodeFormOctets] using outputAt_empty out pos.val
      · exact ⟨pos, rfl, rfl⟩
    | cons byte rest =>
      obtain ⟨value, last, more, step, forward, lastBound, suffix, decreases, model⟩ :=
        form_classify raw index byte rest tail
      let remainder := (SignatureBase.decodeFormOctets (more.map queryByte)).map queryOctet
      have form : decoded = value :: remainder := by
        change (SignatureBase.decodeFormOctets ((byte :: rest).map queryByte)).map queryOctet = _
        rw [model, List.map_cons, query_octet_byte]
      have active : index < Slice.len raw := by simpa using (show index.val < raw.val.length by omega)
      by_cases full : pos = Slice.len out
      · have noSpace : room = 0 := by simp [room, full]
        rw [form, noSpace]
        refine ⟨.Err .Capacity, out, ?_, outputAt_empty out _, ?_⟩
        · rw [signature.query.decode_form_loop]
          simp [active, full]
        · simp
      · have available : pos.val < out.val.length := by
          by_contra! same
          apply full
          apply UScalar.eq_imp
          simpa using Nat.le_antisymm posBound same
        have rawMax := Slice.length_ineq raw
        have outMax := Slice.length_ineq out
        obtain ⟨nextIndex, advance, nextIndexVal⟩ := returns
          (Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac))
        obtain ⟨nextPos, advancePos, nextPosVal⟩ := returns
          (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
        change nextIndex.val = last.val + 1 at nextIndexVal
        change nextPos.val = pos.val + 1 at nextPosVal
        obtain ⟨mid, stored, written⟩ := form_store out pos value available
        have nextRoom : nextPos.val ≤ mid.val.length := by rw [written.1, nextPosVal]; omega
        obtain ⟨result, final, run, output, status⟩ :=
          ih more.length (by omega) more (Nat.le_refl _) nextIndex nextPos mid
            (by rwa [nextIndexVal]) nextRoom
        let left := mid.val.length - nextPos.val
        have roomEq : room = left + 1 := by
          dsimp only [room, left]
          rw [written.1, nextPosVal]
          omega
        change OutputAt mid final nextPos.val (remainder.take left) at output
        change (if remainder.length ≤ left then
          ∃ stop : Usize, result = .Ok stop ∧ stop.val = nextPos.val + remainder.length
          else result = .Err .Capacity) at status
        refine ⟨result, final, ?_, ?_, ?_⟩
        · rw [update_decoded_byte raw out pos index active full]
          simp [step, stored, advancePos, advance, run, bind_ok]
        · rw [form, roomEq, List.take_succ_cons]
          rw [nextPosVal] at output
          exact outputAt_prepend out mid final pos.val value (remainder.take left) written output
        · simp only [form, roomEq, List.length_cons, Nat.add_le_add_iff_right]
          by_cases fits : remainder.length ≤ left
          · rw [ite_eq_left fits] at status ⊢
            obtain ⟨stop, same, val⟩ := status
            exact ⟨stop, same, by omega⟩
          · rw [ite_eq_right fits] at status ⊢
            exact status

/-- The translated form decoder writes exactly the prefix that fits. It
    returns Capacity on the first unwritable byte and preserves every slot
    outside the written prefix. -/
theorem query_decode_form_capacity (raw out : Slice U8) :
    let decoded := (SignatureBase.decodeFormOctets (raw.val.map queryByte)).map queryOctet
    ∃ result final, signature.query.decode_form raw out = .ok (result, final) ∧
      OutputAt out final 0 (decoded.take out.val.length) ∧
      (if decoded.length ≤ out.val.length then ∃ stop, result = .Ok stop ∧ stop.val = decoded.length
       else result = .Err .Capacity) := by
  obtain ⟨result, final, run, written, status⟩ :=
    form_decode_loop raw raw.val.length raw.val (Nat.le_refl _) 0#usize 0#usize out
      (by simp) (by simp)
  exact ⟨result, final, run, written, by simpa using status⟩

/-- The translated form decoder performs plus and percent decoding on the
    exact input octets, returning the written extent and preserving the rest
    of the caller's output slice when the decoded value fits. -/
theorem query_decode_form_refines (raw out : Slice U8)
    (room : (SignatureBase.decodeFormOctets (raw.val.map queryByte)).length ≤ out.val.length) :
    let decoded := (SignatureBase.decodeFormOctets (raw.val.map queryByte)).map queryOctet
    ∃ stop final, signature.query.decode_form raw out = .ok (.Ok stop, final) ∧
      stop.val = decoded.length ∧ OutputAt out final 0 decoded := by
  obtain ⟨result, final, run, written, status⟩ := query_decode_form_capacity raw out
  have fits : ((SignatureBase.decodeFormOctets (raw.val.map queryByte)).map queryOctet).length ≤
      out.val.length := by simpa using room
  rw [ite_eq_left fits] at status
  obtain ⟨stop, rfl, size⟩ := status
  exact ⟨stop, final, run, size, by rwa [List.take_of_length_le fits] at written⟩

end HttpsigInterface

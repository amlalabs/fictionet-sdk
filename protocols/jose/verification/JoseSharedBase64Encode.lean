module

public import JoseBase64
public import JoseBuffers
public import JsonProtoSpec.Base64Refines
public import JsonProtoSpec.Base64EncodeEntry
public import FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url
import all JsonProtoSpec.Base64
import all FictionetProtoJson.Groups.base64_encode_loop
import all FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url_encode

public section

open Aeneas Aeneas.Std Result Wire
open fictionet_proto_json

namespace JoseCodec

local notation "symbol" => JsonProtoSpec.Base64.symbol
local notation "encode" => JoseProtoSpec.base64url

private theorem alphabet_lookup (i : Usize) (bound : i.val < 64) :
    Array.index_usize base64.ALPHABET i ⦃ result => result = byte (symbol i.val) ⦄ := by
  have tableBound : i.val < base64.ALPHABET.val.length := by simpa using bound
  apply WP.spec_mono (Array.index_usize_spec base64.ALPHABET i tableBound)
  intro result selected
  apply UScalar.eq_of_val_eq
  have values := JsonProtoSpec.Base64.alphabet_refines
  have fromTable : result.val = symbol i.val := by
    have atIndex := congrArg (fun xs : List Nat => xs[i.val]?) values
    simpa [List.getElem?_map, List.getElem?_eq_getElem tableBound,
      List.getElem?_eq_getElem (by simpa using bound : i.val < (List.range 64).length), selected] using atIndex
  simp [byte_val, ← fromTable, Nat.mod_eq_of_lt (by scalar_tac : result.val < 256)]

private def triplet (a b c : U8) : Bytes :=
  [byte (symbol (a.val / 4)), byte (symbol (a.val % 4 * 16 + b.val / 16)),
   byte (symbol (b.val % 16 * 4 + c.val / 64)), byte (symbol (c.val % 64))]

private theorem encode_triplet (a b c : U8) (rest : Bytes) :
    encode (a :: b :: c :: rest) = triplet a b c ++ encode rest := by
  simp [JoseProtoSpec.base64url, JsonProtoSpec.Base64.encode, triplet]

private theorem encode_split (raw : Bytes) (groups : Nat) (room : groups * 3 ≤ raw.length) :
    encode raw = encode (raw.take (groups * 3)) ++ encode (raw.drop (groups * 3)) := by
  cases groups with
  | zero => simp [JoseProtoSpec.base64url, JsonProtoSpec.Base64.encode]
  | succ groups =>
    match raw with
    | [] => simp at room
    | [_] | [_, _] => simp only [List.length_cons, List.length_nil] at room; omega
    | a :: b :: c :: rest =>
      have restRoom : groups * 3 ≤ rest.length := by
        simp only [List.length_cons] at room
        omega
      rw [show (groups + 1) * 3 = groups * 3 + 3 by omega]
      simp only [List.take_succ_cons, List.drop_succ_cons, encode_triplet]
      rw [encode_split rest groups restRoom, List.append_assoc]

private theorem drop_three {α : Type} (xs : List α) (i : Nat)
    (room : i + 3 ≤ xs.length) :
    xs.drop i = xs[i]'(by omega) :: xs[i + 1]'(by omega) :: xs[i + 2]'(by omega) ::
      xs.drop (i + 3) := by
  conv_lhs =>
    rw [List.drop_eq_getElem_cons (by omega : i < xs.length),
      List.drop_eq_getElem_cons (by omega : i + 1 < xs.length),
      List.drop_eq_getElem_cons (by omega : i + 2 < xs.length)]

private theorem set_four {α : Type} (xs : List α) (i : Nat) (a b c d : α)
    (room : i + 4 ≤ xs.length) :
    (((xs.set i a).set (i + 1) b).set (i + 2) c).set (i + 3) d =
      xs.take i ++ [a, b, c, d] ++ xs.drop (i + 4) := by
  have size : (xs.take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ xs.length)]
  have decomposed : xs = xs.take i ++ xs.drop i := (List.take_append_drop _ _).symm
  conv_lhs => rw [decomposed]
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
    List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  have tailRoom : 4 ≤ (xs.drop i).length := by simp; omega
  generalize tailEq : xs.drop i = tail at *
  cases tail with
  | nil => simp at tailRoom
  | cons x tail =>
    cases tail with
    | nil => simp at tailRoom
    | cons y tail =>
      cases tail with
      | nil => simp at tailRoom
      | cons z tail =>
        cases tail with
        | nil => simp at tailRoom
        | cons w tail =>
          rw [show xs.drop (i + 4) = tail by rw [← List.drop_drop, tailEq]; rfl]
          simp [size, List.append_assoc]

/-- The sequence of group-condition checks in the encoder loop. -/
inductive EncodeLoopChecks (groups : Nat) : Nat → Nat → Prop where
  | done : EncodeLoopChecks groups groups 1
  | next (more : group < groups) (rest : EncodeLoopChecks groups (group + 1) checks) :
      EncodeLoopChecks groups group (checks + 1)

/-- The loop writes just the requested triples. Each triplet costs one
group-condition check, followed by one stopping check. -/
theorem shared_encode_loop (input output : Slice U8) (groups group : Usize)
    (within : group.val ≤ groups.val)
    (readRoom : groups.val * 3 ≤ input.val.length)
    (writeRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_loop input output groups group ⦃ final =>
      final.val = output.val.take (group.val * 4) ++
        encode ((input.val.drop (group.val * 3)).take ((groups.val - group.val) * 3)) ++
        output.val.drop (groups.val * 4) ∧
      ∃ checks, EncodeLoopChecks groups.val group.val checks ∧
        checks = groups.val - group.val + 1 ∧ checks ≤ input.val.length / 3 + 1 ⦄ := by
  rw [base64.encode_loop]
  split
  next more =>
    have moreVal : group.val < groups.val := by simpa [UScalar.lt_equiv] using more
    have inputBound := input.length_ineq
    have outputBound := output.length_ineq
    simp only [lift, bind_ok]
    step as ⟨read, readVal⟩
    step as ⟨write, writeVal⟩
    step as ⟨a, aVal⟩
    step as ⟨readOne, readOneVal⟩
    step as ⟨b, bVal⟩
    step as ⟨readTwo, readTwoVal⟩
    step as ⟨c, cVal⟩
    step as ⟨base0, base0Val⟩
    step with alphabet_lookup as ⟨zero, zeroVal⟩
    step as ⟨out0, out0Val⟩
    step as ⟨loA, loAVal⟩
    step as ⟨loAShift, loAShiftVal⟩
    step as ⟨hiB, hiBVal⟩
    step as ⟨base1, base1Val⟩
    step with alphabet_lookup as ⟨one, oneVal⟩
    step as ⟨writeOne, writeOneVal⟩
    step as ⟨out1, out1Val⟩
    step as ⟨loB, loBVal⟩
    step as ⟨loBShift, loBShiftVal⟩
    step as ⟨hiC, hiCVal⟩
    step as ⟨base2, base2Val⟩
    step with alphabet_lookup as ⟨two, twoVal⟩
    step as ⟨writeTwo, writeTwoVal⟩
    step as ⟨out2, out2Val⟩
    step as ⟨base3, base3Val⟩
    step with alphabet_lookup as ⟨three, threeVal⟩
    step as ⟨writeThree, writeThreeVal⟩
    step as ⟨written, writtenVal⟩ by scalar_tac
    step with Usize.add_spec as ⟨next, nextVal⟩
    have changed : written.val = output.val.take (group.val * 4) ++ triplet a b c ++
        output.val.drop (next.val * 4) := by
      simp only [writtenVal, out2Val, out1Val, out0Val, Slice.set_val_eq, writeThreeVal, writeTwoVal,
        writeOneVal, zeroVal, oneVal, twoVal, threeVal, U8.cast_Usize_val_eq, base0Val, base1Val,
        base2Val, base3Val, loAVal, loAShiftVal, hiBVal, loBVal, loBShiftVal, hiCVal, triplet]
      rw [set_four output.val write.val _ _ _ _ (by omega), writeVal, nextVal]
      congr 2; omega
    have nextWriteRoom : groups.val * 4 ≤ written.val.length := by
      simpa [writtenVal, out2Val, out1Val, out0Val, Slice.set_val_eq] using writeRoom
    apply WP.spec_mono (shared_encode_loop input written groups next (by omega) readRoom nextWriteRoom)
    rintro final ⟨restBytes, checks, restChecks, count, _⟩
    have work : EncodeLoopChecks groups.val group.val (checks + 1) :=
      .next moreVal (nextVal ▸ restChecks)
    refine ⟨?_, checks + 1, work, by omega, by omega⟩
    have continued : input.val.drop (group.val * 3) = a :: b :: c :: input.val.drop (next.val * 3) := by
      rw [drop_three _ _ (by omega)]
      simp only [nextVal, aVal, bVal, cVal, readOneVal, readTwoVal, readVal,
        show (group.val + 1) * 3 = group.val * 3 + 3 by omega]
    have moreInput : (groups.val - group.val) * 3 = ((groups.val - next.val) * 3) + 3 := by omega
    rw [continued, moreInput, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, encode_triplet]
    have oldLength : (output.val.take (group.val * 4)).length = group.val * 4 := by
      simp [Nat.min_eq_left (by omega : group.val * 4 ≤ output.val.length)]
    have prefixLength : (output.val.take (group.val * 4) ++ triplet a b c).length = next.val * 4 := by
      simp only [List.length_append, oldLength, triplet, List.length_cons, List.length_nil, nextVal]
      omega
    have keepPrefix : written.val.take (next.val * 4) =
        output.val.take (group.val * 4) ++ triplet a b c := by
      rw [changed, ← prefixLength, List.take_left]
    have keepSuffix : written.val.drop (groups.val * 4) = output.val.drop (groups.val * 4) := by
      rw [changed, List.drop_append, prefixLength,
        List.drop_of_length_le (by rw [prefixLength]; omega), List.nil_append, List.drop_drop]
      rw [show next.val * 4 + (groups.val * 4 - next.val * 4) = groups.val * 4 by omega]
    rw [restBytes, keepPrefix, keepSuffix]
    simp only [List.append_assoc]
  next done =>
    have h : group.val = groups.val := by
      rw [UScalar.lt_equiv] at done
      omega
    rw [WP.spec_ok]
    constructor
    · simp [h, JoseProtoSpec.base64url, JsonProtoSpec.Base64.encode]
    · have stop : EncodeLoopChecks groups.val group.val 1 := by
        rw [h]
        exact .done
      exact ⟨1, stop, by omega, by omega⟩
termination_by groups.val - group.val
decreasing_by scalar_tac

private theorem set_tail_two (headBytes suffix : Bytes) (a b : U8) (room : 2 ≤ suffix.length) :
    ((headBytes ++ suffix).set headBytes.length a).set (headBytes.length + 1) b =
      headBytes ++ [a, b] ++ suffix.drop 2 := by
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  cases suffix with
  | nil => simp at room
  | cons x suffix =>
    cases suffix with
    | nil => simp at room
    | cons y rest => simp [List.append_assoc]

private theorem set_tail_three (headBytes suffix : Bytes) (a b c : U8) (room : 3 ≤ suffix.length) :
    (((headBytes ++ suffix).set headBytes.length a).set (headBytes.length + 1) b).set
        (headBytes.length + 2) c = headBytes ++ [a, b, c] ++ suffix.drop 3 := by
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
    List.set_append_right _ _ (by omega)]
  cases suffix with
  | nil => simp at room
  | cons x suffix =>
    cases suffix with
    | nil => simp at room
    | cons y suffix =>
      cases suffix with
      | nil => simp at room
      | cons z rest => simp [List.append_assoc]

/-- The translated encoder writes the canonical unpadded spelling, returns
its exact size, and leaves the remaining caller-owned bytes in place. -/
theorem shared_encode (input output : Slice U8) (room : (encode input.val).length ≤ output.length) :
    base64.encode input output ⦃ result =>
      ∃ size, result.1 = .Ok size ∧ size.val = (encode input.val).length ∧
        result.2.val = encode input.val ++ output.val.drop size.val ⦄ := by
  have inputBound := input.length_ineq
  have outputBound := output.length_ineq
  have roomVal : (encode input.val).length ≤ output.val.length := room
  have wireSize := JoseProtoSpec.base64url_length input.val
  unfold base64.encode
  simp only [lift, bind_ok]
  step as ⟨groups, groupsVal⟩
  step as ⟨remainder, remainderVal⟩
  have count : groups.val = input.val.length / 3 := groupsVal
  have extra : remainder.val = input.val.length % 3 := remainderVal
  apply WP.spec_bind (Pₘ := fun tailBytes =>
    tailBytes.val = if remainder.val = 0 then 0 else remainder.val + 1)
  · split
    next zero => simp [zero, WP.spec_ok]
    next nonzero =>
      have nonzeroVal : remainder.val ≠ 0 := fun eq => nonzero (UScalar.eq_of_val_eq eq)
      apply WP.spec_mono (Usize.add_spec (x := remainder) (y := 1#usize) (by scalar_tac))
      intro tailBytes tailVal
      simpa [nonzeroVal] using tailVal
  intro tailBytes tailVal
  have sizeSum : (encode input.val).length = groups.val * 4 + tailBytes.val := by
    rw [tailVal]
    split <;> omega
  step as ⟨available, availableVal⟩
  have availableCount : available.val = output.val.length / 4 := availableVal
  have someRoom : ¬ groups > available := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  rw [ite_eq_right someRoom]
  step as ⟨full, fullVal⟩
  step as ⟨free, freeVal, _⟩
  have freeCount : free.val = output.val.length - full.val := freeVal
  have enoughRoom : ¬ tailBytes > free := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  rw [ite_eq_right enoughRoom]
  -- The vector blocks leave the buffer of the scalar loop on the same groups,
  -- so the remaining loop returns what the scalar loop returns from group 0.
  apply WP.spec_bind (JsonProtoSpec.Base64.encode_start_continues input output groups count
    (by omega))
  rintro ⟨group, initial⟩ ⟨_, _, continues⟩
  have resumed := shared_encode_loop input output groups 0#usize (by scalar_tac) (by omega) (by omega)
  rw [← continues] at resumed
  apply WP.spec_bind resumed
  rintro middle ⟨middleVal, _⟩
  step as ⟨read, readVal⟩
  let front := encode (input.val.take read.val)
  let back := output.val.drop full.val
  have frontLength : front.length = full.val := by
    change (encode (input.val.take read.val)).length = _
    rw [JoseProtoSpec.base64url_length, List.length_take,
      Nat.min_eq_left (by omega : read.val ≤ input.val.length)]
    omega
  have middleLayout : middle.val = front ++ back := by
    simpa [front, back, readVal, fullVal] using middleVal
  have middleLength : middle.val.length = output.val.length := by
    rw [middleLayout, List.length_append, frontLength]
    simp only [back, List.length_drop]
    omega
  have rawSplit : encode input.val = front ++ encode (input.val.drop read.val) := by
    simpa [front, readVal] using encode_split input.val groups.val (by omega)
  have rawTailLength : (input.val.drop read.val).length = remainder.val := by
    simp only [List.length_drop]
    omega
  have backLength : back.length = output.val.length - full.val := List.length_drop
  have backDrop (n : Nat) : back.drop n = output.val.drop (full.val + n) := by
    simp [back, List.drop_drop]
  have finish (final : Slice U8)
      (layout : final.val = encode input.val ++ output.val.drop (encode input.val).length) :
      (do
        let n ← full + tailBytes
        ok ((.Ok n : core.result.Result Usize base64.Error), final)) ⦃ result =>
        ∃ size, result.1 = .Ok size ∧ size.val = (encode input.val).length ∧
          result.2.val = encode input.val ++ output.val.drop size.val ⦄ := by
    step as ⟨n, nVal⟩
    have h : n.val = (encode input.val).length := by omega
    exact ⟨n, rfl, h, by simpa [h] using layout⟩
  have remainderCases : remainder = 0#usize ∨ remainder = 1#usize ∨ remainder = 2#usize := by
    have bounded : remainder.val = 0 ∨ remainder.val = 1 ∨ remainder.val = 2 := by omega
    rcases bounded with zero | one | two
    · exact Or.inl (UScalar.eq_of_val_eq zero)
    · exact Or.inr (Or.inl (UScalar.eq_of_val_eq one))
    · exact Or.inr (Or.inr (UScalar.eq_of_val_eq two))
  rcases remainderCases with zero | one | two
  · have noTail : input.val.drop read.val = [] := by
      apply List.length_eq_zero_iff.mp
      simpa [zero] using rawTailLength
    simp only [zero, show (0#usize : Usize) ≠ 1#usize by decide,
      show (0#usize : Usize) ≠ 2#usize by decide, ite_false, bind_ok]
    apply finish
    have cap : tailBytes.val = 0 := by simp [tailVal, zero]
    have total : (encode input.val).length = full.val := by omega
    rw [total, middleLayout, rawSplit, noTail]
    simp [JoseProtoSpec.base64url, JsonProtoSpec.Base64.encode, back]
  · have oneVal : remainder.val = 1 := by simp [one]
    have tailSize : tailBytes.val = 2 := by simp [tailVal, oneVal]
    simp only [one, ↓reduceIte, show (1#usize : Usize) ≠ 2#usize by decide, bind_ok]
    step as ⟨a, aVal⟩
    step as ⟨d0, d0Val⟩
    step with alphabet_lookup as ⟨symbol0, symbol0Val⟩
    step as ⟨out0, out0Val⟩
    step as ⟨low, lowVal⟩
    step as ⟨d1, d1Val⟩
    step with alphabet_lookup as ⟨symbol1, symbol1Val⟩
    step with Usize.add_spec as ⟨next, nextVal⟩
    step as ⟨final, finalVal⟩
    apply finish
    have rawTail : input.val.drop read.val = [a] := by
      rw [List.drop_eq_getElem_cons (by omega : read.val < input.val.length), aVal,
        List.drop_of_length_le (by omega : input.val.length ≤ read.val + 1)]
    have wrote : final.val = front ++ [symbol0, symbol1] ++ back.drop 2 := by
      simp only [finalVal, out0Val, Slice.set_val_eq, nextVal, middleLayout, ← frontLength]
      exact set_tail_two _ _ _ _ (by omega)
    rw [wrote, backDrop, show (encode input.val).length = full.val + 2 by omega, rawSplit, rawTail]
    simp [JoseProtoSpec.base64url, JsonProtoSpec.Base64.encode, symbol0Val, symbol1Val,
      d0Val, d1Val, lowVal, List.append_assoc]
  · have twoVal : remainder.val = 2 := by simp [two]
    have tailSize : tailBytes.val = 3 := by simp [tailVal, twoVal]
    simp only [two, ↓reduceIte, show (2#usize : Usize) ≠ 1#usize by decide, bind_ok]
    step as ⟨a, aVal⟩
    step as ⟨more, moreVal⟩
    step as ⟨b, bVal⟩
    step as ⟨d0, d0Val⟩
    step with alphabet_lookup as ⟨symbol0, symbol0Val⟩
    step as ⟨out0, out0Val⟩
    step as ⟨lowA, lowAVal⟩
    step as ⟨shifted, shiftedVal⟩
    step as ⟨highB, highBVal⟩
    step as ⟨d1, d1Val⟩
    step with alphabet_lookup as ⟨symbol1, symbol1Val⟩
    step with Usize.add_spec as ⟨next, nextVal⟩
    step as ⟨out1, out1Val⟩
    step as ⟨lowB, lowBVal⟩
    step as ⟨d2, d2Val⟩
    step with alphabet_lookup as ⟨symbol2, symbol2Val⟩
    step as ⟨last, lastVal⟩
    step as ⟨final, finalVal⟩
    apply finish
    have rawTail : input.val.drop read.val = [a, b] := by
      rw [List.drop_eq_getElem_cons (by omega : read.val < input.val.length),
        List.drop_eq_getElem_cons (by omega : read.val + 1 < input.val.length)]
      simp only [aVal, bVal, moreVal,
        List.drop_of_length_le (by omega : input.val.length ≤ read.val + 1 + 1)]
    have wrote : final.val = front ++ [symbol0, symbol1, symbol2] ++ back.drop 3 := by
      simp only [finalVal, out1Val, out0Val, Slice.set_val_eq, nextVal, lastVal, middleLayout, ← frontLength]
      exact set_tail_three _ _ _ _ _ (by omega)
    rw [wrote, backDrop, show (encode input.val).length = full.val + 3 by omega, rawSplit, rawTail]
    simp [JoseProtoSpec.base64url, JsonProtoSpec.Base64.encode, symbol0Val, symbol1Val, symbol2Val,
      d0Val, d1Val, d2Val, lowAVal, shiftedVal, highBVal, lowBVal, List.append_assoc]

/-- The actual Rust `JsonBase64` adapter discharges the JOSE encoding law. -/
theorem json_base64_encodes : Encodes64
    fictionet_proto_jose.indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url
    JoseProtoSpec.base64url := by
  intro raw output room
  obtain ⟨⟨result, final⟩, runs, size, shape, count, bytes⟩ := ok_of_spec (shared_encode raw output room)
  change result = .Ok size at shape
  change final.val = encode raw.val ++ output.val.drop size.val at bytes
  subst result
  refine ⟨size, final, ?_, count, bytes⟩
  simp [fictionet_proto_jose.indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.encode, runs]

end JoseCodec

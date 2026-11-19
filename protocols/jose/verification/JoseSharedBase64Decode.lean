module

public import WirePrelude
public import JoseBase64
public import JoseDecodeSound
public import FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url
import all FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url_decode
public import JsonProtoSpec.Base64Refines
import all JsonProtoSpec.Base64
import all JsonProtoSpec.Base64Refines
import all FictionetProtoJson.Groups.base64_sextet

public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_json

namespace JoseCodec

local notation "digit" => JsonProtoSpec.Base64.digit

private theorem digit_at (input : Slice U8) (index offset : Nat)
    (indexFits : index < input.val.length) (offsetFits : offset < input.val.length)
    (equal : index = offset) :
    digit input.val[index].val = digit input.val[offset].val := by
  subst offset
  rfl

private theorem set_three {α : Type} (xs : List α) (i : Nat) (a b c : α)
    (room : i + 3 ≤ xs.length) :
    ((xs.set i a).set (i + 1) b).set (i + 2) c =
      xs.take i ++ [a, b, c] ++ xs.drop (i + 3) := by
  have size : (xs.take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ xs.length)]
  conv_lhs => rw [← List.take_append_drop i xs]
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
    List.set_append_right _ _ (by omega)]
  have tailRoom : 3 ≤ (xs.drop i).length := by simp; omega
  generalize tailEq : xs.drop i = tail at *
  match tail with
  | [] | [_] | [_, _] => simp at tailRoom
  | x :: y :: z :: tail =>
    rw [show xs.drop (i + 3) = tail by rw [← List.drop_drop, tailEq]; rfl]
    simp [size, List.append_assoc]

private theorem sextet_ok {b : Nat} (d : U8)
    (h : JsonProtoSpec.Base64.digitOutcome (.Ok d) = some (digit b)) :
    digit b = some d.val ∧ d.val < 64 := by
  have eq : digit b = some d.val := by simpa [JsonProtoSpec.Base64.digitOutcome] using h.symm
  exact ⟨eq, (JsonProtoSpec.Base64.symbol_of_digit eq).1⟩

private theorem sextet_error {b : Nat} {e : base64.Error}
    (h : JsonProtoSpec.Base64.digitOutcome (.Err e) = some (digit b)) :
    e = .InvalidCharacter ∧ digit b = none := by
  cases e <;> simp_all [JsonProtoSpec.Base64.digitOutcome]

private theorem byte_eq {b : U8} {n : Nat} (h : b.val = n) : b = byte n := by
  rw [← h, byte_val_self]

private theorem bytes_of_values (bytes : List U8) : (bytes.map fun b => b.val).map byte = bytes := by
  simp [List.map_map, Function.comp_def, byte_val_self]

def groupDigits (input : Slice U8) (read : Nat) (room : read + 4 ≤ input.val.length) :
    Option (List U8) := do
  let p ← digit input.val[read].val
  let q ← digit input.val[read + 1].val
  let r ← digit input.val[read + 2].val
  let s ← digit input.val[read + 3].val
  pure [byte (p * 4 + q / 16), byte (q % 16 * 16 + r / 4), byte (r % 4 * 64 + s)]

/-- A translated complete group accepts exactly four digits, writes their
three decoded octets, and preserves both surrounding slices. -/
theorem shared_decode_group (input output : Slice U8) (read write : Usize)
    (readRoom : read.val + 4 ≤ input.val.length)
    (writeRoom : write.val + 3 ≤ output.val.length) :
    base64.decode_group input output read write ⦃ result =>
      match groupDigits input read.val readRoom with
      | none => result = (.Err .InvalidCharacter, output)
      | some raw => result.1 = .Ok () ∧
        result.2.val = output.val.take write.val ++ raw ++ output.val.drop (write.val + 3) ⦄ := by
  apply WP.spec_mono (JsonProtoSpec.Base64.decode_group_refines input output read write readRoom writeRoom)
  rintro ⟨status, result⟩ effect
  have first : read.val < input.val.length := by omega
  have second : read.val + 1 < input.val.length := by omega
  have third : read.val + 2 < input.val.length := by omega
  have fourth : read.val + 3 < input.val.length := by omega
  simp only [groupDigits, JsonProtoSpec.Base64.groupDigits, List.getElem?_eq_getElem first,
    List.getElem?_eq_getElem second, List.getElem?_eq_getElem third, List.getElem?_eq_getElem fourth,
    Option.bind_some] at effect ⊢
  cases pValue : digit input.val[read.val].val with
  | none => simpa [pValue] using effect
  | some p =>
    cases qValue : digit input.val[read.val + 1].val with
    | none => simpa [pValue, qValue] using effect
    | some q =>
      cases rValue : digit input.val[read.val + 2].val with
      | none => simpa [pValue, qValue, rValue] using effect
      | some r =>
        cases sValue : digit input.val[read.val + 3].val with
        | none => simpa [pValue, qValue, rValue, sValue] using effect
        | some s =>
          simp only [pValue, qValue, rValue, sValue] at effect
          refine ⟨effect.1, ?_⟩
          simpa only [JsonProtoSpec.Base64.decodeGroupBytes, List.map_set, bytes_of_values,
            set_three _ _ _ _ _ writeRoom] using congrArg (List.map byte) effect.2

def tailDigits (input : Slice U8) (read : Nat)
    (size : read + 2 = input.val.length ∨ read + 3 = input.val.length) :
    Except base64.Error (List U8) :=
  match digit input.val[read].val, digit input.val[read + 1].val with
  | some p, some q =>
    if two : read + 2 = input.val.length then
      if q % 16 = 0 then .ok [byte (p * 4 + q / 16)] else .error .NonCanonicalTail
    else
      match digit input.val[read + 2].val with
      | none => .error .InvalidCharacter
      | some r =>
        if r % 4 = 0 then
          .ok [byte (p * 4 + q / 16), byte (q % 16 * 16 + r / 4)]
        else .error .NonCanonicalTail
  | _, _ => .error .InvalidCharacter

private theorem set_one {α : Type} (xs : List α) (i : Nat) (a : α)
    (room : i + 1 ≤ xs.length) :
    xs.set i a = xs.take i ++ [a] ++ xs.drop (i + 1) := by
  have size : (xs.take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ xs.length)]
  conv_lhs => rw [← List.take_append_drop i xs]
  rw [List.set_append_right _ _ (by omega)]
  simp only [size, Nat.sub_self, List.append_assoc, List.singleton_append]
  rw [List.drop_eq_getElem_cons (by omega : i < xs.length)]
  rfl

private theorem set_two {α : Type} (xs : List α) (i : Nat) (a b : α)
    (room : i + 2 ≤ xs.length) :
    (xs.set i a).set (i + 1) b = xs.take i ++ [a, b] ++ xs.drop (i + 2) := by
  have size : (xs.take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ xs.length)]
  conv_lhs => rw [← List.take_append_drop i xs]
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  have tailRoom : 2 ≤ (xs.drop i).length := by simp; omega
  generalize tailEq : xs.drop i = tail at *
  match tail with
  | [] | [_] => simp at tailRoom
  | x :: y :: tail =>
    rw [show xs.drop (i + 2) = tail by rw [← List.drop_drop, tailEq]; rfl]
    simp [size, List.append_assoc]

/-- Both translated terminal group sizes enforce the alphabet and check
the unused bits before writing any octets. -/
theorem shared_decode_tail (input output : Slice U8) (read write : Usize)
    (size : read.val + 2 = input.val.length ∨ read.val + 3 = input.val.length)
    (writeRoom : write.val + (input.val.length - read.val - 1) ≤ output.val.length) :
    base64.decode_tail input output read write ⦃ result =>
      match tailDigits input read.val size with
      | .error error => result = (.Err error, output)
      | .ok raw => result.1 = .Ok () ∧
        result.2.val = output.val.take write.val ++ raw ++ output.val.drop (write.val + raw.length) ⦄ := by
  unfold base64.decode_tail tailDigits
  have inBound := input.length_ineq
  have outBound := output.length_ineq
  have readTwo : read.val + 2 ≤ input.val.length := by omega
  step as ⟨b, hB⟩
  step with JsonProtoSpec.Base64.sextet_refines as ⟨first, hFirst⟩
  rw [hB] at hFirst
  cases first with
  | Err err =>
    obtain ⟨rfl, invalid⟩ := sextet_error hFirst
    simp [invalid, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok p =>
    obtain ⟨firstDigit, pBound⟩ := sextet_ok p hFirst
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, firstDigit]
    step as ⟨i, hi⟩
    step as ⟨b, hB⟩
    step with JsonProtoSpec.Base64.sextet_refines as ⟨second, hSecond⟩
    rw [hB, digit_at input _ (read.val + 1) _ (by omega) hi] at hSecond
    cases second with
    | Err err =>
      obtain ⟨rfl, invalid⟩ := sextet_error hSecond
      simp [invalid, WP.spec_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok q =>
      obtain ⟨secondDigit, qBound⟩ := sextet_ok q hSecond
      simp only [bind_ok, secondDigit]
      step as ⟨len, hLen, _⟩
      by_cases two : read.val + 2 = input.val.length
      · have lenTwo : len = 2#usize := UScalar.eq_of_val_eq (by scalar_tac)
        simp only [lenTwo, ↓reduceIte, dite_eq_left two]
        step as ⟨unused, unusedVal⟩
        split
        next reject =>
          have nonzero : q.val % 16 ≠ 0 := by scalar_tac
          simp [nonzero, WP.spec_ok]
        next accept =>
          have zero : q.val % 16 = 0 := by scalar_tac
          have room : write.val + 1 ≤ output.val.length := by omega
          step* by scalar_tac
          simp only [zero, ↓reduceIte]
          change output1.val = output.val.take write.val ++ _ ++ output.val.drop (write.val + 1)
          rw [output1_post, Slice.set_val_eq, byte_eq (i8_post.trans (by rw [i6_post, i7_post]))]
          exact set_one _ _ _ room
      · have lenNotTwo : len ≠ 2#usize := by intro h; scalar_tac
        have three : read.val + 3 = input.val.length := size.resolve_left two
        simp only [ite_eq_right lenNotTwo, dite_eq_right two]
        step as ⟨i, hi⟩
        step as ⟨b, hB⟩
        step with JsonProtoSpec.Base64.sextet_refines as ⟨third, hThird⟩
        rw [hB, digit_at input _ (read.val + 2) _ (by omega) hi] at hThird
        cases third with
        | Err err =>
          obtain ⟨rfl, invalid⟩ := sextet_error hThird
          simp [invalid, WP.spec_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok r =>
          obtain ⟨thirdDigit, rBound⟩ := sextet_ok r hThird
          simp only [bind_ok, thirdDigit]
          step as ⟨unused, unusedVal⟩
          split
          next reject =>
            have nonzero : r.val % 4 ≠ 0 := by scalar_tac
            simp [nonzero, WP.spec_ok]
          next accept =>
            have zero : r.val % 4 = 0 := by scalar_tac
            have room : write.val + 2 ≤ output.val.length := by omega
            step* by scalar_tac
            simp only [zero, ↓reduceIte]
            change output2.val = output.val.take write.val ++ _ ++ output.val.drop (write.val + 2)
            rw [output2_post, output1_post]
            simp only [Slice.set_val_eq, i15_post]
            rw [byte_eq (i10_post.trans (by rw [i8_post, i9_post])),
              byte_eq (i14_post.trans (by rw [i12_post, i11_post, i13_post]))]
            exact set_two _ _ _ _ room

def fullGroupDigits (input : Slice U8) (read count : Nat)
    (room : read + count * 4 ≤ input.val.length) : Option (List U8) :=
  match count with
  | 0 => some []
  | k + 1 => do
    let raw ← groupDigits input read (by omega)
    let tail ← fullGroupDigits input (read + 4) k (by omega)
    pure (raw ++ tail)

private theorem groupDigits_length (input : Slice U8) (read : Nat)
    (room : read + 4 ≤ input.val.length) {raw : List U8}
    (decoded : groupDigits input read room = some raw) : raw.length = 3 := by
  unfold groupDigits at decoded
  cases h : digit input.val[read].val <;> simp [h] at decoded
  cases h : digit input.val[read + 1].val <;> simp [h] at decoded
  cases h : digit input.val[read + 2].val <;> simp [h] at decoded
  cases h : digit input.val[read + 3].val <;> simp [h] at decoded
  cases decoded
  rfl

private theorem prefix_splice {α : Type} (old fresh : List α) (start stop : Nat)
    (room : start + fresh.length ≤ stop) (stopFits : stop ≤ old.length) :
    (old.take start ++ fresh ++ old.drop (start + fresh.length)).take stop =
      old.take start ++ fresh ++ (old.drop (start + fresh.length)).take (stop - (start + fresh.length)) := by
  have sz : (old.take start ++ fresh).length = start + fresh.length := by
    simp [Nat.min_eq_left (by omega : start ≤ old.length)]
  rw [List.take_append, sz, List.take_of_length_le (by omega : stop ≥ (old.take start ++ fresh).length)]

private theorem suffix_splice {α : Type} (old fresh : List α) (start stop : Nat)
    (room : start + fresh.length ≤ stop) (stopFits : stop ≤ old.length) :
    (old.take start ++ fresh ++ old.drop (start + fresh.length)).drop stop = old.drop stop := by
  have sz : (old.take start ++ fresh).length = start + fresh.length := by
    simp [Nat.min_eq_left (by omega : start ≤ old.length)]
  rw [List.drop_append, sz, List.drop_of_length_le (by omega : (old.take start ++ fresh).length ≤ stop), List.nil_append,
    List.drop_drop, show start + fresh.length + (stop - (start + fresh.length)) = stop by omega]

/-- The loop processes exactly the requested complete groups. A successful
run writes their octets contiguously and preserves the surrounding bytes. -/
theorem shared_decode_groups (input output : Slice U8) (groups group : Usize)
    (within : group.val ≤ groups.val)
    (readRoom : groups.val * 4 ≤ input.val.length)
    (writeRoom : groups.val * 3 ≤ output.val.length) :
    base64.decode_groups_loop input output groups group ⦃ result =>
      match fullGroupDigits input (group.val * 4) (groups.val - group.val) (by omega) with
      | none => result.1 = .Err .InvalidCharacter
      | some raw => result.1 = .Ok () ∧
        result.2.val = output.val.take (group.val * 3) ++ raw ++ output.val.drop (groups.val * 3) ⦄ := by
  rw [base64.decode_groups_loop]
  split
  next more =>
    have moreVal : group.val < groups.val := by simpa [UScalar.lt_equiv] using more
    have inBound := input.length_ineq
    have outBound := output.length_ineq
    step as ⟨read, hRead⟩
    step as ⟨write, hWrite⟩
    step with shared_decode_group as ⟨status, updated, hGroup⟩
    have count : groups.val - group.val = (groups.val - (group.val + 1)) + 1 := by omega
    have align : ∀ (h₁ : read.val + 4 ≤ input.val.length)
        (h₂ : group.val * 4 + 4 ≤ input.val.length),
        groupDigits input read.val h₁ = groupDigits input (group.val * 4) h₂ := by
      rw [hRead]
      intros
      rfl
    rw [align _ (by omega)] at hGroup
    have unfoldCount : ∀ (h₁ : group.val * 4 + (groups.val - group.val) * 4 ≤ input.val.length)
        (h₂ : group.val * 4 + (groups.val - (group.val + 1) + 1) * 4 ≤ input.val.length),
        fullGroupDigits input (group.val * 4) (groups.val - group.val) h₁ =
          fullGroupDigits input (group.val * 4) (groups.val - (group.val + 1) + 1) h₂ := by
      rw [count]
      intros
      rfl
    rw [unfoldCount _ (by omega), fullGroupDigits]
    cases first : groupDigits input (group.val * 4) (by omega) with
    | none =>
      rw [first] at hGroup
      obtain ⟨rfl, rfl⟩ := hGroup
      simp [WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some raw =>
      rw [first] at hGroup
      obtain ⟨rfl, spliced⟩ := hGroup
      have rawLength := groupDigits_length _ _ _ first
      rw [hWrite, show group.val * 3 + 3 = group.val * 3 + raw.length by omega] at spliced
      have updatedLength : updated.val.length = output.val.length := by
        rw [spliced]
        simp [Nat.min_eq_left (by omega : group.val * 3 ≤ output.val.length)]
        omega
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step as ⟨nextGroup, hNext⟩
      have smaller : groups.val - nextGroup.val < groups.val - group.val := by omega
      apply WP.spec_mono (shared_decode_groups input updated groups nextGroup
        (by omega) readRoom (by omega))
      intro result hResult
      have nextRead : nextGroup.val * 4 = group.val * 4 + 4 := by omega
      have nextCount : groups.val - nextGroup.val = groups.val - (group.val + 1) := by omega
      have nextWrite : nextGroup.val * 3 = group.val * 3 + raw.length := by omega
      have align : ∀ (h₁ : nextGroup.val * 4 + (groups.val - nextGroup.val) * 4 ≤ input.val.length)
          (h₂ : group.val * 4 + 4 + (groups.val - (group.val + 1)) * 4 ≤ input.val.length),
          fullGroupDigits input (nextGroup.val * 4) (groups.val - nextGroup.val) h₁ =
            fullGroupDigits input (group.val * 4 + 4) (groups.val - (group.val + 1)) h₂ := by
        rw [nextRead, nextCount]
        intros
        rfl
      rw [align _ (by omega)] at hResult
      cases rest : fullGroupDigits input (group.val * 4 + 4) (groups.val - (group.val + 1)) (by omega) with
      | none => simpa [rest] using hResult
      | some tail =>
        rw [rest] at hResult
        obtain ⟨success, written⟩ := hResult
        change result.1 = .Ok () ∧
          result.2.val = output.val.take (group.val * 3) ++ (raw ++ tail) ++ output.val.drop (groups.val * 3)
        refine ⟨success, ?_⟩
        rw [written, nextWrite, spliced, prefix_splice _ _ _ _ (by omega) (by omega),
          suffix_splice _ _ _ _ (by omega) (by omega)]
        simp [List.append_assoc]
  next done =>
    have equal : groups.val = group.val := by rw [UScalar.lt_equiv] at done; omega
    have zero : ∀ h₁ : group.val * 4 + (groups.val - group.val) * 4 ≤ input.val.length,
        fullGroupDigits input (group.val * 4) (groups.val - group.val) h₁ = some [] := by
      rw [show groups.val - group.val = 0 by omega]
      intro
      rfl
    rw [zero]
    simp [equal, WP.spec_ok]
termination_by groups.val - group.val

/-- One check for every entry to the translated complete-group loop. An
invalid group stops at its own check, while successful groups continue. -/
inductive DecodeGroupsRun (input : Slice U8) (groups : Usize) :
    Slice U8 → Usize → core.result.Result Unit base64.Error × Slice U8 → Nat → Prop where
  | done {group : Usize} {output : Slice U8} (stop : ¬ group < groups) :
      DecodeGroupsRun input groups output group (.Ok (), output) 1
  | invalid {group read write : Usize} {output updated : Slice U8} (more : group < groups)
      (readIndex : group * 4#usize = ok read) (writeIndex : group * 3#usize = ok write)
      (decoded : base64.decode_group input output read write = ok (.Err error, updated)) :
      DecodeGroupsRun input groups output group (.Err error, updated) 1
  | advance {group read write next : Usize} {output updated : Slice U8} (more : group < groups)
      (readIndex : group * 4#usize = ok read) (writeIndex : group * 3#usize = ok write)
      (decoded : base64.decode_group input output read write = ok (.Ok (), updated))
      (increment : group + 1#usize = ok next) (nextVal : next.val = group.val + 1)
      (rest : DecodeGroupsRun input groups updated next result checks) :
      DecodeGroupsRun input groups output group result (checks + 1)

theorem DecodeGroupsRun.realizes {input : Slice U8} {groups group : Usize}
    {output : Slice U8} {result : core.result.Result Unit base64.Error × Slice U8} {checks : Nat}
    (run : DecodeGroupsRun input groups output group result checks) :
    base64.decode_groups_loop input output groups group = ok result := by
  induction run with
  | done stop => rw [base64.decode_groups_loop]; simp [stop]
  | invalid more readIndex writeIndex decoded =>
    rw [base64.decode_groups_loop]
    simp [more, readIndex, writeIndex, decoded, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | advance more readIndex writeIndex decoded increment _ _ ih =>
    rw [base64.decode_groups_loop]
    simp [more, readIndex, writeIndex, decoded, core.result.Result.Insts.CoreOpsTry.branch,
      increment, ih]

theorem DecodeGroupsRun.checks_le {input : Slice U8} {groups group : Usize}
    {output : Slice U8} {result : core.result.Result Unit base64.Error × Slice U8} {checks : Nat}
    (run : DecodeGroupsRun input groups output group result checks) :
    checks ≤ groups.val - group.val + 1 := by
  induction run with
  | done => omega
  | invalid => omega
  | advance more _ _ _ _ nextVal _ bound =>
    rw [UScalar.lt_equiv] at more
    omega

/-- Every in-bounds invocation of the translated group loop has a finite
trace. It performs at most one check per remaining group and one stop check. -/
theorem shared_decode_groups_work (input output : Slice U8) (groups group : Usize)
    (readRoom : groups.val * 4 ≤ input.val.length)
    (writeRoom : groups.val * 3 ≤ output.val.length) :
    base64.decode_groups_loop input output groups group ⦃ result =>
      result.2.val.length = output.val.length ∧
        ∃ checks, DecodeGroupsRun input groups output group result checks ∧
          checks ≤ input.val.length / 4 + 1 ⦄ := by
  by_cases more : group < groups
  · have moreVal : group.val < groups.val := by simpa [UScalar.lt_equiv] using more
    have inBound := input.length_ineq
    have outBound := output.length_ineq
    obtain ⟨read, readIndex, readVal⟩ := ok_of_spec
      (Usize.mul_spec (x := group) (y := 4#usize) (by scalar_tac))
    obtain ⟨write, writeIndex, writeVal⟩ := ok_of_spec
      (Usize.mul_spec (x := group) (y := 3#usize) (by scalar_tac))
    have readFits : read.val + 4 ≤ input.val.length := by scalar_tac
    have writeFits : write.val + 3 ≤ output.val.length := by scalar_tac
    obtain ⟨⟨status, updated⟩, decoded, post⟩ := ok_of_spec
      (shared_decode_group input output read write readFits writeFits)
    cases groupDigitsEq : groupDigits input read.val readFits with
    | none =>
      rw [groupDigitsEq] at post
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj post
      have run := DecodeGroupsRun.invalid more readIndex writeIndex decoded
      rw [run.realizes, WP.spec_ok]
      exact ⟨rfl, 1, run, by omega⟩
    | some raw =>
      rw [groupDigitsEq] at post
      obtain ⟨rfl, spliced⟩ := post
      have updatedLength : updated.val.length = output.val.length := by
        have rawLength := groupDigits_length _ _ _ groupDigitsEq
        simp [spliced, rawLength, Nat.min_eq_left (by omega : write.val ≤ output.val.length)]
        omega
      obtain ⟨next, increment, nextVal⟩ := ok_of_spec
        (Usize.add_spec (x := group) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = group.val + 1 := by simpa using nextVal
      have smaller : groups.val - next.val < groups.val - group.val := by omega
      obtain ⟨result, _, resultLength, checks, rest, _⟩ := ok_of_spec
        (shared_decode_groups_work input updated groups next readRoom (by omega))
      have run := DecodeGroupsRun.advance more readIndex writeIndex decoded increment nextVal rest
      rw [run.realizes, WP.spec_ok]
      exact ⟨resultLength.trans updatedLength, checks + 1, run, by have := run.checks_le; omega⟩
  · have run := DecodeGroupsRun.done (input := input) (output := output) more
    rw [run.realizes, WP.spec_ok]
    exact ⟨rfl, 1, run, by omega⟩
termination_by groups.val - group.val

private theorem fullGroupDigits_length (input : Slice U8) (read count : Nat)
    (room : read + count * 4 ≤ input.val.length) {raw : List U8}
    (decoded : fullGroupDigits input read count room = some raw) : raw.length = count * 3 := by
  induction count generalizing read raw with
  | zero => simpa [fullGroupDigits] using congrArg (Option.map List.length) decoded.symm
  | succ count ih =>
    rw [fullGroupDigits] at decoded
    cases hd : groupDigits input read (by omega) <;> simp only [hd] at decoded
    case none => contradiction
    case some group =>
      cases ht : fullGroupDigits input (read + 4) count (by omega) <;> simp only [ht] at decoded
      case none => contradiction
      case some tail =>
        have same : group ++ tail = raw := Option.some.inj decoded
        rw [← same, List.length_append, groupDigits_length _ _ _ hd, ih _ _ ht]
        omega

private theorem tailDigits_length (input : Slice U8) (read : Nat)
    (size : read + 2 = input.val.length ∨ read + 3 = input.val.length) {raw : List U8}
    (decoded : tailDigits input read size = .ok raw) : raw.length = input.val.length - read - 1 := by
  unfold tailDigits at decoded
  split at decoded
  next p q =>
    split at decoded
    next two =>
      split at decoded
      · cases decoded
        simp
        omega
      · contradiction
    next notTwo =>
      split at decoded
      · contradiction
      · split at decoded
        · cases decoded
          simp
          omega
        · contradiction
  next => contradiction

def sharedDecodedBytes (input : Slice U8) : Option (List U8) := do
  let groups ← fullGroupDigits input 0 (input.val.length / 4) (by omega)
  if input.val.length % 4 = 0 then some groups
  else if tailFits : input.val.length / 4 * 4 + 2 = input.val.length ∨
      input.val.length / 4 * 4 + 3 = input.val.length then
    match tailDigits input (input.val.length / 4 * 4) tailFits with
    | .ok tail => some (groups ++ tail)
    | .error _ => none
  else none

private theorem sharedDecodedBytes_length (input : Slice U8) {raw : List U8}
    (decoded : sharedDecodedBytes input = some raw) : raw.length = input.val.length * 3 / 4 := by
  unfold sharedDecodedBytes at decoded
  cases h : fullGroupDigits input 0 (input.val.length / 4) (by omega) with
  | none => simp [h] at decoded
  | some groupBytes =>
    simp only [h] at decoded
    have plen := fullGroupDigits_length _ _ _ _ h
    split at decoded
    · cases decoded
      omega
    · split at decoded
      next fits =>
        cases ht : tailDigits input (input.val.length / 4 * 4) fits <;> rw [ht] at decoded
        case ok tail =>
          have tlen := tailDigits_length _ _ _ ht
          cases decoded
          simp
          omega
        case error => contradiction
      next => contradiction

/-- With enough output capacity, the translated entry point writes exactly
the octets selected by the complete groups and the canonical tail. Every
call terminates with an ordinary Rust result. -/
theorem shared_decode (input output : Slice U8) :
    base64.decode input output ⦃ result =>
      match sharedDecodedBytes input with
      | some raw =>
        if raw.length ≤ output.val.length then
          ∃ n, result.1 = .Ok n ∧ n.val = raw.length ∧
            result.2.val = raw ++ output.val.drop n.val
        else result.1 = .Err .OutputTooSmall
      | none => ∃ e, result.1 = .Err e ⦄ := by
  unfold base64.decode
  have inBound := input.length_ineq
  have outBound := output.length_ineq
  step as ⟨groups, hGroups⟩
  step as ⟨remainder, hRemainder⟩
  have groupCount : groups.val = input.val.length / 4 := by simpa using hGroups
  have tailCount : remainder.val = input.val.length % 4 := by simpa using hRemainder
  let groupBytes : Option (List U8) := fullGroupDigits input 0 (input.val.length / 4) (by omega)
  by_cases one : remainder = 1#usize
  · have oneVal : input.val.length % 4 = 1 := by scalar_tac
    have noTail : ¬(input.val.length / 4 * 4 + 2 = input.val.length ∨
        input.val.length / 4 * 4 + 3 = input.val.length) := by omega
    have noDecoded : sharedDecodedBytes input = none := by
      unfold sharedDecodedBytes
      change (groupBytes >>= _) = none
      cases groupBytes <;> simp [oneVal, noTail]
    simp [one, noDecoded, WP.spec_ok]
  · simp only [ite_eq_right one]
    have remainderNotOne : input.val.length % 4 ≠ 1 := by
      intro h
      exact one (UScalar.eq_of_val_eq (by scalar_tac))
    step as ⟨full, hFull⟩
    apply WP.spec_bind (Pₘ := fun tail => tail.val = remainder.val - 1)
    · split
      next zero => simp [zero, WP.spec_ok]
      next nonzero =>
        have positive : 1 ≤ remainder.val := by scalar_tac
        apply WP.spec_mono (Usize.sub_spec (x := remainder) (y := 1#usize) (by scalar_tac))
        intro tail rounded
        exact rounded.1
    · intro tail hTail
      have decodedSize : full.val + tail.val = input.val.length * 3 / 4 := by omega
      step as ⟨written, hWritten⟩
      have writtenSize : written.val = input.val.length * 3 / 4 := hWritten.trans decodedSize
      by_cases fits : written.val ≤ output.val.length
      swap
      · have tooSmall : written > Slice.len output := by scalar_tac
        simp only [ite_eq_left tooSmall, WP.spec_ok]
        cases he : sharedDecodedBytes input with
        | none => exact ⟨_, rfl⟩
        | some raw =>
          have rawSize := sharedDecodedBytes_length input he
          have notFits : ¬raw.length ≤ output.val.length := by omega
          simp [notFits]
      have enough : ¬written > Slice.len output := by scalar_tac
      simp only [ite_eq_right enough]
      have readRoom : groups.val * 4 ≤ input.val.length := by omega
      have writeRoom : groups.val * 3 ≤ output.val.length := by omega
      -- The vector blocks leave the buffer of the scalar loop on the same groups,
      -- so the remaining loop returns what the scalar loop returns from group 0.
      apply WP.spec_bind (JsonProtoSpec.Base64.decode_start_continues input output groups
        groupCount writeRoom)
      rintro ⟨group, initial⟩ ⟨_, _, continues⟩
      have resumed := shared_decode_groups input output groups 0#usize (by scalar_tac) readRoom writeRoom
      rw [base64.decode_groups, base64.decode_groups] at continues
      rw [← continues] at resumed
      apply WP.spec_bind resumed
      intro grouped hGrouped
      rcases grouped with ⟨status, updated⟩
      have prefixEq : ∀ (h : (0#usize).val * 4 + (groups.val - (0#usize).val) * 4 ≤ input.val.length),
          fullGroupDigits input ((0#usize).val * 4) (groups.val - (0#usize).val) h = groupBytes := by
        simp only [show (0#usize).val = 0 by rfl, Nat.zero_mul, Nat.sub_zero, Nat.zero_add]
        rw [groupCount]
        intro
        rfl
      rw [prefixEq] at hGrouped
      cases hPrefix : groupBytes with
      | none =>
        rw [hPrefix] at hGrouped
        change status = .Err .InvalidCharacter at hGrouped
        have noDecoded : sharedDecodedBytes input = none := by
          unfold sharedDecodedBytes
          change (groupBytes >>= _) = none
          simp [hPrefix]
        simp [hGrouped, noDecoded, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some rawPrefix =>
        rw [hPrefix] at hGrouped
        obtain ⟨rfl, bufferEq⟩ := hGrouped
        have bufferEq : updated.val = rawPrefix ++ output.val.drop (groups.val * 3) := by
          simpa using bufferEq
        have prefixLength : rawPrefix.length = groups.val * 3 := by
          rw [groupCount]
          exact fullGroupDigits_length _ _ _ _ hPrefix
        have updatedLength : updated.val.length = output.val.length := by
          simp [bufferEq, prefixLength]
          omega
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        by_cases zero : remainder = 0#usize
        · have zeroVal : input.val.length % 4 = 0 := by scalar_tac
          have decoded : sharedDecodedBytes input = some rawPrefix := by
            unfold sharedDecodedBytes
            change (groupBytes >>= _) = some rawPrefix
            simp [hPrefix, zeroVal]
          have exactSize := sharedDecodedBytes_length input decoded
          have enough : rawPrefix.length ≤ output.val.length := by omega
          simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          simp [WP.spec_ok, decoded, enough]
          exact ⟨by omega, by rw [bufferEq, show written.val = groups.val * 3 by omega]⟩
        · have zeroVal : input.val.length % 4 ≠ 0 := by scalar_tac
          have nonzero : (remainder != 0#usize) = true := by simpa using zero
          simp only [nonzero, ↓reduceIte]
          step as ⟨read, hRead⟩
          have restSize : read.val + 2 = input.val.length ∨ read.val + 3 = input.val.length := by omega
          have expectedRest : input.val.length / 4 * 4 + 2 = input.val.length ∨
              input.val.length / 4 * 4 + 3 = input.val.length := by omega
          have tailFits : full.val + (input.val.length - read.val - 1) ≤ updated.val.length := by omega
          apply WP.spec_bind (shared_decode_tail input updated read full restSize tailFits)
          intro ended hEnded
          rcases ended with ⟨status, final⟩
          have aligned : ∀
              (a : read.val + 2 = input.val.length ∨ read.val + 3 = input.val.length)
              (b : input.val.length / 4 * 4 + 2 = input.val.length ∨
                input.val.length / 4 * 4 + 3 = input.val.length),
              tailDigits input read.val a = tailDigits input (input.val.length / 4 * 4) b := by
            rw [hRead, groupCount]
            intros
            rfl
          rw [aligned _ expectedRest] at hEnded
          cases rest : tailDigits input (input.val.length / 4 * 4) expectedRest with
          | error e =>
            rw [rest] at hEnded
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEnded
            have refused : sharedDecodedBytes input = none := by
              unfold sharedDecodedBytes
              change (groupBytes >>= _) = none
              simp [hPrefix, zeroVal, expectedRest, rest]
            simp [refused, WP.spec_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          | ok rawTail =>
            rw [rest] at hEnded
            obtain ⟨rfl, finalEq⟩ := hEnded
            have decoded : sharedDecodedBytes input = some (rawPrefix ++ rawTail) := by
              unfold sharedDecodedBytes
              change (groupBytes >>= _) = some (rawPrefix ++ rawTail)
              simp [hPrefix, zeroVal, expectedRest, rest]
            have exactSize := sharedDecodedBytes_length input decoded
            simp only [List.length_append] at exactSize
            have writtenLength : rawPrefix.length + rawTail.length = written.val := by omega
            have enough : rawPrefix.length + rawTail.length ≤ output.val.length := by omega
            simp [WP.spec_ok, decoded, enough]
            refine ⟨writtenLength.symm, ?_⟩
            rw [finalEq, bufferEq, ← prefixLength]
            have atPrefix : full.val = rawPrefix.length := by omega
            rw [atPrefix, List.take_append_of_le_length (Nat.le_refl _), List.take_length,
              List.drop_append, List.drop_of_length_le (by simp), List.nil_append]
            rw [Nat.add_sub_cancel_left, List.drop_drop, writtenLength, List.append_assoc]

/-- Work in the shared decoder, counted as complete-group loop checks plus
one unit for an executed tail. The length and capacity checks precede both.
A completed vector block of sixteen symbols counts as the four group checks
whose writes it reproduces. -/
inductive DecodeWork (input output : Slice U8) : Nat → Prop where
  | invalidLength (invalid : input.val.length % 4 = 1) : DecodeWork input output 0
  | smallOutput (tooSmall : output.val.length < input.val.length * 3 / 4) :
      DecodeWork input output 0
  | groupsOnly {groups : Usize} (groupCount : groups.val = input.val.length / 4)
      (run : DecodeGroupsRun input groups output 0#usize result checks)
      (stops : (∃ e, result.1 = .Err e) ∨ input.val.length % 4 = 0) :
      DecodeWork input output checks
  | withTail {groups read write : Usize} (groupCount : groups.val = input.val.length / 4)
      (run : DecodeGroupsRun input groups output 0#usize (.Ok (), updated) checks)
      (readVal : read.val = groups.val * 4) (writeVal : write.val = groups.val * 3)
      (tail : base64.decode_tail input updated read write = ok result) :
      DecodeWork input output (checks + 1)

/-- The translated shared decoder executes at most one group check per
complete quartet, one loop stop check and at most one tail. A vector block
covers four quartets and counts as their four checks. -/
theorem shared_decode_work (input output : Slice U8) :
    base64.decode input output ⦃ result =>
      result.2.val.length = output.val.length ∧ ∃ checks, DecodeWork input output checks ∧ checks ≤ input.val.length / 4 + 2 ⦄ := by
  unfold base64.decode
  have inBound := input.length_ineq
  have outBound := output.length_ineq
  step as ⟨groups, hGroups⟩
  step as ⟨remainder, hRemainder⟩
  have groupCount : groups.val = input.val.length / 4 := by simpa using hGroups
  have tailCount : remainder.val = input.val.length % 4 := by simpa using hRemainder
  by_cases one : remainder = 1#usize
  · simp only [one, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro, 0, .invalidLength (by scalar_tac), by omega⟩
  · simp only [ite_eq_right one]
    have remainderNotOne : input.val.length % 4 ≠ 1 := by
      intro h
      exact one (UScalar.eq_of_val_eq (by scalar_tac))
    step as ⟨full, hFull⟩
    apply WP.spec_bind (Pₘ := fun tail => tail.val = remainder.val - 1)
    · split
      next zero => simp [zero, WP.spec_ok]
      next nonzero =>
        have positive : 1 ≤ remainder.val := by scalar_tac
        apply WP.spec_mono (Usize.sub_spec (x := remainder) (y := 1#usize) (by scalar_tac))
        intro tail rounded
        exact rounded.1
    · intro tail hTail
      have decodedSize : full.val + tail.val = input.val.length * 3 / 4 := by omega
      step as ⟨written, hWritten⟩
      have writtenSize : written.val = input.val.length * 3 / 4 := hWritten.trans decodedSize
      by_cases fits : written.val ≤ output.val.length
      swap
      · have tooSmall : written > Slice.len output := by scalar_tac
        simp only [ite_eq_left tooSmall, WP.spec_ok]
        exact ⟨True.intro, 0, .smallOutput (by omega), by omega⟩
      have enough : ¬written > Slice.len output := by scalar_tac
      simp only [ite_eq_right enough]
      have readRoom : groups.val * 4 ≤ input.val.length := by omega
      have writeRoom : groups.val * 3 ≤ output.val.length := by omega
      -- Each completed vector block stands for the four scalar group checks
      -- whose writes it reproduces. The trace below is the scalar run that the
      -- vector prefix and the remaining loop return together.
      apply WP.spec_bind (JsonProtoSpec.Base64.decode_start_continues input output groups
        groupCount writeRoom)
      rintro ⟨group, initial⟩ ⟨_, _, continues⟩
      have resumed := shared_decode_groups_work input output groups 0#usize readRoom writeRoom
      rw [base64.decode_groups, base64.decode_groups] at continues
      rw [← continues] at resumed
      apply WP.spec_bind resumed
      rintro ⟨status, updated⟩ ⟨updatedLength, checks, run, bound⟩
      cases status with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨updatedLength, checks, .groupsOnly groupCount run (.inl ⟨error, rfl⟩), by omega⟩
      | Ok succeeded =>
        cases succeeded
        change updated.val.length = output.val.length at updatedLength
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        by_cases zero : remainder = 0#usize
        · simp [zero]
          exact ⟨updatedLength, checks, .groupsOnly groupCount run (.inr (by scalar_tac)), by omega⟩
        · have zeroVal : input.val.length % 4 ≠ 0 := by scalar_tac
          have nonzero : (remainder != 0#usize) = true := by simpa using zero
          simp only [nonzero, ↓reduceIte]
          step as ⟨read, hRead⟩
          have restSize : read.val + 2 = input.val.length ∨ read.val + 3 = input.val.length := by omega
          have tailFits : full.val + (input.val.length - read.val - 1) ≤ updated.val.length := by omega
          obtain ⟨⟨tailStatus, final⟩, decoded, tailResult⟩ := ok_of_spec
            (shared_decode_tail input updated read full restSize tailFits)
          have execution := DecodeWork.withTail groupCount run hRead hFull decoded
          have finalLength : final.val.length = output.val.length := by
            cases digits : tailDigits input read.val restSize with
            | error error =>
              rw [digits] at tailResult
              exact (congrArg (fun result => result.2.val.length) tailResult).trans updatedLength
            | ok raw =>
              rw [digits] at tailResult
              have rawLength := tailDigits_length _ _ _ digits
              have startFits : full.val ≤ updated.val.length := by omega
              simp [tailResult.2, List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left startFits]
              omega
          cases tailStatus <;>
            simp [decoded,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
            exact ⟨finalLength, checks + 1, execution, by omega⟩

private def grammarDecode (text : List U8) : Option (List U8) :=
  (JsonProtoSpec.Base64.decode (text.map UScalar.val)).map (List.map byte)

private theorem grammarDecode_cons4 (a b c d : U8) (xs : List U8) :
    grammarDecode (a :: b :: c :: d :: xs) = (do
      let p ← digit a.val
      let q ← digit b.val
      let r ← digit c.val
      let s ← digit d.val
      let rest ← grammarDecode xs
      pure (byte (p * 4 + q / 16) :: byte (q % 16 * 16 + r / 4) ::
        byte (r % 4 * 64 + s) :: rest)) := by
  unfold grammarDecode JsonProtoSpec.Base64.decode
  simp only [List.map_cons, List.mapM_cons]
  cases digit a.val <;> try rfl
  cases digit b.val <;> try rfl
  cases digit c.val <;> try rfl
  cases digit d.val <;> try rfl
  cases ht : (xs.map UScalar.val).mapM digit with
  | none => rfl
  | some digits =>
    change (JsonProtoSpec.Base64.unpack (_ :: _ :: _ :: _ :: digits)).map (List.map byte) = _
    rw [JsonProtoSpec.Base64.unpack]
    cases hu : JsonProtoSpec.Base64.unpack digits <;> simp [hu]

private theorem grammarDecode_drop_groups (input : Slice U8) (read count : Nat)
    (room : read + count * 4 ≤ input.val.length) :
    grammarDecode (input.val.drop read) = (do
      let full ← fullGroupDigits input read count room
      let tail ← grammarDecode (input.val.drop (read + count * 4))
      pure (full ++ tail)) := by
  induction count generalizing read with
  | zero =>
    simp only [fullGroupDigits, Nat.zero_mul, Nat.add_zero]
    cases grammarDecode (input.val.drop read) <;> rfl
  | succ count ih =>
    have head : input.val.drop read = input.val[read]'(by omega) ::
        input.val[read + 1]'(by omega) :: input.val[read + 2]'(by omega) ::
        input.val[read + 3]'(by omega) :: input.val.drop (read + 4) := by
      conv_lhs =>
        rw [List.drop_eq_getElem_cons (by omega : read < input.val.length),
          List.drop_eq_getElem_cons (by omega : read + 1 < input.val.length),
          List.drop_eq_getElem_cons (by omega : read + 2 < input.val.length),
          List.drop_eq_getElem_cons (by omega : read + 3 < input.val.length)]
    rw [head, grammarDecode_cons4, fullGroupDigits, ih (read + 4) (by omega), groupDigits]
    have offset : read + 4 + count * 4 = read + (count + 1) * 4 := by omega
    have sameTail := congrArg (fun n => grammarDecode (input.val.drop n)) offset
    rw [sameTail]
    cases digit input.val[read].val <;> simp
    cases digit input.val[read + 1].val <;> simp
    cases digit input.val[read + 2].val <;> simp
    cases digit input.val[read + 3].val <;> simp
    cases fullGroupDigits input (read + 4) count (by omega) <;> simp
    cases grammarDecode (input.val.drop (read + (count + 1) * 4)) <;> simp

private theorem grammarDecode_tail (input : Slice U8) (read : Nat)
    (size : read + 2 = input.val.length ∨ read + 3 = input.val.length) :
    grammarDecode (input.val.drop read) =
      match tailDigits input read size with
      | .error _ => none
      | .ok raw => some raw := by
  unfold tailDigits
  have head : input.val.drop read = input.val[read]'(by omega) ::
      input.val[read + 1]'(by omega) :: input.val.drop (read + 2) := by
    conv_lhs =>
      rw [List.drop_eq_getElem_cons (by omega : read < input.val.length),
        List.drop_eq_getElem_cons (by omega : read + 1 < input.val.length)]
  rw [head]
  cases hp : digit input.val[read].val with
  | none =>
    simp only [grammarDecode, JsonProtoSpec.Base64.decode, List.map_cons, List.mapM_cons, hp]
    rfl
  | some p =>
    cases hq : digit input.val[read + 1].val with
    | none =>
      simp only [grammarDecode, JsonProtoSpec.Base64.decode, List.map_cons, List.mapM_cons, hp, hq]
      rfl
    | some q =>
      by_cases two : read + 2 = input.val.length
      · rw [List.drop_of_length_le (by omega : input.val.length ≤ read + 2)]
        simp only [hp, hq, dite_eq_left two, grammarDecode, JsonProtoSpec.Base64.decode,
          List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil]
        by_cases hz : q % 16 = 0 <;> simp [hz, JsonProtoSpec.Base64.unpack]
      · rw [List.drop_eq_getElem_cons (by omega : read + 2 < input.val.length),
          List.drop_of_length_le (by omega : input.val.length ≤ read + 3)]
        simp only [hp, hq, dite_eq_right two, grammarDecode, JsonProtoSpec.Base64.decode,
          List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil]
        cases digit input.val[read + 2].val with
        | none => rfl
        | some r =>
          by_cases hz : r % 4 = 0 <;> simp [hz, JsonProtoSpec.Base64.unpack]

private theorem sharedDecodedBytes_eq_grammar (input : Slice U8) :
    sharedDecodedBytes input = grammarDecode input.val := by
  conv_rhs => rw [← List.drop_zero (l := input.val), grammarDecode_drop_groups input 0 (input.val.length / 4)
    (by omega)]
  simp only [Nat.zero_add]
  unfold sharedDecodedBytes
  cases fullGroupDigits input 0 (input.val.length / 4) (by omega)
  · rfl
  · change (if _ then _ else _) = _
    split
    next noTail =>
      rw [List.drop_of_length_le (by omega : input.val.length ≤ input.val.length / 4 * 4)]
      simp [grammarDecode, JsonProtoSpec.Base64.decode, JsonProtoSpec.Base64.unpack]
    next hasTail =>
      split
      next tailFits =>
        rw [grammarDecode_tail input _ tailFits]
        cases tailDigits input (input.val.length / 4 * 4) tailFits <;> rfl
      next short =>
        have one : input.val.length / 4 * 4 + 1 = input.val.length := by omega
        rw [List.drop_eq_getElem_cons (by omega : input.val.length / 4 * 4 < input.val.length),
          List.drop_of_length_le (by omega : input.val.length ≤ input.val.length / 4 * 4 + 1)]
        simp only [grammarDecode, JsonProtoSpec.Base64.decode, List.map_cons, List.map_nil, List.mapM_cons]
        cases digit input.val[input.val.length / 4 * 4].val <;> simp [JsonProtoSpec.Base64.unpack]

private theorem symbol_bound (d : Nat) : JsonProtoSpec.Base64.symbol d < 256 := by
  unfold JsonProtoSpec.Base64.symbol
  repeat' first | omega | split

private theorem encode_symbols_bounded (raw : List Nat) :
    ∀ b ∈ JsonProtoSpec.Base64.encode raw, b < 256 := by
  match raw with
  | [] => simp [JsonProtoSpec.Base64.encode]
  | [a] => simp [JsonProtoSpec.Base64.encode, symbol_bound]
  | [a, b] => simp [JsonProtoSpec.Base64.encode, symbol_bound]
  | a :: b :: c :: tail =>
    intro v hv
    simp only [JsonProtoSpec.Base64.encode, List.mem_cons] at hv
    rcases hv with h | h | h | h | h
    all_goals first | (subst v; exact symbol_bound _) | exact encode_symbols_bounded tail v h

private theorem grammarDecode_encode (raw : Bytes) :
    grammarDecode (JoseProtoSpec.base64url raw) = some raw := by
  have octets : ∀ n ∈ raw.map UScalar.val, n < 256 := by
    intro n hn
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
    scalar_tac
  have preserves :
      ((JsonProtoSpec.Base64.encode (raw.map UScalar.val)).map byte).map UScalar.val =
        JsonProtoSpec.Base64.encode (raw.map UScalar.val) := by
    rw [List.map_map]
    calc
      _ = (JsonProtoSpec.Base64.encode (raw.map UScalar.val)).map id := by
        apply List.map_congr_left
        intro n hn
        simp [byte_val, Nat.mod_eq_of_lt (encode_symbols_bounded _ n hn)]
      _ = _ := List.map_id _
  rw [grammarDecode, JoseProtoSpec.base64url, preserves, JsonProtoSpec.Base64.decode_encode _ octets]
  simp [List.map_map, Function.comp_def, byte_val_self]

private theorem grammarDecode_sound {text raw : Bytes}
    (decoded : grammarDecode text = some raw) : text = JoseProtoSpec.base64url raw := by
  unfold grammarDecode at decoded
  cases hd : JsonProtoSpec.Base64.decode (text.map UScalar.val) with
  | none => simp [hd] at decoded
  | some values =>
    simp only [hd, Option.map_some, Option.some.injEq] at decoded
    obtain ⟨octets, canonical⟩ := JsonProtoSpec.Base64.decode_sound hd
    have preserves : (values.map byte).map UScalar.val = values := by
      rw [List.map_map]
      calc
        _ = values.map id := by
          apply List.map_congr_left
          intro n hn
          simp [byte_val, Nat.mod_eq_of_lt (octets n hn)]
        _ = _ := List.map_id _
    rw [← decoded, JoseProtoSpec.base64url, preserves, canonical]
    simp [List.map_map, Function.comp_def, byte_val_self]

open fictionet_proto_jose

/-- The JOSE adapter forwards decoding to the shared implementation and
retains its group and tail work bound when it maps the result. -/
theorem shared_jose_decode_work (input output : Slice U8) :
    indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode input output ⦃ result =>
      result.2.val.length = output.val.length ∧ ∃ checks, DecodeWork input output checks ∧ checks ≤ input.val.length / 4 + 2 ⦄ := by
  unfold indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode
  apply WP.spec_bind (shared_decode_work input output)
  rintro ⟨status, _⟩ work
  cases status with
  | Ok _ => simpa using work
  | Err error => cases error <;> simpa using work

/-- The shared decoder accepts every canonical JOSE segment with enough
output capacity, and its result preserves the untouched suffix. -/
theorem shared_decodes64 :
    Decodes64 indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url JoseProtoSpec.base64url := by
  intro text raw output encoded enough
  have valid : sharedDecodedBytes text = some raw := by
    rw [sharedDecodedBytes_eq_grammar, encoded, grammarDecode_encode]
  obtain ⟨⟨status, final⟩, runs, result⟩ := ok_of_spec (shared_decode text output)
  simp only [valid, ite_eq_left enough] at result
  obtain ⟨n, rfl, size, written⟩ := result
  refine ⟨n, final, ?_, size, written⟩
  simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, runs]

/-- Every concrete decode returns an ordinary result, and each success
consumes the exact canonical encoding of the bytes it writes. -/
theorem shared_decodesOnly64 :
    DecodesOnly64 indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url JoseProtoSpec.base64url := by
  constructor
  · intro text output
    obtain ⟨⟨status, final⟩, runs, _⟩ := ok_of_spec (shared_decode text output)
    cases status with
    | Ok n =>
      exact ⟨.Ok n, final, by simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, runs]⟩
    | Err error =>
      cases error
      · exact ⟨.Err .Capacity, final, by
          simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, runs]⟩
      all_goals exact ⟨.Err .Base64, final, by
        simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, runs]⟩
  · intro text output final n succeeds
    obtain ⟨⟨status, actual⟩, runs, result⟩ := ok_of_spec (shared_decode text output)
    cases status with
    | Err error =>
      cases error <;> simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, runs] at succeeds
    | Ok written =>
      simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, runs] at succeeds
      obtain ⟨rfl, rfl⟩ := succeeds
      cases hd : sharedDecodedBytes text with
      | none =>
        simp only [hd] at result
        obtain ⟨_, impossible⟩ := result
        contradiction
      | some raw =>
        simp only [hd] at result
        by_cases fits : raw.length ≤ output.val.length
        · rw [ite_eq_left fits] at result
          obtain ⟨count, same, size, buffer⟩ := result
          cases same
          have correct : grammarDecode text.val = some raw :=
            (sharedDecodedBytes_eq_grammar text).symm.trans hd
          exact ⟨raw, grammarDecode_sound correct, size, fits, buffer⟩
        · rw [ite_eq_right fits] at result
          contradiction

end JoseCodec

module

public import JsonProtoSpec.Base64
public import FictionetProtoJson.Groups.base64_sextet
public import FictionetProtoJson.Groups.base64_ALPHABET
public import FictionetProtoJson.Groups.base64_encode_loop
import all JsonProtoSpec.Base64
import all FictionetProtoJson.Groups.base64_sextet
import all FictionetProtoJson.Groups.base64_ALPHABET
import all FictionetProtoJson.Groups.base64_encode_loop

public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

def digitOutcome (outcome : core.result.Result U8 base64.Error) : Option (Option Nat) :=
  match outcome with
  | .Ok byte => some (some byte.val)
  | .Err .InvalidCharacter => some none
  | _ => none

private theorem scalar_ne (a b : U8) (h : a ≠ b) : a.val ≠ b.val :=
  fun eq => h (UScalar.eq_of_val_eq eq)

/-- The translated sextet lookup accepts exactly the RFC 4648 §5 alphabet
and reports its mathematical index. It cannot panic on any octet. -/
theorem sextet_refines (byte : U8) :
    WP.spec (base64.sextet byte) (fun outcome => digitOutcome outcome = some (digit byte.val)) := by
  unfold base64.sextet
  simp only [UScalar.le_equiv]
  repeat' split
  all_goals try (rw [WP.spec_ok]; rfl)
  all_goals try (exfalso; scalar_tac)
  all_goals
    try
      first
      | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 65#u8) (by scalar_tac))
      | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 97#u8) (by scalar_tac))
      | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 48#u8) (by scalar_tac))
      intro reduced hReduced
  all_goals
    try
      first
      | apply WP.spec_bind (U8.add_spec (x := reduced) (y := 26#u8) (by scalar_tac))
      | apply WP.spec_bind (U8.add_spec (x := reduced) (y := 52#u8) (by scalar_tac))
      intro sum hSum
  all_goals simp only [WP.spec_ok, digit, digitOutcome]
  all_goals
    try
      rename_i hDash hUnderscore
      have hDashVal : byte.val ≠ 45 := scalar_ne _ _ hDash
      have hUnderscoreVal : byte.val ≠ 95 := scalar_ne _ _ hUnderscore
  all_goals
    repeat' first | rfl | (congr 2; scalar_tac) | (exfalso; scalar_tac) | split

/-- The translated encoder's alphabet has the RFC 4648 §5 order. -/
theorem alphabet_refines :
    base64.ALPHABET.val.map (fun byte => byte.val) = (List.range 64).map symbol := by
  rw [base64.ALPHABET]
  decide +kernel

/-- A one-symbol terminal group is rejected before touching the caller's buffer. -/
theorem decode_invalid_length (input output : Slice U8)
    (length : input.length % 4 = 1) :
    WP.spec (base64.decode input output)
      (fun outcome => outcome = (.Err .InvalidLength, output)) := by
  unfold base64.decode
  apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 4#usize) (by decide))
  intro groups _
  apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 4#usize) (by decide))
  intro remainder hRemainder
  have remainderOne : remainder = 1#usize := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val, length] using hRemainder
  simp [remainderOne]

/-- The translated decoder refuses an undersized buffer before writing. -/
theorem decode_output_too_small (input output : Slice U8)
    (framed : input.length % 4 ≠ 1)
    (capacity : output.length < input.length * 3 / 4) :
    WP.spec (base64.decode input output)
      (fun outcome => outcome = (.Err .OutputTooSmall, output)) := by
  unfold base64.decode
  apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 4#usize) (by decide))
  intro groups hGroups
  apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 4#usize) (by decide))
  intro remainder hRemainder
  have groupsVal : groups.val = input.length / 4 := hGroups
  have remainderVal : remainder.val = input.length % 4 := hRemainder
  have remainderNotOne : remainder ≠ 1#usize := by
    intro equal
    exact framed (remainderVal.symm.trans (congrArg UScalar.val equal))
  rw [ite_eq_right remainderNotOne]
  have inputBound : input.length ≤ Usize.max := input.length_ineq
  have groupsBound : groups.val * 3 ≤ Usize.max := by omega
  apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 3#usize) groupsBound)
  intro full hFull
  have fullVal : full.val = groups.val * 3 := hFull
  apply WP.spec_bind (Pₘ := fun tail => tail.val = remainder.val - 1)
  · split
    next hz => simp [hz, WP.spec_ok]
    next hn =>
      have nonzero : remainder.val ≠ 0 := fun zero => hn (UScalar.eq_of_val_eq zero)
      have atLeastOne : (1#usize).val ≤ remainder.val := by
        change 1 ≤ remainder.val
        omega
      apply WP.spec_mono (Usize.sub_spec (x := remainder) (y := 1#usize) atLeastOne)
      intro tail valid
      exact valid.1
  · intro tail tailVal
    have length : full.val + tail.val = input.length * 3 / 4 := by omega
    have writtenBound : full.val + tail.val ≤ Usize.max := by omega
    apply WP.spec_bind (Usize.add_spec (x := full) (y := tail) writtenBound)
    intro written hWritten
    have tooSmall : Slice.len output < written := by
      simp only [UScalar.lt_equiv, Slice.len_val, hWritten, length]
      exact capacity
    simp [tooSmall, WP.spec_ok]

/-- The translated encoder refuses an undersized buffer before writing. -/
theorem encode_output_too_small (input output : Slice U8)
    (capacity : output.length < (input.length * 4 + 2) / 3) :
    WP.spec (base64.encode input output)
      (fun outcome => outcome = (.Err .OutputTooSmall, output)) := by
  unfold base64.encode
  apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 3#usize) (by decide))
  intro groups hGroups
  apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 3#usize) (by decide))
  intro remainder hRemainder
  have groupsVal : groups.val = input.length / 3 := hGroups
  have remainderVal : remainder.val = input.length % 3 := hRemainder
  have length : (input.length * 4 + 2) / 3 = groups.val * 4 +
      (if remainder.val = 0 then 0 else remainder.val + 1) := by
    split <;> omega
  apply WP.spec_bind
    (Pₘ := fun tail => tail.val = (if remainder.val = 0 then 0 else remainder.val + 1))
  · split
    next hz => simp [hz, WP.spec_ok]
    next hn =>
      have nonzero : remainder.val ≠ 0 := fun zero => hn (UScalar.eq_of_val_eq zero)
      have tailBound : remainder.val + (1#usize).val ≤ Usize.max := by
        have maxAtLeastThree : 3 ≤ Usize.max := by scalar_tac
        change remainder.val + 1 ≤ Usize.max
        omega
      apply WP.spec_mono (Usize.add_spec (x := remainder) (y := 1#usize) tailBound)
      intro tail valid
      simpa [nonzero] using valid
  · intro tail tailVal
    apply WP.spec_bind (Usize.div_spec (Slice.len output) (y := 4#usize) (by decide))
    intro available hAvailable
    have availableVal : available.val = output.length / 4 := hAvailable
    split
    next => simp [WP.spec_ok]
    next fits =>
      have fitsVal : groups.val ≤ available.val := by
        simp only [gt_iff_lt, UScalar.lt_equiv] at fits
        omega
      have outBound : output.length ≤ Usize.max := output.length_ineq
      have fullBound : groups.val * (4#usize).val ≤ Usize.max := by
        change groups.val * 4 ≤ Usize.max
        omega
      apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 4#usize) fullBound)
      intro full hFull
      have fullVal : full.val = groups.val * 4 := hFull
      have subtractionBound : full.val ≤ (Slice.len output).val := by
        rw [Slice.len_val]
        omega
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len output) (y := full) subtractionBound)
      intro left hLeft
      have leftVal : left.val = output.length - full.val := hLeft.1
      have tooSmall : left < tail := by
        rw [UScalar.lt_equiv]
        omega
      simp [tooSmall, WP.spec_ok]

/-- With two valid alphabet symbols left, the decoder rejects a nonzero
low nibble in the final sextet before touching the output. -/
theorem decode_two_symbol_tail_rejects (input output : Slice U8) (read write : Usize)
    (tailLength : read.val + 2 = input.val.length) (first second : Nat)
    (firstDigit : digit (input.val[read.val]'(by omega)).val = some first)
    (secondDigit : digit (input.val[read.val + 1]'(by omega)).val = some second)
    (noncanonical : second % 16 ≠ 0) :
    WP.spec (base64.decode_tail input output read write)
      (fun outcome => outcome = (.Err .NonCanonicalTail, output)) := by
  unfold base64.decode_tail
  have firstBound : read.val < input.length := by
    change read.val < input.val.length
    omega
  apply WP.spec_bind (Slice.index_usize_spec input read firstBound)
  intro firstByte hFirstByte
  have firstValue : digit firstByte.val = some first := hFirstByte ▸ firstDigit
  apply WP.spec_bind (sextet_refines firstByte)
  intro firstResult hFirstResult
  cases firstResult with
  | Err error => cases error <;> simp [digitOutcome, firstValue] at hFirstResult
  | Ok firstSextet =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have inputBound := input.length_ineq
    have readBound : read.val + (1#usize).val ≤ Usize.max := by
      change read.val + 1 ≤ Usize.max
      omega
    apply WP.spec_bind (Usize.add_spec (x := read) (y := 1#usize) readBound)
    intro secondIndex hSecondIndex
    have secondIndexVal : secondIndex.val = read.val + 1 := hSecondIndex
    have secondBound : secondIndex.val < input.length := by
      change secondIndex.val < input.val.length
      omega
    apply WP.spec_bind (Slice.index_usize_spec input secondIndex secondBound)
    intro secondByte hSecondByte
    have secondValue : digit secondByte.val = some second := by
      rw [hSecondByte]
      simpa only [secondIndexVal] using secondDigit
    apply WP.spec_bind (sextet_refines secondByte)
    intro secondResult hSecondResult
    cases secondResult with
    | Err error => cases error <;> simp [digitOutcome, secondValue] at hSecondResult
    | Ok secondSextet =>
      have secondSextetVal : secondSextet.val = second := by
        simpa [digitOutcome, secondValue] using hSecondResult
      simp only [bind_ok]
      have directlyBound : read.val ≤ (Slice.len input).val := by
        rw [Slice.len_val]
        change read.val ≤ input.val.length
        omega
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := read) directlyBound)
      intro length hLength
      have two : length = 2#usize := by
        apply UScalar.eq_of_val_eq
        have lengthVal : length.val = input.val.length - read.val := hLength.1
        change length.val = 2
        omega
      simp only [two, ↓reduceIte]
      apply WP.spec_bind (U8.rem_spec secondSextet (y := 16#u8) (by decide))
      intro unused hUnused
      have nonzero : unused ≠ 0#u8 := by
        intro zero
        apply noncanonical
        have unusedVal : unused.val = second % 16 := by
          simpa [secondSextetVal] using hUnused
        simpa [zero] using unusedVal.symm
      simp [nonzero, WP.spec_ok]

end JsonProtoSpec.Base64

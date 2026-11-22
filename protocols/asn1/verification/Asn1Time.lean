import Asn1Prim

/-!
# The translated time check meets X.690

`UTCTime` and `GeneralizedTime` contents through the same `Check` as
`Asn1Prim`, for the DER rules, against `Asn1Spec.UtcTimeContent` and
`Asn1Spec.GenTimeContent` (X.680 46, 47; X.690 11.7, 11.8).
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Time

open Classical Asn1Prim

/-! ## Arithmetic of the translation -/

theorem eq_iff_val {ty : UScalarTy} (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem div_ok (x k : U64) (hk : k.val ≠ 0) : ∃ z : U64, x / k = ok z ∧ z.val = x.val / k.val :=
  Library.ok_of_spec (U64.div_spec x hk)

theorem rem_ok (x k : U64) (hk : k.val ≠ 0) : ∃ z : U64, x % k = ok z ∧ z.val = x.val % k.val :=
  Library.ok_of_spec (U64.rem_spec x hk)

/-- The number of digits a time has in full: `YYMMDDhhmmss` for `UTCTime`,
`YYYYMMDDhhmmss` for `GeneralizedTime`. -/
def full (utc : Bool) : Nat := if utc then 12 else 14

/-- The date and time fields of a full value, as `calendar_finish` reads
them, checked as it checks them. -/
def CalOk (utc : Bool) (v : Nat) : Prop :=
  let y := v / 10000000000
  let mo := v / 100000000 % 100
  let d := v / 1000000 % 100
  let h := v / 10000 % 100
  let mi := v / 100 % 100
  let se := v % 100
  let fy := if utc then (if 50 ≤ y then y + 1900 else y + 2000) else y
  1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ Asn1Spec.daysInMonth fy mo ∧ h ≤ 23 ∧ mi ≤ 59 ∧
    (se < 60 ∨ (utc = false ∧ se = 60 ∧ h = 23 ∧ mi = 59 ∧ d = Asn1Spec.daysInMonth fy mo))

theorem clock_finish_eq (clock : U64) (last_day utc : Bool) :
    asn1.clock_finish clock last_day utc =
      ok (if clock.val / 10000 ≤ 23 ∧ clock.val / 100 % 100 ≤ 59 ∧
          (clock.val % 100 < 60 ∨ (utc = false ∧ clock.val % 100 = 60 ∧
            clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ last_day = true))
        then .Ok () else .Err .Time) := by
  obtain ⟨h, hh, hhv⟩ := div_ok clock 10000#u64 (by decide)
  obtain ⟨i, hi, hiv⟩ := div_ok clock 100#u64 (by decide)
  obtain ⟨mi, hmi, hmiv⟩ := rem_ok i 100#u64 (by decide)
  obtain ⟨se, hse, hsev⟩ := rem_ok clock 100#u64 (by decide)
  rw [hiv] at hmiv
  unfold asn1.clock_finish
  simp only [hh, hi, hmi, hse, bind_tc_ok, bind_ok]
  cases last_day <;> cases utc <;> split_ifs <;> simp_all [eq_iff_val] <;> scalar_tac

theorem full_year_eq (y : U64) (hy : y.val < 1000000) (utc : Bool) :
    ∃ fy : U64, asn1.full_year y utc = ok fy ∧
      fy.val = (if utc then (if 50 ≤ y.val then y.val + 1900 else y.val + 2000) else y.val) := by
  unfold asn1.full_year
  cases utc
  · exact ⟨y, rfl, rfl⟩
  · by_cases h50 : 50 ≤ y.val
    · have : y ≥ 50#u64 := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.add_spec (x := y) (y := 1900#u64)
        (by scalar_tac))
      refine ⟨z, by simp [this, hz], by simp [h50, hzv]⟩
    · have : ¬ y ≥ 50#u64 := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.add_spec (x := y) (y := 2000#u64)
        (by scalar_tac))
      refine ⟨z, by simp [this, hz], by simp [h50, hzv]⟩

theorem leap_year_eq (y : U64) : asn1.leap_year y = ok (Asn1Spec.isLeap y.val) := by
  unfold asn1.leap_year Asn1Spec.isLeap
  simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok, bind_ok]
  by_cases h4 : y.val % 4 = 0 <;> by_cases h100 : y.val % 100 = 0 <;>
    by_cases h400 : y.val % 400 = 0 <;> simp [h4, h100, h400] <;> omega

theorem days_in_month_eq (y m : U64) :
    (1 ≤ m.val ∧ m.val ≤ 12 → ∃ dd : U64, asn1.days_in_month y m = ok (.Ok dd) ∧
      dd.val = Asn1Spec.daysInMonth y.val m.val) ∧
    (¬ (1 ≤ m.val ∧ m.val ≤ 12) → asn1.days_in_month y m = ok (.Err .Time)) := by
  constructor
  · intro hm
    have : m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 ∨ m.val = 6 ∨ m.val = 7 ∨
        m.val = 8 ∨ m.val = 9 ∨ m.val = 10 ∨ m.val = 11 ∨ m.val = 12 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h
    · obtain rfl : m = 1#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 2#u64 := UScalar.eq_of_val_eq h
      unfold asn1.days_in_month
      simp only [leap_year_eq, bind_tc_ok, bind_ok]
      cases hl : Asn1Spec.isLeap y.val
      · exact ⟨_, rfl, by simp [Asn1Spec.daysInMonth, hl]⟩
      · exact ⟨_, rfl, by simp [Asn1Spec.daysInMonth, hl]⟩
    · obtain rfl : m = 3#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 4#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 5#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 6#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 7#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 8#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 9#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 10#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 11#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 12#u64 := UScalar.eq_of_val_eq h
      exact ⟨_, rfl, rfl⟩
  · intro hm
    unfold asn1.days_in_month
    split <;> first | rfl | exact absurd (hm (by decide)) (by decide)

/-! ## The time check, one octet at a time -/

/-- An ASCII digit. -/
def IsDig (b : U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

/-- Octets that are all ASCII digits. -/
def AllDig (l : List U8) : Prop := ∀ b, b ∈ l → IsDig b

/-- The decimal number ASCII digits write. -/
def dec (l : List U8) : Nat := l.foldl (fun v b => v * 10 + (b.val - 48)) 0

theorem dec_snoc (l : List U8) (b : U8) : dec (l ++ [b]) = dec l * 10 + (b.val - 48) := by
  simp [dec, List.foldl_append]

theorem dec_lt (l : List U8) (h : AllDig l) : dec l < 10 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [dec]
  | append_singleton l b ih =>
    rw [dec_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    have hb := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    unfold IsDig at hb
    omega

theorem time_byte_eq (s : asn1.Check) (b : U8) (hc : s.count.val < 64) :
    asn1.Check.time_byte s b .Der =
      if IsDig b then asn1.Check.time_digit s b (decide (s.tag.number = 23#u32))
      else asn1.Check.time_mark s b .Der (decide (s.tag.number = 23#u32)) := by
  unfold asn1.Check.time_byte
  have h1 : ¬ s.count ≥ asn1.MAX_TIME_LEN := by simp only [asn1.MAX_TIME_LEN]; scalar_tac
  simp only [h1, ↓reduceIte]
  by_cases hd : IsDig b
  · have : ((b >= 48#u8) && (b <= 57#u8)) = true := by
      unfold IsDig at hd; simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> scalar_tac
    simp only [this, hd, ↓reduceIte]
  · have : ((b >= 48#u8) && (b <= 57#u8)) = false := by
      unfold IsDig at hd; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h48 : 48 ≤ b.val
      · right; scalar_tac
      · left; scalar_tac
    simp only [this, hd, Bool.false_eq_true, ↓reduceIte]

theorem sat_sub_val (b : U8) (h : 48 ≤ b.val) :
    (core.num.U8.saturating_sub b 48#u8).val = b.val - 48 := by
  have hb : b.val < 256 := b.bv.isLt
  change (BitVec.ofNat 8 (max 0 (b.val - 48))).toNat = _
  rw [BitVec.toNat_ofNat]
  simp only [Nat.zero_max]
  omega

/-- A digit of the date and time while fewer than `full` are in. -/
theorem date_digit_ok (s : asn1.Check) (d : U8) (utc : Bool) (hd : d.val < 10)
    (hn : s.time_digits.val < full utc) (hv : s.time_value.val < 10 ^ s.time_digits.val) :
    ∃ (v n : _), v.val = s.time_value.val * 10 + d.val ∧ n.val = s.time_digits.val + 1 ∧
      asn1.Check.date_digit s d utc =
        ok (.Ok (), { s with time_value := v, time_digits := n }) := by
  have hfull : (if utc then 12#usize else 14#usize).val = full utc := by cases utc <;> rfl
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
  have hv14 : s.time_value.val < 10 ^ 14 := by
    have : s.time_digits.val ≤ 14 := by unfold full at hn; split at hn <;> omega
    calc s.time_value.val < 10 ^ s.time_digits.val := hv
      _ ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) this
  have hmul := U64.checked_mul_bv_spec s.time_value 10#u64
  obtain ⟨m, hm, hmv⟩ : ∃ m : U64, U64.checked_mul s.time_value 10#u64 = some m ∧
      m.val = s.time_value.val * 10 := by
    split at hmul
    · rename_i z hz; exact ⟨z, hz, by simpa using hmul.2.1⟩
    · simp at hmul; omega
  have hadd := U64.checked_add_bv_spec m (core.convert.num.FromU64U8.from d)
  obtain ⟨a, ha, hav⟩ : ∃ a : U64, U64.checked_add m (core.convert.num.FromU64U8.from d) = some a ∧
      a.val = s.time_value.val * 10 + d.val := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, by rw [hadd.2.1, hmv, core.convert.num.FromU64U8.from_val_eq]⟩
    · simp [core.convert.num.FromU64U8.from_val_eq] at hadd; omega
  have hadd2 := Usize.checked_add_bv_spec s.time_digits 1#usize
  obtain ⟨n, hn2, hnv⟩ : ∃ n : Usize, Usize.checked_add s.time_digits 1#usize = some n ∧
      n.val = s.time_digits.val + 1 := by
    split at hadd2
    · rename_i z hz; exact ⟨z, hz, hadd2.2.1⟩
    · have : 4294967295 ≤ Usize.max := by scalar_tac
      simp at hadd2; unfold full at hn; split at hn <;> omega
  refine ⟨a, n, hav, hnv, ?_⟩
  have hlt : ¬ s.time_digits ≥ (if utc then 12#usize else 14#usize) := by
    cases utc <;> simp [full] at hn ⊢ <;> scalar_tac
  unfold asn1.Check.date_digit
  cases utc <;> simp_all [lift, core.option.Option.ok_or, Library.result_branch_ok]

theorem date_digit_full (s : asn1.Check) (d : U8) (utc : Bool)
    (hn : full utc ≤ s.time_digits.val) :
    asn1.Check.date_digit s d utc = ok (.Err .Time, s) := by
  unfold asn1.Check.date_digit
  have : s.time_digits ≥ (if utc then 12#usize else 14#usize) := by
    cases utc <;> simp [full] at hn ⊢ <;> scalar_tac
  cases utc <;> simp_all

theorem time_digit_phase0 (s : asn1.Check) (b : U8) (utc : Bool)
    (hp : s.time_phase = 0#u8) :
    asn1.Check.time_digit s b utc =
      asn1.Check.date_digit s (core.num.U8.saturating_sub b 48#u8) utc := by
  unfold asn1.Check.time_digit
  rw [hp]
  simp only [lift, bind_tc_ok, bind_ok]
  rfl

theorem time_digit_phase1 (s : asn1.Check) (b : U8) (utc : Bool) (hp : s.time_phase = 1#u8)
    (hf : s.fraction.val < 1048576) :
    ∃ n : Usize, n.val = s.fraction.val + 1 ∧
      asn1.Check.time_digit s b utc = ok (.Ok (), { s with fraction := n }) := by
  have hadd := Usize.checked_add_bv_spec s.fraction 1#usize
  obtain ⟨n, hn, hnv⟩ : ∃ n : Usize, Usize.checked_add s.fraction 1#usize = some n ∧
      n.val = s.fraction.val + 1 := by
    split at hadd
    · rename_i z hz; exact ⟨z, hz, hadd.2.1⟩
    · have : 4294967295 ≤ Usize.max := by scalar_tac
      simp at hadd; omega
  refine ⟨n, hnv, ?_⟩
  unfold asn1.Check.time_digit
  rw [hp]
  simp only [lift, hn, core.option.Option.ok_or, Library.result_branch_ok, bind_tc_ok, bind_ok]
  rfl

theorem time_digit_phase3 (s : asn1.Check) (b : U8) (utc : Bool) (hp : s.time_phase = 3#u8) :
    asn1.Check.time_digit s b utc = ok (.Err .Time, s) := by
  unfold asn1.Check.time_digit
  rw [hp]
  simp only [lift, bind_tc_ok, bind_ok]
  rfl

/-- The fraction mark, the Z and the other marks, under DER. -/
theorem time_mark_der (s : asn1.Check) (b : U8) (utc : Bool) :
    asn1.Check.time_mark s b .Der utc =
      ok (if b.val = 46 ∧ s.time_phase = 0#u8 ∧ utc = false then (.Ok (), { s with time_phase := 1#u8 })
        else if b.val = 90 ∧ (s.time_phase = 0#u8 ∨
            (s.time_phase = 1#u8 ∧ s.fraction.val ≠ 0 ∧ s.last.val ≠ 48))
          then (.Ok (), { s with time_phase := 3#u8 })
        else (.Err .Time, s)) := by
  simp only [asn1.Check.time_mark, asn1.Check.fraction_mark, asn1.Check.zone_mark,
    asn1.Check.offset_mark, bind_tc_ok, bind_ok]
  cases utc <;> split_ifs <;> simp_all [eq_iff_val] <;> scalar_tac

theorem calendar_finish_eq (s : asn1.Check) (utc : Bool) (hd : s.time_digits.val = full utc)
    (hv : s.time_value.val < 10 ^ 14) :
    asn1.Check.calendar_finish s utc =
      ok (if CalOk utc s.time_value.val then .Ok () else .Err .Time) := by
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
  have hfull : (if utc then 12#usize else 14#usize).val = full utc := by cases utc <;> rfl
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := if utc then 12#usize else 14#usize)
    (y := core.cmp.impls.OrdUsize.min s.time_digits (if utc then 12#usize else 14#usize))
    (by rw [core.cmp.impls.OrdUsize.min_val]; omega))
  have hi10 : i1.val = 0 := by
    rw [hi1v.1, core.cmp.impls.OrdUsize.min_val, hfull, hd]; simp
  have hmul := U64.checked_mul_bv_spec s.time_value 1#u64
  obtain ⟨v, hm, hvv⟩ : ∃ v : U64, U64.checked_mul s.time_value 1#u64 = some v ∧
      v.val = s.time_value.val := by
    split at hmul
    · rename_i z hz; exact ⟨z, hz, by simpa using hmul.2.1⟩
    · simp at hmul; omega
  obtain ⟨y, hy, hyv⟩ := div_ok v 10000000000#u64 (by decide)
  obtain ⟨fy, hfy, hfyv⟩ := full_year_eq y (by rw [hyv]; simp; omega) utc
  obtain ⟨i4, hi4, hi4v⟩ := div_ok v 100000000#u64 (by decide)
  obtain ⟨mo, hmo, hmov⟩ := rem_ok i4 100#u64 (by decide)
  obtain ⟨i6, hi6, hi6v⟩ := div_ok v 1000000#u64 (by decide)
  obtain ⟨d, hdd, hdv⟩ := rem_ok i6 100#u64 (by decide)
  obtain ⟨clock, hcl, hclv⟩ := rem_ok v 1000000#u64 (by decide)
  simp at hyv hi4v hmov hi6v hdv hclv
  rw [hi4v] at hmov
  rw [hi6v] at hdv
  rw [hvv] at hyv hmov hdv hclv
  have hF : (if utc = true then ok 12#usize else ok 14#usize : Result Usize) =
      ok (if utc = true then 12#usize else 14#usize) := by cases utc <;> rfl
  unfold asn1.Check.calendar_finish
  rw [hF]
  simp only [lift, bind_tc_ok, bind_ok]
  rw [hi1]
  simp only [bind_tc_ok, bind_ok, hi10, lift, hm, hy, hfy, hi4, hmo, hi6, hdd, hcl]
  have hfyv' : fy.val = (if utc then (if 50 ≤ s.time_value.val / 10000000000 then
      s.time_value.val / 10000000000 + 1900 else s.time_value.val / 10000000000 + 2000)
      else s.time_value.val / 10000000000) := by rw [hfyv, hyv]
  by_cases hmon : 1 ≤ mo.val ∧ mo.val ≤ 12
  · obtain ⟨dd, hdm, hddv⟩ := (days_in_month_eq fy mo).1 hmon
    rw [hdm]
    simp only [Library.result_branch_ok, bind_tc_ok, bind_ok]
    rw [clock_finish_eq]
    have hld : decide (d = dd) = decide (d.val = dd.val) := by
      simp only [decide_eq_decide]; exact eq_iff_val d dd
    rw [hld]
    unfold CalOk
    simp only []
    rw [hmov] at hmon
    rw [hfyv', hmov] at hddv
    split_ifs <;> simp_all [eq_iff_val] <;> omega
  · rw [(days_in_month_eq fy mo).2 hmon]
    simp only [Library.result_branch_err, Library.result_residual_same, bind_tc_ok, bind_ok]
    have hn : ¬ CalOk utc s.time_value.val := by
      intro h
      simp only [CalOk] at h
      exact hmon (by rw [hmov]; exact ⟨h.1, h.2.1⟩)
    simp [hn]

theorem time_digits_finish_eq (s : asn1.Check) (utc : Bool) (hd : s.time_digits.val ≤ full utc) :
    asn1.Check.time_digits_finish s .Der utc =
      ok (if s.time_digits.val = full utc then .Ok () else .Err .Time) := by
  have heq : asn1.Rules.Insts.CoreCmpPartialEqRules.eq asn1.Rules.Der asn1.Rules.Der = ok true := by
    simp [asn1.Rules.Insts.CoreCmpPartialEqRules.eq, asn1.Rules.read_discriminant]
  unfold asn1.Check.time_digits_finish
  cases utc <;> simp only [full, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok, heq,
      core.num.Usize.is_multiple_of, UScalar.is_multiple_of] at hd ⊢ <;>
    split_ifs <;> simp_all [eq_iff_val] <;> scalar_tac

theorem time_finish_eq (s : asn1.Check) (utc : Bool) (hutc : decide (s.tag.number = 23#u32) = utc)
    (hd : s.time_digits.val ≤ full utc) (hv : s.time_value.val < 10 ^ 14)
    (hp : s.time_phase = 0#u8 ∨ s.time_phase = 1#u8 ∨ s.time_phase = 3#u8) :
    asn1.Check.time_finish s .Der =
      ok (if s.time_digits.val = full utc ∧ CalOk utc s.time_value.val ∧ s.time_phase = 3#u8
        then .Ok () else .Err .Time) := by
  have hber : asn1.Rules.Insts.CoreCmpPartialEqRules.eq asn1.Rules.Der asn1.Rules.Ber = ok false := by
    simp [asn1.Rules.Insts.CoreCmpPartialEqRules.eq, asn1.Rules.read_discriminant]
  unfold asn1.Check.time_finish
  rw [hutc, time_digits_finish_eq s utc hd]
  by_cases hfull : s.time_digits.val = full utc
  · simp only [hfull, ↓reduceIte, bind_tc_ok, bind_ok, Library.result_branch_ok, true_and]
    rw [calendar_finish_eq s utc hfull hv]
    by_cases hcal : CalOk utc s.time_value.val
    · simp only [hcal, ↓reduceIte, bind_tc_ok, bind_ok, Library.result_branch_ok, hber, true_and]
      rcases hp with hp | hp | hp <;> rw [hp]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact rfl
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact rfl
      · exact rfl
    · simp only [hcal, ↓reduceIte, bind_tc_ok, bind_ok, Library.result_branch_err,
        Library.result_residual_same, false_and]
  · simp only [hfull, ↓reduceIte, bind_tc_ok, bind_ok, Library.result_branch_err,
      Library.result_residual_same, false_and]

/-! ## The run of the time check -/

/-- What the DER time check holds after the octets `p`: the date and time
digits `D` first, then nothing, a fraction mark and fraction digits, or a Z
after either. -/
def TimeShape (utc : Bool) (p : List U8) (s : asn1.Check) : Prop :=
  ∃ D rest, p = D ++ rest ∧ AllDig D ∧ D.length ≤ full utc ∧
    s.time_digits.val = D.length ∧ s.time_value.val = dec D ∧
    ((rest = [] ∧ s.time_phase = 0#u8 ∧ s.fraction.val = 0) ∨
     (∃ x F, rest = x :: F ∧ x.val = 46 ∧ AllDig F ∧ utc = false ∧ s.time_phase = 1#u8 ∧
        s.fraction.val = F.length) ∨
     (∃ z, rest = [z] ∧ z.val = 90 ∧ s.time_phase = 3#u8) ∨
     (∃ x F z, rest = x :: (F ++ [z]) ∧ x.val = 46 ∧ AllDig F ∧ F ≠ [] ∧
        (∀ l, F.getLast? = some l → l.val ≠ 48) ∧ z.val = 90 ∧ utc = false ∧
        s.time_phase = 3#u8))

/-- A time contents octet the DER check takes after `p`: a date or time digit
while fewer than `full` are in, the fraction mark, a Z after the digits;
after the fraction mark, a digit, or a Z after a last fraction digit other
than 0. -/
def timeGood (utc : Bool) (p : List U8) (b : U8) : Prop :=
  (AllDig p ∧ ((IsDig b ∧ p.length < full utc) ∨ (b.val = 46 ∧ utc = false) ∨ b.val = 90)) ∨
  ((∃ D x F, p = D ++ x :: F ∧ AllDig D ∧ x.val = 46 ∧ AllDig F) ∧
    (IsDig b ∨ (b.val = 90 ∧ ∃ l, p.getLast? = some l ∧ IsDig l ∧ l.val ≠ 48)))

/-- The octets the DER time check refuses. -/
def timeBad (utc : Bool) (p : List U8) (b : U8) : Prop := ¬ timeGood utc p b

theorem allDig_append (A B : List U8) : AllDig (A ++ B) ↔ AllDig A ∧ AllDig B := by
  unfold AllDig; simp only [List.mem_append]
  exact ⟨fun h => ⟨fun b hb => h b (Or.inl hb), fun b hb => h b (Or.inr hb)⟩,
    fun ⟨h1, h2⟩ b hb => hb.elim (h1 b) (h2 b)⟩

theorem not_dig_of (x : U8) (h : x.val = 46 ∨ x.val = 90) : ¬ IsDig x := by
  unfold IsDig; omega

theorem no_split_of_allDig (p : List U8) (hp : AllDig p) :
    ¬ ∃ D x F, p = D ++ x :: F ∧ AllDig D ∧ x.val = 46 ∧ AllDig F := by
  rintro ⟨D, x, F, rfl, _, hx, _⟩
  exact not_dig_of x (Or.inl hx) (hp x (by simp))

theorem no_split_of_last (p : List U8) (z : U8) (hz : z.val = 90) (hl : p.getLast? = some z) :
    ¬ ∃ D x F, p = D ++ x :: F ∧ AllDig D ∧ x.val = 46 ∧ AllDig F := by
  rintro ⟨D, x, F, rfl, _, hx, hF⟩
  cases F using List.reverseRecOn with
  | nil =>
    simp at hl; subst hl; omega
  | append_singleton F y =>
    have he : D ++ x :: (F ++ [y]) = (D ++ x :: F) ++ [y] := by simp
    rw [he, List.getLast?_append] at hl
    have : y = z := by
      simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hl; exact hl
    subst this
    exact not_dig_of y (Or.inr hz) (hF y (by simp))

theorem not_allDig_of_mem (p : List U8) (x : U8) (hx : x ∈ p) (h : x.val = 46 ∨ x.val = 90) :
    ¬ AllDig p := fun hp => not_dig_of x h (hp x hx)

theorem content_time (s : asn1.Check) (b : U8) (hn : s.tag.number = 23#u32 ∨ s.tag.number = 24#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.time_byte s b .Der := by
  unfold asn1.Check.content_byte
  rcases hn with hn | hn <;> rw [hn] <;> rfl

/-- A step whose contents check changes only the time fields. -/
theorem step_time_with (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (hlen : p.length < 1048576) (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1))
    (htag : s1.tag = s.tag) (hcount : s1.count = s.count) (hfirst : s1.first = s.first)
    (hlast : s1.last = s.last) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ Base t (p ++ [b]) s' ∧
        s'.time_value = s1.time_value ∧ s'.time_digits = s1.time_digits ∧
        s'.time_phase = s1.time_phase ∧ s'.fraction = s1.fraction) := by
  have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
  rw [stepF_univ s b hr hcls' r s1 hc]
  constructor
  · intro e he
    subst he
    exact ⟨_, rfl, rfl⟩
  · intro hr'
    subst hr'
    have hb1 : Base t p s1 :=
      ⟨by rw [htag, hb.tag], by rw [hcount, hb.count], fun x hx => by rw [hfirst]; exact hb.first x hx,
        fun x hx => by rw [hlast]; exact hb.last x hx⟩
    obtain ⟨n, hn, hfb⟩ := finish_byte_ok s1 b (by rw [hb1.count]; exact hlen)
    simp only [hfb, bind_tc_ok, bind_ok]
    exact ⟨_, rfl, rfl, by refine base_snoc t p s1 b n hb1 hn _ ?_ ?_ ?_ ?_ <;> rfl,
      rfl, rfl, rfl, rfl⟩

theorem getLast_split (D F : List U8) (x : U8) :
    (D ++ x :: F).getLast? = if F = [] then some x else F.getLast? := by
  cases F using List.reverseRecOn with
  | nil => simp
  | append_singleton F y =>
    have he : D ++ x :: (F ++ [y]) = (D ++ x :: F) ++ [y] := by simp
    rw [he, List.getLast?_append]
    simp

theorem ite_true_of {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_false_of {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- One octet through the DER time check, with the state it keeps. -/
theorem time_step (utc : Bool) (t : asn1.Tag) (hcls : t.class = .Universal)
    (hn : t.number = if utc then 23#u32 else 24#u32) (p : List U8) (s : asn1.Check) (b : U8)
    (hp : p.length < 64) (hb : Base t p s) (hsh : TimeShape utc p s) (hr : s.result = .Ok ()) :
    (timeBad utc p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Err .Time) ∧
    (¬ timeBad utc p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧
      Base t (p ++ [b]) s' ∧ TimeShape utc (p ++ [b]) s') := by
  have hnum : s.tag.number = 23#u32 ∨ s.tag.number = 24#u32 := by
    rw [hb.tag, hn]; cases utc
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hutc : decide (s.tag.number = 23#u32) = utc := by
    rw [hb.tag, hn]; cases utc <;> decide
  have hcount : s.count.val < 64 := by rw [hb.count]; exact hp
  have hlen : p.length < 1048576 := by omega
  have hc := content_time s b hnum
  rw [time_byte_eq s b hcount, hutc] at hc
  unfold timeBad
  obtain ⟨D, rest, rfl, hD, hDl, htd, htv, hshape⟩ := hsh
  rcases hshape with ⟨rfl, hph, hfr⟩ | ⟨x, F, rfl, hx, hF, hu, hph, hfr⟩ | ⟨z, rfl, hz, hph⟩ |
    ⟨x, F, z, rfl, hx, hF, hFne, hFl, hz, hu, hph⟩
  · -- the date and time digits so far
    simp only [List.append_nil] at hb hp hlen ⊢
    by_cases hdig : IsDig b
    · rw [ite_true_of _ _ hdig, time_digit_phase0 s b utc hph] at hc
      have hd10 : (core.num.U8.saturating_sub b 48#u8).val < 10 := by
        rw [sat_sub_val b hdig.1]; unfold IsDig at hdig; omega
      by_cases hlt : D.length < full utc
      · obtain ⟨v, n, hv, hn', hdd⟩ := date_digit_ok s _ utc hd10 (by rw [htd]; exact hlt)
          (by rw [htv, htd]; exact dec_lt D hD)
        rw [hdd] at hc
        have hgood : timeGood utc D b := Or.inl ⟨hD, Or.inl ⟨hdig, hlt⟩⟩
        refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
        obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
          (step_time_with t D s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).2 rfl
        refine ⟨s', h1, h2, h3, D ++ [b], [], by simp, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩
        · rw [allDig_append]
          exact ⟨hD, fun y hy => by simp at hy; subst hy; exact hdig⟩
        · simp; omega
        · rw [h5, hn', htd]; simp
        · rw [h4, hv, dec_snoc, sat_sub_val b hdig.1, htv]
        · rw [h6]; exact hph
        · rw [h7]; exact hfr
      · rw [date_digit_full s _ utc (by rw [htd]; omega)] at hc
        have hbad : ¬ timeGood utc D b := by
          rintro (⟨_, ⟨_, h⟩ | ⟨h46, _⟩ | h90⟩ | ⟨hsplit, _⟩)
          · exact hlt h
          · exact not_dig_of b (Or.inl h46) hdig
          · exact not_dig_of b (Or.inr h90) hdig
          · exact no_split_of_allDig D hD hsplit
        exact ⟨fun _ => (step_time_with t D s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).1 .Time rfl,
          fun h => absurd hbad h⟩
    · rw [ite_false_of _ _ hdig, time_mark_der] at hc
      by_cases h46 : b.val = 46 ∧ utc = false
      · rw [ite_true_of _ _ ⟨h46.1, hph, h46.2⟩] at hc
        have hgood : timeGood utc D b := Or.inl ⟨hD, Or.inr (Or.inl h46)⟩
        refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
        obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
          (step_time_with t D s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).2 rfl
        refine ⟨s', h1, h2, h3, D, [b], rfl, hD, hDl, by rw [h5]; exact htd, by rw [h4]; exact htv,
          Or.inr (Or.inl ⟨b, [], rfl, h46.1, fun _ h => by simp at h, h46.2, h6, ?_⟩)⟩
        rw [h7]; exact hfr
      · rw [ite_false_of _ _ (fun h => h46 ⟨h.1, h.2.2⟩)] at hc
        by_cases h90 : b.val = 90
        · rw [ite_true_of _ _ ⟨h90, Or.inl hph⟩] at hc
          have hgood : timeGood utc D b := Or.inl ⟨hD, Or.inr (Or.inr h90)⟩
          refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
          obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
            (step_time_with t D s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).2 rfl
          exact ⟨s', h1, h2, h3, D, [b], rfl, hD, hDl, by rw [h5]; exact htd,
            by rw [h4]; exact htv, Or.inr (Or.inr (Or.inl ⟨b, rfl, h90, h6⟩))⟩
        · rw [ite_false_of _ _ (fun h => h90 h.1)] at hc
          have hbad : ¬ timeGood utc D b := by
            rintro (⟨_, ⟨h, _⟩ | h | h⟩ | ⟨hsplit, _⟩)
            · exact hdig h
            · exact h46 h
            · exact h90 h
            · exact no_split_of_allDig D hD hsplit
          exact ⟨fun _ => (step_time_with t D s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).1 .Time rfl,
            fun h => absurd hbad h⟩
  · -- after the fraction mark
    have hsplit : ∃ D' x' F', D ++ x :: F = D' ++ x' :: F' ∧ AllDig D' ∧ x'.val = 46 ∧ AllDig F' :=
      ⟨D, x, F, rfl, hD, hx, hF⟩
    have hnot : ¬ AllDig (D ++ x :: F) :=
      not_allDig_of_mem _ x (by simp) (Or.inl hx)
    by_cases hdig : IsDig b
    · rw [ite_true_of _ _ hdig] at hc
      obtain ⟨n, hnv, hd1⟩ := time_digit_phase1 s b utc hph (by rw [hfr]; simp at hp; omega)
      rw [hd1] at hc
      have hgood : timeGood utc (D ++ x :: F) b := Or.inr ⟨hsplit, Or.inl hdig⟩
      refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
      obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
        (step_time_with t _ s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).2 rfl
      refine ⟨s', h1, h2, h3, D, x :: (F ++ [b]), by simp, hD, hDl, by rw [h5]; exact htd,
        by rw [h4]; exact htv, Or.inr (Or.inl ⟨x, F ++ [b], rfl, hx, ?_, hu, by rw [h6]; exact hph,
          by rw [h7, hnv, hfr]; simp⟩)⟩
      rw [allDig_append]; exact ⟨hF, fun y hy => by simp at hy; subst hy; exact hdig⟩
    · rw [ite_false_of _ _ hdig, time_mark_der] at hc
      have hph0 : ¬ s.time_phase = 0#u8 := by rw [hph]; decide
      rw [ite_false_of _ _ (fun h => hph0 h.2.1)] at hc
      by_cases hB : b.val = 90 ∧ F ≠ [] ∧ ∀ l, F.getLast? = some l → l.val ≠ 48
      · obtain ⟨h90, hFne, hFl⟩ := hB
        obtain ⟨l, hl⟩ : ∃ l, F.getLast? = some l := by
          cases h : F.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp h) hFne
          | some l => exact ⟨l, rfl⟩
        have hlast : s.last = l := hb.last l (by rw [getLast_split, ite_false_of _ _ hFne, hl])
        have hcond : b.val = 90 ∧ (s.time_phase = 0#u8 ∨
            (s.time_phase = 1#u8 ∧ s.fraction.val ≠ 0 ∧ s.last.val ≠ 48)) := by
          refine ⟨h90, Or.inr ⟨hph, ?_, ?_⟩⟩
          · rw [hfr]; intro h; exact hFne (List.length_eq_zero_iff.mp h)
          · rw [hlast]; exact hFl l hl
        rw [ite_true_of _ _ hcond] at hc
        have hgood : timeGood utc (D ++ x :: F) b :=
          Or.inr ⟨hsplit, Or.inr ⟨h90, l, by rw [getLast_split, ite_false_of _ _ hFne, hl],
            hF l (List.mem_of_getLast? hl), hFl l hl⟩⟩
        refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
        obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
          (step_time_with t _ s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).2 rfl
        exact ⟨s', h1, h2, h3, D, x :: (F ++ [b]), by simp, hD, hDl, by rw [h5]; exact htd,
          by rw [h4]; exact htv,
          Or.inr (Or.inr (Or.inr ⟨x, F, b, rfl, hx, hF, hFne, hFl, h90, hu, h6⟩))⟩
      · have hcond : ¬ (b.val = 90 ∧ (s.time_phase = 0#u8 ∨
            (s.time_phase = 1#u8 ∧ s.fraction.val ≠ 0 ∧ s.last.val ≠ 48))) := by
          rintro ⟨h90, h | ⟨_, hf0, hl48⟩⟩
          · exact hph0 h
          · apply hB
            have hFne : F ≠ [] := fun h => hf0 (by rw [hfr, h]; rfl)
            refine ⟨h90, hFne, fun l hl => ?_⟩
            have : s.last = l := hb.last l (by rw [getLast_split, ite_false_of _ _ hFne, hl])
            rw [← this]; exact hl48
        rw [ite_false_of _ _ hcond] at hc
        have hbad : ¬ timeGood utc (D ++ x :: F) b := by
          rintro (⟨h, _⟩ | ⟨_, h | ⟨h90, l, hl, hld, hl48⟩⟩)
          · exact hnot h
          · exact hdig h
          · apply hB
            have hFne : F ≠ [] := by
              intro h0
              rw [getLast_split, ite_true_of _ _ h0] at hl
              cases hl
              exact not_dig_of x (Or.inl hx) hld
            rw [getLast_split, ite_false_of _ _ hFne] at hl
            exact ⟨h90, hFne, fun l' hl' => by rw [hl'] at hl; cases hl; exact hl48⟩
        exact ⟨fun _ => (step_time_with t _ s b hb hr hcls hlen _ _ hc rfl rfl rfl rfl).1 .Time rfl,
          fun h => absurd hbad h⟩
  all_goals
    -- after the Z
    have hph0 : ¬ s.time_phase = 0#u8 := by rw [hph]; decide
    have hph1 : ¬ s.time_phase = 1#u8 := by rw [hph]; decide
    have herr : asn1.Check.content_byte s b .Der = ok (.Err .Time, s) := by
      rw [hc]
      by_cases hdig : IsDig b
      · rw [ite_true_of _ _ hdig, time_digit_phase3 s b utc hph]
      · rw [ite_false_of _ _ hdig, time_mark_der, ite_false_of _ _ (fun h => hph0 h.2.1),
          ite_false_of _ _ (fun h => h.2.elim hph0 (fun h' => hph1 h'.1))]
    refine ⟨fun _ => (step_time_with t _ s b hb hr hcls hlen _ _ herr rfl rfl rfl rfl).1 .Time rfl,
      fun h => absurd ?_ h⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact not_allDig_of_mem _ z (by simp) (Or.inr hz) h
    · exact no_split_of_last _ z hz (by rw [getLast_split]; simp) h

/-- What `finish` asks of the time contents the check has taken: all
`full` date and time digits, a valid calendar value, and the Z, after a
fraction for `GeneralizedTime`. -/
def TimeEnd (utc : Bool) (c : List U8) : Prop :=
  ∃ D rest, c = D ++ rest ∧ AllDig D ∧ D.length = full utc ∧ CalOk utc (dec D) ∧
    ((∃ z, rest = [z] ∧ z.val = 90) ∨
     (∃ x F z, rest = x :: (F ++ [z]) ∧ x.val = 46 ∧ AllDig F ∧ F ≠ [] ∧
        (∀ l, F.getLast? = some l → l.val ≠ 48) ∧ z.val = 90 ∧ utc = false))

theorem digits_unique : ∀ (D D' r r' : List U8), AllDig D → AllDig D' →
    (∀ y r0, r = y :: r0 → ¬ IsDig y) → (∀ y r0, r' = y :: r0 → ¬ IsDig y) →
    D ++ r = D' ++ r' → D = D' ∧ r = r'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], y :: D', _, _, _, hD', hr, _, h =>
    absurd (hD' y (by simp)) (hr y (D' ++ _) (by simpa using h))
  | y :: D, [], _, _, hD, _, _, hr', h =>
    absurd (hD y (by simp)) (hr' y (D ++ _) (by simpa using h.symm))
  | y :: D, y' :: D', r, r', hD, hD', hr, hr', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := digits_unique D D' r r' (fun x hx => hD x (by simp [hx]))
      (fun x hx => hD' x (by simp [hx])) hr hr' h
    exact ⟨by rw [h1], h2⟩

theorem time_run (utc : Bool) (t : asn1.Tag) (hcls : t.class = .Universal)
    (hn : t.number = if utc then 23#u32 else 24#u32) (c : List U8) (hc : c.length ≤ 64) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (timeBad utc) [] c then (if TimeEnd utc c then .Ok () else .Err .Time)
        else .Err .Time) := by
  refine run_eq 64 t c hc _ rfl (fun p s => Base t p s ∧ TimeShape utc p s) (timeBad utc) .Time
    ?_ ?_ rfl _ ?_
  · intro p s b hp ⟨hb, hsh⟩ hr
    have h := time_step utc t hcls hn p s b hp hb hsh hr
    refine ⟨h.1, fun hg => ?_⟩
    obtain ⟨s', h1, h2, h3, h4⟩ := h.2 hg
    exact ⟨s', h1, h2, h3, h4⟩
  · exact ⟨base_init t _ rfl rfl, [], [], rfl, fun _ h => by simp at h, Nat.zero_le _, rfl, rfl,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  · intro _ s ⟨hb, hsh⟩ _
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hnum' : s.tag.number = if utc then 23#u32 else 24#u32 := by rw [hb.tag]; exact hn
    have hfin : asn1.Check.finish s .Der = asn1.Check.time_finish s .Der := by
      rw [finish_number s hcls', hnum']; cases utc <;> rfl
    rw [hfin]
    obtain ⟨D, rest, hcD, hD, hDl, htd, htv, hshape⟩ := hsh
    have hutc : decide (s.tag.number = 23#u32) = utc := by rw [hnum']; cases utc <;> decide
    have hv14 : s.time_value.val < 10 ^ 14 := by
      rw [htv]
      calc dec D < 10 ^ D.length := dec_lt D hD
        _ ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by unfold full at hDl; split at hDl <;> omega)
    have hph : s.time_phase = 0#u8 ∨ s.time_phase = 1#u8 ∨ s.time_phase = 3#u8 := by
      rcases hshape with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr h)
    rw [time_finish_eq s utc hutc (by rw [htd]; exact hDl) hv14 hph]
    have hrest : ∀ y r0, rest = y :: r0 → ¬ IsDig y := by
      rintro y r0 rfl
      rcases hshape with ⟨h, _⟩ | ⟨x, F, h, hx, _⟩ | ⟨z, h, hz, _⟩ | ⟨x, F, z, h, hx, _⟩
      · cases h
      · simp only [List.cons.injEq] at h; rw [h.1]; exact not_dig_of x (Or.inl hx)
      · simp only [List.cons.injEq] at h; rw [h.1]; exact not_dig_of z (Or.inr hz)
      · simp only [List.cons.injEq] at h; rw [h.1]; exact not_dig_of x (Or.inl hx)
    have hiff : (s.time_digits.val = full utc ∧ CalOk utc s.time_value.val ∧ s.time_phase = 3#u8) ↔
        TimeEnd utc c := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨D, rest, hcD, hD, by rw [← htd]; exact h1, by rw [← htv]; exact h2, ?_⟩
        rcases hshape with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨z, hz1, hz2, _⟩ |
          ⟨x, F, z, h1', h2', h3', h4', h5', h6', h7', _⟩
        · rw [h] at h3; exact absurd h3 (by decide)
        · rw [h] at h3; exact absurd h3 (by decide)
        · exact Or.inl ⟨z, hz1, hz2⟩
        · exact Or.inr ⟨x, F, z, h1', h2', h3', h4', h5', h6', h7'⟩
      · rintro ⟨D', rest', hc', hD', hDl', hcal, hend⟩
        have hrest' : ∀ y r0, rest' = y :: r0 → ¬ IsDig y := by
          rintro y r0 rfl
          rcases hend with ⟨z, h, hz⟩ | ⟨x, F, z, h, hx, _⟩
          · simp only [List.cons.injEq] at h; rw [h.1]; exact not_dig_of z (Or.inr hz)
          · simp only [List.cons.injEq] at h; rw [h.1]; exact not_dig_of x (Or.inl hx)
        obtain ⟨rfl, rfl⟩ := digits_unique D D' rest rest' hD hD' hrest hrest' (hcD.symm.trans hc')
        refine ⟨by rw [htd]; exact hDl', by rw [htv]; exact hcal, ?_⟩
        rcases hshape with ⟨h, _⟩ | ⟨x, F, h, hx, hF, _⟩ | ⟨_, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩
        · rcases hend with ⟨z, hz, _⟩ | ⟨x, F, z, hz, _⟩ <;> rw [h] at hz <;> cases hz
        · rcases hend with ⟨z, hz, hz90⟩ | ⟨x', F', z, hz, _, _, _, _, hz90, _⟩
          · rw [h] at hz
            simp only [List.cons.injEq] at hz
            exfalso; rw [hz.1] at hx; omega
          · rw [h] at hz
            simp only [List.cons.injEq] at hz
            have : z ∈ F := by rw [hz.2]; simp
            exact absurd (hF z this) (not_dig_of z (Or.inr hz90))
        · exact h
        · exact h
    by_cases h : TimeEnd utc c
    · rw [ite_true_of _ _ (hiff.2 h), ite_true_of _ _ h]
    · rw [ite_false_of _ _ (fun h' => h (hiff.1 h')), ite_false_of _ _ h]

/-! ## Digits of the translation as digits of the spec -/

theorem dec_append (A B : List U8) : dec (A ++ B) = dec A * 10 ^ B.length + dec B := by
  induction B using List.reverseRecOn with
  | nil => simp [dec]
  | append_singleton B b ih =>
    rw [← List.append_assoc, dec_snoc, ih, dec_snoc, List.length_append, List.length_singleton,
      Nat.pow_succ]
    ring

theorem allDig_take_drop (l : List U8) (n : Nat) (h : AllDig l) :
    AllDig (l.take n) ∧ AllDig (l.drop n) := by
  rw [← List.take_append_drop n l, allDig_append] at h
  exact h

theorem two_cases {α : Type} : ∀ (l : List α), l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _ :: _, h => by simp at h

theorem block2 (Y : List U8) (h : AllDig Y) (hl : Y.length = 2) :
    Y.map (·.val) = Asn1Spec.digits2 (dec Y) ∧ dec Y < 100 := by
  obtain ⟨a, b, rfl⟩ := two_cases Y hl
  have ha := h a (by simp)
  have hb := h b (by simp)
  unfold IsDig at ha hb
  simp only [dec, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, Asn1Spec.digits2,
    List.cons.injEq, and_true]
  omega

theorem block2_inv (Y : List U8) (n : Nat) (hn : n < 100)
    (h : Y.map (·.val) = Asn1Spec.digits2 n) : AllDig Y ∧ dec Y = n := by
  have hl : Y.length = 2 := by
    have := congrArg List.length h; simpa [Asn1Spec.digits2] using this
  obtain ⟨a, b, rfl⟩ := two_cases Y hl
  simp only [List.map_cons, List.map_nil, Asn1Spec.digits2, List.cons.injEq, and_true] at h
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold IsDig
    rcases hx with rfl | rfl <;> omega
  · simp only [dec, List.foldl_cons, List.foldl_nil]
    omega

/-- Splitting a list at `n`. -/
theorem split_at {α : Type} (l : List α) (n : Nat) (h : n ≤ l.length) :
    ∃ A B, l = A ++ B ∧ A.length = n ∧ B.length = l.length - n :=
  ⟨l.take n, l.drop n, (List.take_append_drop n l).symm, List.length_take_of_le h,
    List.length_drop⟩

/-- Ten date and time digits, `MMDDhhmmss`, as the spec writes them. -/
theorem block10 (T : List U8) (h : AllDig T) (hl : T.length = 10) :
    T.map (·.val) = Asn1Spec.digits2 (dec T / 100000000) ++ Asn1Spec.digits2 (dec T / 1000000 % 100) ++
      Asn1Spec.digits2 (dec T / 10000 % 100) ++ Asn1Spec.digits2 (dec T / 100 % 100) ++
      Asn1Spec.digits2 (dec T % 100) := by
  obtain ⟨B1, R1, rfl, h1, hR1⟩ := split_at T 2 (by omega)
  rw [allDig_append] at h
  obtain ⟨B2, R2, rfl, h2, hR2⟩ := split_at R1 2 (by omega)
  rw [allDig_append] at h
  obtain ⟨B3, R3, rfl, h3, hR3⟩ := split_at R2 2 (by omega)
  rw [allDig_append] at h
  obtain ⟨B4, B5, rfl, h4, h5⟩ := split_at R3 2 (by omega)
  rw [allDig_append] at h
  simp only [List.length_append] at hl hR1 hR2 hR3 h5
  obtain ⟨e1, l1⟩ := block2 B1 h.1 h1
  obtain ⟨e2, l2⟩ := block2 B2 h.2.1 h2
  obtain ⟨e3, l3⟩ := block2 B3 h.2.2.1 h3
  obtain ⟨e4, l4⟩ := block2 B4 h.2.2.2.1 h4
  obtain ⟨e5, l5⟩ := block2 B5 h.2.2.2.2 (by omega)
  have hv : dec (B1 ++ (B2 ++ (B3 ++ (B4 ++ B5)))) =
      dec B1 * 100000000 + dec B2 * 1000000 + dec B3 * 10000 + dec B4 * 100 + dec B5 := by
    simp only [dec_append, List.length_append, h2, h3, h4]
    rw [show B5.length = 2 by omega]
    ring
  rw [hv]
  simp only [List.map_append, e1, e2, e3, e4, e5, List.append_assoc]
  have q1 : (dec B1 * 100000000 + dec B2 * 1000000 + dec B3 * 10000 + dec B4 * 100 + dec B5) /
      100000000 = dec B1 := by omega
  have q2 : (dec B1 * 100000000 + dec B2 * 1000000 + dec B3 * 10000 + dec B4 * 100 + dec B5) /
      1000000 % 100 = dec B2 := by omega
  have q3 : (dec B1 * 100000000 + dec B2 * 1000000 + dec B3 * 10000 + dec B4 * 100 + dec B5) /
      10000 % 100 = dec B3 := by omega
  have q4 : (dec B1 * 100000000 + dec B2 * 1000000 + dec B3 * 10000 + dec B4 * 100 + dec B5) /
      100 % 100 = dec B4 := by omega
  have q5 : (dec B1 * 100000000 + dec B2 * 1000000 + dec B3 * 10000 + dec B4 * 100 + dec B5) %
      100 = dec B5 := by omega
  rw [q1, q2, q3, q4, q5]

theorem allGood_append (bad : List U8 → U8 → Prop) :
    ∀ (A p B : List U8), AllGood bad p (A ++ B) ↔ AllGood bad p A ∧ AllGood bad (p ++ A) B
  | [], p, B => by simp [allGood_nil]
  | a :: A, p, B => by
    rw [List.cons_append, allGood_cons, allGood_cons, allGood_append bad A (p ++ [a]) B]
    simp only [List.append_assoc, List.singleton_append, and_assoc]

theorem allGood_digits (utc : Bool) (D : List U8) (hD : AllDig D) (hl : D.length ≤ full utc) :
    AllGood (timeBad utc) [] D := by
  intro q b r hq hbad
  apply hbad
  have hq' : AllDig q := fun x hx => hD x (by rw [hq]; simp [hx])
  refine Or.inl ⟨by simpa using hq', Or.inl ⟨hD b (by rw [hq]; simp), ?_⟩⟩
  have := congrArg List.length hq
  simp at this ⊢
  omega

theorem timeEnd_allGood (utc : Bool) (c : List U8) (h : TimeEnd utc c) :
    AllGood (timeBad utc) [] c := by
  obtain ⟨D, rest, rfl, hD, hDl, _, hend⟩ := h
  rw [allGood_append]
  refine ⟨allGood_digits utc D hD (by omega), ?_⟩
  simp only [List.nil_append]
  rcases hend with ⟨z, rfl, hz⟩ | ⟨x, F, z, rfl, hx, hF, hFne, hFl, hz, hu⟩
  · rw [allGood_cons]
    exact ⟨fun h => h (Or.inl ⟨hD, Or.inr (Or.inr hz)⟩), allGood_nil _ _⟩
  · rw [allGood_cons, allGood_append]
    refine ⟨fun h => h (Or.inl ⟨hD, Or.inr (Or.inl ⟨hx, hu⟩)⟩), ?_, ?_⟩
    · intro q b r hq hbad
      apply hbad
      refine Or.inr ⟨⟨D, x, q, by simp, hD, hx, fun y hy => hF y (by rw [hq]; simp [hy])⟩,
        Or.inl (hF b (by rw [hq]; simp))⟩
    · rw [allGood_cons]
      refine ⟨fun h => h ?_, allGood_nil _ _⟩
      obtain ⟨l, hl⟩ : ∃ l, F.getLast? = some l := by
        cases h : F.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) hFne
        | some l => exact ⟨l, rfl⟩
      refine Or.inr ⟨⟨D, x, F, by simp, hD, hx, hF⟩, Or.inr ⟨hz, l, ?_,
        hF l (List.mem_of_getLast? hl), hFl l hl⟩⟩
      simp only [List.append_assoc, List.singleton_append]
      rw [getLast_split, ite_false_of _ _ hFne, hl]

/-- The date and time digits of a `UTCTime` as the spec writes them. -/
theorem utc_digits (D : List U8) (hD : AllDig D) (hl : D.length = 12) :
    D.map (·.val) = Asn1Spec.digits2 (dec D / 10000000000) ++
      Asn1Spec.digits2 (dec D / 100000000 % 100) ++ Asn1Spec.digits2 (dec D / 1000000 % 100) ++
      Asn1Spec.digits2 (dec D / 10000 % 100) ++ Asn1Spec.digits2 (dec D / 100 % 100) ++
      Asn1Spec.digits2 (dec D % 100) ∧ dec D < 10 ^ 12 := by
  obtain ⟨Y, T, rfl, hY, hT⟩ := split_at D 2 (by omega)
  rw [allDig_append] at hD
  simp only [List.length_append] at hl hT
  obtain ⟨e1, l1⟩ := block2 Y hD.1 hY
  have e2 := block10 T hD.2 (by omega)
  have lT := dec_lt T hD.2
  rw [show T.length = 10 by omega] at lT
  have hv : dec (Y ++ T) = dec Y * 10000000000 + dec T := by
    rw [dec_append, show T.length = 10 by omega]; rfl
  refine ⟨?_, by rw [hv]; omega⟩
  rw [List.map_append, e1, e2, hv]
  have q0 : (dec Y * 10000000000 + dec T) / 10000000000 = dec Y := by omega
  have q1 : (dec Y * 10000000000 + dec T) / 100000000 % 100 = dec T / 100000000 := by omega
  have q2 : (dec Y * 10000000000 + dec T) / 1000000 % 100 = dec T / 1000000 % 100 := by omega
  have q3 : (dec Y * 10000000000 + dec T) / 10000 % 100 = dec T / 10000 % 100 := by omega
  have q4 : (dec Y * 10000000000 + dec T) / 100 % 100 = dec T / 100 % 100 := by omega
  have q5 : (dec Y * 10000000000 + dec T) % 100 = dec T % 100 := by omega
  rw [q0, q1, q2, q3, q4, q5]
  simp only [List.append_assoc]

theorem peel {α : Type} (f : α → Nat) (c : List α) (A B : List Nat) (h : c.map f = A ++ B) :
    ∃ c1 c2, c = c1 ++ c2 ∧ c1.map f = A ∧ c2.map f = B := by
  obtain ⟨c1, c2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  exact ⟨c1, c2, rfl, h1, h2⟩

/-- Six two-digit fields written as the spec writes them are digits, with
this value. -/
theorem utc_digits_inv (D : List U8) (y mo d h mi se : Nat) (hy : y < 100) (hmo : mo < 100)
    (hd : d < 100) (hh : h < 100) (hmi : mi < 100) (hse : se < 100)
    (heq : D.map (·.val) = Asn1Spec.digits2 y ++ Asn1Spec.digits2 mo ++ Asn1Spec.digits2 d ++
      Asn1Spec.digits2 h ++ Asn1Spec.digits2 mi ++ Asn1Spec.digits2 se) :
    AllDig D ∧ D.length = 12 ∧
      dec D = y * 10000000000 + mo * 100000000 + d * 1000000 + h * 10000 + mi * 100 + se := by
  obtain ⟨c5, b6, rfl, h5, h6⟩ := peel _ D _ _ heq
  obtain ⟨c4, b5, rfl, h4, h5'⟩ := peel _ c5 _ _ h5
  obtain ⟨c3, b4, rfl, h3, h4'⟩ := peel _ c4 _ _ h4
  obtain ⟨c2, b3, rfl, h2, h3'⟩ := peel _ c3 _ _ h3
  obtain ⟨b1, b2, rfl, h1, h2'⟩ := peel _ c2 _ _ h2
  obtain ⟨a1, d1⟩ := block2_inv b1 y hy h1
  obtain ⟨a2, d2⟩ := block2_inv b2 mo hmo h2'
  obtain ⟨a3, d3⟩ := block2_inv b3 d hd h3'
  obtain ⟨a4, d4⟩ := block2_inv b4 h hh h4'
  obtain ⟨a5, d5⟩ := block2_inv b5 mi hmi h5'
  obtain ⟨a6, d6⟩ := block2_inv b6 se hse h6
  have len : ∀ (B : List U8) (n : Nat), B.map (·.val) = Asn1Spec.digits2 n → B.length = 2 := by
    intro B n hB; have := congrArg List.length hB; simpa [Asn1Spec.digits2] using this
  have l2 := len b2 _ h2'
  have l3 := len b3 _ h3'
  have l4 := len b4 _ h4'
  have l5 := len b5 _ h5'
  have l6 := len b6 _ h6
  have l1 := len b1 _ h1
  refine ⟨by simp only [allDig_append]; exact ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, by
    simp [l1, l2, l3, l4, l5, l6], ?_⟩
  simp only [dec_append, List.length_append, l2, l3, l4, l5, l6, d1, d2, d3, d4, d5, d6]
  ring

theorem utc_spec (c : List U8) :
    (AllGood (timeBad true) [] c ∧ TimeEnd true c) ↔
      ∃ v, Asn1Spec.PrimDecodes .utcTime (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.UtcTimeContent]
  rw [map_toNat]
  constructor
  · rintro ⟨_, D, rest, rfl, hD, hDl, hcal, hend⟩
    rcases hend with ⟨z, rfl, hz⟩ | ⟨_, _, _, _, _, _, _, _, _, hu⟩
    · obtain ⟨he, hlt⟩ := utc_digits D hD hDl
      unfold CalOk at hcal
      simp only [↓reduceIte] at hcal
      obtain ⟨hm1, hm2, hd1, hd2, hh, hmi, hse⟩ := hcal
      let t : Asn1Spec.UtcTime := ⟨dec D / 10000000000, dec D / 100000000 % 100,
        dec D / 1000000 % 100, dec D / 10000 % 100, dec D / 100 % 100, dec D % 100⟩
      have hfy : (if 50 ≤ dec D / 10000000000 then dec D / 10000000000 + 1900
          else dec D / 10000000000 + 2000) = t.fullYear := by
        simp only [Asn1Spec.UtcTime.fullYear, t]
        split_ifs <;> omega
      rw [hfy] at hd2
      refine ⟨_, t, ⟨?_, by simp only [t]; omega, ⟨hm1, hm2, hd1, hd2⟩, by simp only [t]; omega,
        by simp only [t]; omega, ?_⟩, rfl⟩
      · rw [List.map_append, he]; simp [hz, t]
      · rcases hse with h | ⟨h, _⟩
        · exact h
        · cases h
    · cases hu
  · rintro ⟨v, t, ⟨heq, hy, ⟨hm1, hm2, hd1, hd2⟩, hh, hmi, hse⟩, _⟩
    obtain ⟨D, R, rfl, hDe, hR⟩ := peel _ c _ _ heq
    obtain ⟨z, R', rfl, hz, hR'⟩ := List.map_eq_cons_iff.mp hR
    obtain rfl := List.map_eq_nil_iff.mp hR'
    have hdm := Asn1Spec.daysInMonth_le t.fullYear t.month
    obtain ⟨hD, hDl, hdec⟩ := utc_digits_inv D _ _ _ _ _ _ hy (by omega) (by omega) (by omega)
      (by omega) (by omega) hDe
    have hend : TimeEnd true (D ++ [z]) := by
      refine ⟨D, [z], rfl, hD, hDl, ?_, Or.inl ⟨z, rfl, hz⟩⟩
      unfold CalOk
      simp only [↓reduceIte]
      rw [hdec]
      have q0 : (t.year2 * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 10000000000 = t.year2 := by omega
      have hfy : (if 50 ≤ t.year2 then t.year2 + 1900 else t.year2 + 2000) = t.fullYear := by
        simp only [Asn1Spec.UtcTime.fullYear]; split_ifs <;> omega
      rw [q0, hfy]
      refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, Or.inl (by omega)⟩
      have q2 : (t.year2 * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 1000000 % 100 = t.day := by omega
      have q1 : (t.year2 * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 100000000 % 100 = t.month := by omega
      rw [q1, q2]; exact hd2
    exact ⟨timeEnd_allGood true _ hend, hend⟩

theorem digits4_split (n : Nat) :
    Asn1Spec.digits4 n = Asn1Spec.digits2 (n / 100) ++ Asn1Spec.digits2 (n % 100) := by
  have h1 : n / 100 / 10 % 10 = n / 1000 % 10 := by omega
  have h2 : n % 100 / 10 % 10 = n / 10 % 10 := by omega
  have h3 : n % 100 % 10 = n % 10 := by omega
  simp only [Asn1Spec.digits4, Asn1Spec.digits2, h1, h2, h3, List.cons_append, List.nil_append]

theorem block4 (Y : List U8) (h : AllDig Y) (hl : Y.length = 4) :
    Y.map (·.val) = Asn1Spec.digits4 (dec Y) ∧ dec Y < 10000 := by
  obtain ⟨Y1, Y2, rfl, h1, h2⟩ := split_at Y 2 (by omega)
  rw [allDig_append] at h
  simp only [List.length_append] at hl h2
  obtain ⟨e1, l1⟩ := block2 Y1 h.1 h1
  obtain ⟨e2, l2⟩ := block2 Y2 h.2 (by omega)
  have hv : dec (Y1 ++ Y2) = dec Y1 * 100 + dec Y2 := by
    rw [dec_append, show Y2.length = 2 by omega]; rfl
  rw [hv, digits4_split, List.map_append, e1, e2]
  refine ⟨?_, by omega⟩
  rw [show (dec Y1 * 100 + dec Y2) / 100 = dec Y1 by omega,
    show (dec Y1 * 100 + dec Y2) % 100 = dec Y2 by omega]

theorem block4_inv (Y : List U8) (n : Nat) (hn : n < 10000)
    (h : Y.map (·.val) = Asn1Spec.digits4 n) : AllDig Y ∧ Y.length = 4 ∧ dec Y = n := by
  rw [digits4_split] at h
  obtain ⟨Y1, Y2, rfl, h1, h2⟩ := peel _ Y _ _ h
  obtain ⟨a1, d1⟩ := block2_inv Y1 _ (by omega) h1
  obtain ⟨a2, d2⟩ := block2_inv Y2 _ (by omega) h2
  have l2 : Y2.length = 2 := by
    have := congrArg List.length h2; simpa [Asn1Spec.digits2] using this
  have l1 : Y1.length = 2 := by
    have := congrArg List.length h1; simpa [Asn1Spec.digits2] using this
  refine ⟨by rw [allDig_append]; exact ⟨a1, a2⟩, by simp [l1, l2], ?_⟩
  rw [dec_append, l2, d1, d2]
  omega

/-- The date and time digits of a `GeneralizedTime` as the spec writes them. -/
theorem gen_digits (D : List U8) (hD : AllDig D) (hl : D.length = 14) :
    D.map (·.val) = Asn1Spec.digits4 (dec D / 10000000000) ++
      Asn1Spec.digits2 (dec D / 100000000 % 100) ++ Asn1Spec.digits2 (dec D / 1000000 % 100) ++
      Asn1Spec.digits2 (dec D / 10000 % 100) ++ Asn1Spec.digits2 (dec D / 100 % 100) ++
      Asn1Spec.digits2 (dec D % 100) ∧ dec D < 10 ^ 14 := by
  obtain ⟨Y, T, rfl, hY, hT⟩ := split_at D 4 (by omega)
  rw [allDig_append] at hD
  simp only [List.length_append] at hl hT
  obtain ⟨e1, l1⟩ := block4 Y hD.1 hY
  have e2 := block10 T hD.2 (by omega)
  have lT := dec_lt T hD.2
  rw [show T.length = 10 by omega] at lT
  have hv : dec (Y ++ T) = dec Y * 10000000000 + dec T := by
    rw [dec_append, show T.length = 10 by omega]; rfl
  refine ⟨?_, by rw [hv]; omega⟩
  rw [List.map_append, e1, e2, hv]
  have q0 : (dec Y * 10000000000 + dec T) / 10000000000 = dec Y := by omega
  have q1 : (dec Y * 10000000000 + dec T) / 100000000 % 100 = dec T / 100000000 := by omega
  have q2 : (dec Y * 10000000000 + dec T) / 1000000 % 100 = dec T / 1000000 % 100 := by omega
  have q3 : (dec Y * 10000000000 + dec T) / 10000 % 100 = dec T / 10000 % 100 := by omega
  have q4 : (dec Y * 10000000000 + dec T) / 100 % 100 = dec T / 100 % 100 := by omega
  have q5 : (dec Y * 10000000000 + dec T) % 100 = dec T % 100 := by omega
  rw [q0, q1, q2, q3, q4, q5]
  simp only [List.append_assoc]

theorem gen_digits_inv (D : List U8) (y mo d h mi se : Nat) (hy : y < 10000) (hmo : mo < 100)
    (hd : d < 100) (hh : h < 100) (hmi : mi < 100) (hse : se < 100)
    (heq : D.map (·.val) = Asn1Spec.digits4 y ++ Asn1Spec.digits2 mo ++ Asn1Spec.digits2 d ++
      Asn1Spec.digits2 h ++ Asn1Spec.digits2 mi ++ Asn1Spec.digits2 se) :
    AllDig D ∧ D.length = 14 ∧
      dec D = y * 10000000000 + mo * 100000000 + d * 1000000 + h * 10000 + mi * 100 + se := by
  obtain ⟨c5, b6, rfl, h5, h6⟩ := peel _ D _ _ heq
  obtain ⟨c4, b5, rfl, h4, h5'⟩ := peel _ c5 _ _ h5
  obtain ⟨c3, b4, rfl, h3, h4'⟩ := peel _ c4 _ _ h4
  obtain ⟨c2, b3, rfl, h2, h3'⟩ := peel _ c3 _ _ h3
  obtain ⟨b1, b2, rfl, h1, h2'⟩ := peel _ c2 _ _ h2
  obtain ⟨a1, l1, d1⟩ := block4_inv b1 y hy h1
  obtain ⟨a2, d2⟩ := block2_inv b2 mo hmo h2'
  obtain ⟨a3, d3⟩ := block2_inv b3 d hd h3'
  obtain ⟨a4, d4⟩ := block2_inv b4 h hh h4'
  obtain ⟨a5, d5⟩ := block2_inv b5 mi hmi h5'
  obtain ⟨a6, d6⟩ := block2_inv b6 se hse h6
  have len : ∀ (B : List U8) (n : Nat), B.map (·.val) = Asn1Spec.digits2 n → B.length = 2 := by
    intro B n hB; have := congrArg List.length hB; simpa [Asn1Spec.digits2] using this
  have l2 := len b2 _ h2'
  have l3 := len b3 _ h3'
  have l4 := len b4 _ h4'
  have l5 := len b5 _ h5'
  have l6 := len b6 _ h6
  refine ⟨by simp only [allDig_append]; exact ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, by
    simp [l1, l2, l3, l4, l5, l6], ?_⟩
  simp only [dec_append, List.length_append, l2, l3, l4, l5, l6, d1, d2, d3, d4, d5, d6]
  ring

theorem gen_spec (c : List U8) :
    (AllGood (timeBad false) [] c ∧ TimeEnd false c) ↔
      ∃ v, Asn1Spec.PrimDecodes .generalizedTime (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.GenTimeContent]
  rw [map_toNat]
  constructor
  · rintro ⟨_, D, rest, rfl, hD, hDl, hcal, hend⟩
    obtain ⟨he, hlt⟩ := gen_digits D hD hDl
    unfold CalOk at hcal
    simp only [Bool.false_eq_true, ↓reduceIte, true_and] at hcal
    obtain ⟨hm1, hm2, hd1, hd2, hh, hmi, hse⟩ := hcal
    have hsec : dec D % 100 < 60 ∨ (dec D % 100 = 60 ∧ dec D / 10000 % 100 = 23 ∧
        dec D / 100 % 100 = 59 ∧ dec D / 1000000 % 100 =
          Asn1Spec.daysInMonth (dec D / 10000000000) (dec D / 100000000 % 100)) := hse
    rcases hend with ⟨z, rfl, hz⟩ | ⟨x, F, z, rfl, hx, hF, hFne, hFl, hz, _⟩
    · refine ⟨_, ⟨dec D / 10000000000, dec D / 100000000 % 100, dec D / 1000000 % 100,
        dec D / 10000 % 100, dec D / 100 % 100, dec D % 100, []⟩, ⟨?_, by dsimp only; omega,
        ⟨hm1, hm2, hd1, hd2⟩, by dsimp only; omega, by dsimp only; omega, hsec, by simp,
        by simp⟩, rfl⟩
      rw [List.map_append, he]; simp [hz]
    · refine ⟨_, ⟨dec D / 10000000000, dec D / 100000000 % 100, dec D / 1000000 % 100,
        dec D / 10000 % 100, dec D / 100 % 100, dec D % 100, F.map (fun b => b.val - 48)⟩,
        ⟨?_, by dsimp only; omega, ⟨hm1, hm2, hd1, hd2⟩, by dsimp only; omega,
          by dsimp only; omega, hsec, ?_, ?_⟩, rfl⟩
      · have hFm : (F.map fun b => b.val - 48).map (· + 0x30) = F.map (·.val) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro b hb
          have := hF b hb
          unfold IsDig at this
          simp only [Function.comp_apply]
          omega
        have hne : (F.map fun b => b.val - 48) ≠ [] := by simpa using hFne
        rw [List.map_append, he, ite_false_of _ _ hne, hFm]
        simp [hx, hz]
      · intro dd hdd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hdd
        have := hF b hb
        unfold IsDig at this
        omega
      · rw [List.getLast?_map]
        cases hl : F.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hFne
        | some l =>
          have := hFl l hl
          have hld := hF l (List.mem_of_getLast? hl)
          unfold IsDig at hld
          simp only [Option.map_some, ne_eq, Option.some.injEq]
          omega
  · rintro ⟨v, t, ⟨heq, hy, ⟨hm1, hm2, hd1, hd2⟩, hh, hmi, hse, hfd, hfl⟩, _⟩
    obtain ⟨c1, R, rfl, hc1, hR⟩ := peel _ c _ _ heq
    obtain ⟨z, R', rfl, hz, hR'⟩ := List.map_eq_cons_iff.mp hR
    obtain rfl := List.map_eq_nil_iff.mp hR'
    obtain ⟨D, Fr, rfl, hDe, hFr⟩ := peel _ c1 _ _ hc1
    have hdm := Asn1Spec.daysInMonth_le t.year t.month
    have hsec : t.second < 100 := by omega
    obtain ⟨hD, hDl, hdec⟩ := gen_digits_inv D _ _ _ _ _ _ hy (by omega) (by omega) (by omega)
      (by omega) hsec hDe
    have hcal : CalOk false (dec D) := by
      unfold CalOk
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      rw [hdec]
      have q0 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 10000000000 = t.year := by omega
      have q1 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 100000000 % 100 = t.month := by omega
      have q2 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 1000000 % 100 = t.day := by omega
      have q3 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 10000 % 100 = t.hour := by omega
      have q4 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 100 % 100 = t.minute := by omega
      have q5 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) % 100 = t.second := by omega
      rw [q0, q1, q2, q3, q4, q5]
      exact ⟨hm1, hm2, hd1, hd2, by omega, by omega, hse⟩
    have hend : TimeEnd false ((D ++ Fr) ++ [z]) := by
      by_cases hf0 : t.fraction = []
      · rw [ite_true_of _ _ hf0] at hFr
        obtain rfl := List.map_eq_nil_iff.mp hFr
        exact ⟨D, [z], by simp, hD, hDl, hcal, Or.inl ⟨z, rfl, hz⟩⟩
      · rw [ite_false_of _ _ hf0] at hFr
        obtain ⟨x, F, rfl, hx, hF⟩ := List.map_eq_cons_iff.mp hFr
        have hFd : AllDig F := by
          intro b hb
          have : b.val ∈ t.fraction.map (· + 0x30) := by
            rw [← hF]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
          obtain ⟨dd, hdd, he⟩ := List.mem_map.mp this
          have := hfd dd hdd
          unfold IsDig; omega
        have hFne : F ≠ [] := by
          intro h; subst h; simp at hF; exact hf0 (by simpa [eq_comm] using hF)
        refine ⟨D, x :: (F ++ [z]), by simp, hD, hDl, hcal,
          Or.inr ⟨x, F, z, rfl, hx, hFd, hFne, ?_, hz, rfl⟩⟩
        intro l hl
        have h1 : (F.map (·.val)).getLast? = some l.val := by rw [List.getLast?_map, hl]; rfl
        rw [hF, List.getLast?_map] at h1
        cases hfl' : t.fraction.getLast? with
        | none => rw [hfl'] at h1; cases h1
        | some dd =>
          rw [hfl'] at h1
          simp only [Option.map_some, Option.some.injEq] at h1
          have : dd ≠ 0 := fun h0 => hfl (by rw [hfl', h0])
          omega
    exact ⟨timeEnd_allGood false _ hend, hend⟩

/-! ## The top theorem -/

/-- X.680 46, 47 and X.690 11.7, 11.8, receiver side, for the contents of a
primitive DER encoding of UTCTime and GeneralizedTime of up to
`MAX_TIME_LEN` (64) octets. The translated contents check, run as
`Check::step` runs it and closed with `finish`, accepts exactly the
contents `Asn1Spec.PrimDecodes` gives a value (`UtcTimeContent`,
`GenTimeContent`: YYMMDDhhmmssZ, or YYYYMMDDhhmmss with an optional fraction
not ending in 0, then Z, of a valid date and time), and when it refuses
them its error names the rule `Asn1Spec.PrimError` says they break. -/
theorem time_decode_rfc (k : Asn1Spec.PrimKind) (hk : k = .utcTime ∨ k = .generalizedTime)
    (t : asn1.Tag) (hcls : t.class = .Universal) (hnum : t.number.val = k.tagNumber)
    (c : List U8) (hc : c.length ≤ 64) :
    ∃ r, (do let s ← asn1.Check.new t
             let s ← c.foldlM (fun (s : asn1.Check) (b : U8) => match s.result with
               | .Ok () => do
                 let (r, s') ← asn1.Check.advance_byte s b .Der
                 ok { s' with result := r }
               | .Err _ => ok s) s
             match s.result with
             | .Ok () => asn1.Check.finish s .Der
             | .Err e => ok (.Err e)) = ok r ∧
      (r = .Ok () ↔ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v) ∧
      ∀ e, r = .Err e → ∃ e', Asn1Spec.PrimError k (c.map fun b => UInt8.ofNat b.val) e' ∧
        (match e with
         | .Boolean => e' = .invalidBoolean
         | .Integer => e' = .integerEmpty ∨ e' = .integerNotMinimal
         | .Null => e' = .nullNotEmpty
         | .Bits => e' = .bitStringEmpty ∨ e' = .bitStringUnusedTooLarge ∨
             e' = .bitStringUnusedInEmpty ∨ e' = .bitStringPaddingNotZero ∨
             e' = .bitStringTrailingZero
         | .Oid => e' = .oidEmpty ∨ e' = .oidTruncated ∨ e' = .oidSubidentifierNotMinimal
         | .Charset => e' = .invalidString
         | .Time => e' = .invalidTime
         | _ => False) := by
  rcases hk with rfl | rfl
  · exact kind_result _ c _ _ .Time _ (utc_spec c) (fun e' he' => he') _
      (time_run true t hcls (UScalar.eq_of_val_eq hnum) c hc)
  · exact kind_result _ c _ _ .Time _ (gen_spec c) (fun e' he' => he') _
      (time_run false t hcls (UScalar.eq_of_val_eq hnum) c hc)

#print axioms time_decode_rfc

end Asn1Time

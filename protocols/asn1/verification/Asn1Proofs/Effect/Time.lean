import Library
import FictionetProtoAsn1
import Asn1Proofs.Effect.Base

/-! # Effect lemmas for ASN.1 time checkers (`UTCTime` and `GeneralizedTime`)

Pure effect lemmas for `leap_year`, `days_in_month`, `full_year`,
`clock_finish`, `Check::time_byte`, `Check::date_digit`, `Check::time_digit`,
`Check::time_mark`, `Check::fraction_mark`, `Check::zone_mark`,
`Check::offset_mark`, `Check::calendar_finish`, `Check::time_digits_finish`,
and `Check::time_finish`, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_asn1
open Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Proofs.Effect

theorem eq_iff_val {ty : UScalarTy} (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

private theorem div_u64_ok (x k : U64) (hk : k.val ≠ 0) :
    ∃ z : U64, x / k = ok z ∧ z.val = x.val / k.val :=
  Library.ok_of_spec (U64.div_spec x hk)

private theorem rem_u64_ok (x k : U64) (hk : k.val ≠ 0) :
    ∃ z : U64, x % k = ok z ∧ z.val = x.val % k.val :=
  Library.ok_of_spec (U64.rem_spec x hk)

/-- Full digit count: 12 for UTCTime, 14 for GeneralizedTime. -/
def fullDigits (utc : Bool) : Nat := if utc then 12 else 14

/-- Gregorian leap year predicate on `Nat`. -/
def isLeapNat (y : Nat) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Days in month `m` of year `y` (`0` outside 1..12). -/
def daysInMonthNat (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapNat y then 29 else 28
  | _ => 0

/-- Pure calendar validity condition checked by `Check::calendar_finish`. -/
def CalOkNat (utc : Bool) (v : Nat) : Prop :=
  let y := v / 10000000000
  let mo := v / 100000000 % 100
  let d := v / 1000000 % 100
  let h := v / 10000 % 100
  let mi := v / 100 % 100
  let se := v % 100
  let fy := if utc then (if 50 ≤ y then y + 1900 else y + 2000) else y
  1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonthNat fy mo ∧ h ≤ 23 ∧ mi ≤ 59 ∧
    (se < 60 ∨ (utc = false ∧ se = 60 ∧ h = 23 ∧ mi = 59 ∧ d = daysInMonthNat fy mo))

instance (utc : Bool) (v : Nat) : Decidable (CalOkNat utc v) := by
  unfold CalOkNat; infer_instance

theorem clock_finish_effect (clock day days : U64) (utc : Bool) :
    asn1.clock_finish clock day days utc 0#u64 false =
      ok (if clock.val / 10000 ≤ 23 ∧ clock.val / 100 % 100 ≤ 59 ∧
          (clock.val % 100 < 60 ∨ (utc = false ∧ clock.val % 100 = 60 ∧
            clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days))
        then .Ok () else .Err .Time) := by
  obtain ⟨h, hh, hhv⟩ := div_u64_ok clock 10000#u64 (by decide)
  obtain ⟨i, hi, hiv⟩ := div_u64_ok clock 100#u64 (by decide)
  obtain ⟨mi, hmi, hmiv⟩ := rem_u64_ok i 100#u64 (by decide)
  obtain ⟨se, hse, hsev⟩ := rem_u64_ok clock 100#u64 (by decide)
  rw [hiv] at hmiv
  change h.val = clock.val / 10000 at hhv
  change mi.val = clock.val / 100 % 100 at hmiv
  change se.val = clock.val % 100 at hsev
  unfold asn1.clock_finish
  simp only [hh, hi, hmi, hse, bind_tc_ok, bind_ok]
  by_cases hgt : h > 23#u64
  · simp only [hgt, ↓reduceIte]
    have : ¬ clock.val / 10000 ≤ 23 := by scalar_tac
    simp [this]
  · simp only [hgt, ↓reduceIte]
    have hle : h.val ≤ 23 := by scalar_tac
    by_cases mgt : mi > 59#u64
    · simp only [mgt, ↓reduceIte]
      have : ¬ clock.val / 100 % 100 ≤ 59 := by scalar_tac
      simp [this]
    · simp only [mgt, ↓reduceIte]
      have mle : mi.val ≤ 59 := by scalar_tac
      by_cases slt : se < 60#u64
      · simp only [slt, ↓reduceIte]
        have : clock.val % 100 < 60 := by scalar_tac
        simp [show clock.val / 10000 ≤ 23 by omega, show clock.val / 100 % 100 ≤ 59 by omega, this]
      · simp only [slt, ↓reduceIte]
        have hse_ge : 60 ≤ se.val := by scalar_tac
        by_cases hbad : utc || (se != 60#u64)
        · simp only [hbad, ↓reduceIte]
          have hno : ¬ (clock.val % 100 < 60 ∨ (utc = false ∧ clock.val % 100 = 60 ∧
              clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days)) := by
            cases utc <;> simp_all [eq_iff_val] <;> scalar_tac
          simp [hno]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hutcF : utc = false := by cases utc <;> simp_all
          have hse60 : se.val = 60 := by
            cases utc <;> simp_all [eq_iff_val]
          obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.mul_spec (x := h) (y := 60#u64) (by scalar_tac))
          obtain ⟨loc, hloc, hlocv⟩ := Library.ok_of_spec (U64.add_spec (x := i1) (y := mi) (by scalar_tac))
          have hge0 : loc ≥ 0#u64 := by scalar_tac
          obtain ⟨u, hu, huv⟩ := Library.ok_of_spec (U64.sub_spec (x := loc) (y := 0#u64) (by scalar_tac))
          simp only [hi1, hloc, hge0, hu, ↓reduceIte, bind_tc_ok, bind_ok]
          have huv_eq : u.val = h.val * 60 + mi.val := by scalar_tac
          have hiff : (u = 1439#u64) ↔ (clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59) := by
            rw [eq_iff_val]
            have : (1439#u64 : U64).val = 1439 := rfl
            omega
          by_cases hu1439 : u = 1439#u64
          · have ⟨h23, m59⟩ := hiff.mp hu1439
            by_cases hdd : day = days
            · have htail : clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days :=
                ⟨h23, m59, hdd⟩
              have hleap : utc = false ∧ clock.val % 100 = 60 ∧
                  clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days :=
                ⟨hutcF, by omega, htail⟩
              have hyes : clock.val / 10000 ≤ 23 ∧ clock.val / 100 % 100 ≤ 59 ∧
                  (clock.val % 100 < 60 ∨ (utc = false ∧ clock.val % 100 = 60 ∧
                    clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days)) :=
                ⟨by omega, by omega, Or.inr hleap⟩
              simp only [hyes, and_self, ↓reduceIte]
              simp only [hu1439, hdd, ↓reduceIte]
            · have hno : ¬ (clock.val / 10000 ≤ 23 ∧ clock.val / 100 % 100 ≤ 59 ∧
                  (clock.val % 100 < 60 ∨ (utc = false ∧ clock.val % 100 = 60 ∧
                    clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days))) := by
                intro hok
                rcases hok.2.2 with hlt60 | hleap
                · omega
                · obtain ⟨_, _, _, hrest⟩ := hleap
                  exact hdd hrest.2
              simp only [hno, ↓reduceIte]
              simp only [hu1439, hdd, ↓reduceIte]
          · have hno : ¬ (clock.val / 10000 ≤ 23 ∧ clock.val / 100 % 100 ≤ 59 ∧
                (clock.val % 100 < 60 ∨ (utc = false ∧ clock.val % 100 = 60 ∧
                  clock.val / 10000 = 23 ∧ clock.val / 100 % 100 = 59 ∧ day = days))) := by
              intro hok
              rcases hok.2.2 with hlt60 | hleap
              · omega
              · obtain ⟨_, _, h23, hrest⟩ := hleap
                exact hu1439 (hiff.mpr ⟨h23, hrest.1⟩)
            simp only [hno, ↓reduceIte]
            simp only [hu1439, ↓reduceIte]

theorem full_year_effect (y : U64) (hy : y.val < 1000000) (utc : Bool) :
    ∃ fy : U64, asn1.full_year y utc = ok fy ∧
      fy.val = (if utc then (if 50 ≤ y.val then y.val + 1900 else y.val + 2000) else y.val) := by
  unfold asn1.full_year
  cases utc
  · exact ⟨y, rfl, rfl⟩
  · by_cases h50 : 50 ≤ y.val
    · have : y ≥ 50#u64 := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.add_spec (x := y) (y := 1900#u64) (by scalar_tac))
      refine ⟨z, by simp [this, hz], by simp [h50, hzv]⟩
    · have : ¬ y ≥ 50#u64 := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.add_spec (x := y) (y := 2000#u64) (by scalar_tac))
      refine ⟨z, by simp [this, hz], by simp [h50, hzv]⟩

theorem leap_year_effect (y : U64) : asn1.leap_year y = ok (isLeapNat y.val) := by
  unfold asn1.leap_year isLeapNat
  simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok, bind_ok]
  by_cases h4 : y.val % 4 = 0 <;> by_cases h100 : y.val % 100 = 0 <;>
    by_cases h400 : y.val % 400 = 0 <;> simp [h4, h100, h400] <;> omega

theorem days_in_month_effect (y m : U64) :
    (1 ≤ m.val ∧ m.val ≤ 12 → ∃ dd : U64, asn1.days_in_month y m = ok (.Ok dd) ∧
      dd.val = daysInMonthNat y.val m.val) ∧
    (¬ (1 ≤ m.val ∧ m.val ≤ 12) → asn1.days_in_month y m = ok (.Err .Time)) := by
  constructor
  · intro hm
    have : m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 ∨ m.val = 6 ∨ m.val = 7 ∨
        m.val = 8 ∨ m.val = 9 ∨ m.val = 10 ∨ m.val = 11 ∨ m.val = 12 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h
    · obtain rfl : m = 1#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 2#u64 := UScalar.eq_of_val_eq h
      unfold asn1.days_in_month
      simp only [leap_year_effect, bind_tc_ok, bind_ok]
      cases hl : isLeapNat y.val <;> exact ⟨_, rfl, by simp [daysInMonthNat, hl]⟩
    · obtain rfl : m = 3#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 4#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 5#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 6#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 7#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 8#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 9#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 10#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 11#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
    · obtain rfl : m = 12#u64 := UScalar.eq_of_val_eq h; exact ⟨_, rfl, rfl⟩
  · intro hm
    unfold asn1.days_in_month
    split <;> first | rfl | exact absurd (hm (by decide)) (by decide)

theorem time_byte_effect (s : asn1.Check) (b : U8) :
    asn1.Check.time_byte s b .Der =
      if 48 ≤ b.val ∧ b.val ≤ 57 then asn1.Check.time_digit s b (decide (s.tag.number = 23#u32))
      else asn1.Check.time_mark s b .Der (decide (s.tag.number = 23#u32)) := by
  unfold asn1.Check.time_byte
  by_cases hd : 48 ≤ b.val ∧ b.val ≤ 57
  · have : ((b >= 48#u8) && (b <= 57#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [this, hd, true_and, ↓reduceIte]
  · have : ((b >= 48#u8) && (b <= 57#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h48 : 48 ≤ b.val
      · right; scalar_tac
      · left; scalar_tac
    simp only [this, hd, Bool.false_eq_true, ↓reduceIte]

/-- Outcome of `Check::date_digit` when another digit fits. -/
structure DateDigitOkOut (s : asn1.Check) (d : U8) (utc : Bool) where
  v : U64
  n : Usize
  vVal : v.val = s.time_value.val * 10 + d.val
  nVal : n.val = s.time_digits.val + 1
  call : asn1.Check.date_digit s d utc =
    ok (.Ok (), { s with time_value := v, time_digits := n })

theorem date_digit_ok_effect (s : asn1.Check) (d : U8) (utc : Bool) (hd : d.val < 10)
    (hn : s.time_digits.val < fullDigits utc) (hv : s.time_value.val < 10 ^ s.time_digits.val) :
    Nonempty (DateDigitOkOut s d utc) := by
  have hfull : (if utc then 12#usize else 14#usize).val = fullDigits utc := by cases utc <;> rfl
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
  have hv14 : s.time_value.val < 10 ^ 14 := by
    have : s.time_digits.val ≤ 14 := by unfold fullDigits at hn; split at hn <;> omega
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
    · rename_i z hz; exact ⟨z, hz, by rw [hadd.2.1, hmv, core.convert.num.FromU64U8.from_val_eq]⟩
    · simp [core.convert.num.FromU64U8.from_val_eq] at hadd; omega
  have hadd2 := Usize.checked_add_bv_spec s.time_digits 1#usize
  obtain ⟨n, hn2, hnv⟩ : ∃ n : Usize, Usize.checked_add s.time_digits 1#usize = some n ∧
      n.val = s.time_digits.val + 1 := by
    split at hadd2
    · rename_i z hz; exact ⟨z, hz, hadd2.2.1⟩
    · have : 4294967295 ≤ Usize.max := by scalar_tac
      simp at hadd2; unfold fullDigits at hn; split at hn <;> omega
  refine ⟨{ v := a, n := n, vVal := hav, nVal := hnv, call := ?_ }⟩
  have hlt : ¬ s.time_digits ≥ (if utc then 12#usize else 14#usize) := by
    cases utc <;> simp [fullDigits] at hn ⊢ <;> scalar_tac
  unfold asn1.Check.date_digit
  cases utc <;> simp_all [lift, core.option.Option.ok_or, Library.result_branch_ok]

theorem date_digit_full_effect (s : asn1.Check) (d : U8) (utc : Bool)
    (hn : fullDigits utc ≤ s.time_digits.val) :
    asn1.Check.date_digit s d utc = ok (.Err .Time, s) := by
  unfold asn1.Check.date_digit
  have : s.time_digits ≥ (if utc then 12#usize else 14#usize) := by
    cases utc <;> simp [fullDigits] at hn ⊢ <;> scalar_tac
  cases utc <;> simp_all

theorem time_digit_phase0_effect (s : asn1.Check) (b : U8) (utc : Bool)
    (hp : s.time_phase = 0#u8) :
    asn1.Check.time_digit s b utc =
      asn1.Check.date_digit s (core.num.U8.saturating_sub b 48#u8) utc := by
  unfold asn1.Check.time_digit
  rw [hp]
  simp only [lift, bind_tc_ok, bind_ok]
  rfl

theorem time_digit_phase1_effect (s : asn1.Check) (b : U8) (utc : Bool)
    (hp : s.time_phase = 1#u8) :
    ∃ n : Usize, n.val = min (s.fraction.val + 1) Usize.max ∧
      asn1.Check.time_digit s b utc = ok (.Ok (), { s with fraction := n }) := by
  refine ⟨core.num.Usize.saturating_add s.fraction 1#usize, ?_, ?_⟩
  · rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Nat.min_comm]; rfl
  unfold asn1.Check.time_digit
  rw [hp]
  simp only [lift, bind_tc_ok, bind_ok]
  rfl

theorem time_digit_phase3_effect (s : asn1.Check) (b : U8) (utc : Bool)
    (hp : s.time_phase = 3#u8) :
    asn1.Check.time_digit s b utc = ok (.Err .Time, s) := by
  unfold asn1.Check.time_digit
  rw [hp]
  simp only [lift, bind_tc_ok, bind_ok]
  rfl

theorem time_mark_der_effect (s : asn1.Check) (b : U8) (utc : Bool) :
    asn1.Check.time_mark s b .Der utc =
      ok (if b.val = 46 ∧ s.time_phase = 0#u8 ∧ utc = false then (.Ok (), { s with time_phase := 1#u8 })
        else if b.val = 90 ∧ (s.time_phase = 0#u8 ∨
            (s.time_phase = 1#u8 ∧ s.fraction.val ≠ 0 ∧ s.last.val ≠ 48))
          then (.Ok (), { s with time_phase := 3#u8 })
        else (.Err .Time, s)) := by
  simp only [asn1.Check.time_mark, asn1.Check.fraction_mark, asn1.Check.zone_mark,
    asn1.Check.offset_mark, bind_tc_ok, bind_ok]
  cases utc <;> split_ifs <;> simp_all [eq_iff_val] <;> scalar_tac

theorem calendar_finish_effect (s : asn1.Check) (utc : Bool) (hd : s.time_digits.val = fullDigits utc)
    (hv : s.time_value.val < 10 ^ 14) :
    asn1.Check.calendar_finish s utc 0#u64 false =
      ok (if CalOkNat utc s.time_value.val then .Ok () else .Err .Time) := by
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
  have hfull : (if utc then 12#usize else 14#usize).val = fullDigits utc := by cases utc <;> rfl
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := if utc then 12#usize else 14#usize)
    (y := core.cmp.impls.OrdUsize.min s.time_digits (if utc then 12#usize else 14#usize))
    (by rw [core.cmp.impls.OrdUsize.min_val]; omega))
  have hi10 : i1.val = 0 := by rw [hi1v.1, core.cmp.impls.OrdUsize.min_val, hfull, hd]; simp
  have hmul := U64.checked_mul_bv_spec s.time_value 1#u64
  obtain ⟨v, hm, hvv⟩ : ∃ v : U64, U64.checked_mul s.time_value 1#u64 = some v ∧
      v.val = s.time_value.val := by
    split at hmul
    · rename_i z hz; exact ⟨z, hz, by simpa using hmul.2.1⟩
    · simp at hmul; omega
  obtain ⟨y, hy, hyv⟩ := div_u64_ok v 10000000000#u64 (by decide)
  obtain ⟨fy, hfy, hfyv⟩ := full_year_effect y (by rw [hyv]; simp; omega) utc
  obtain ⟨i4, hi4, hi4v⟩ := div_u64_ok v 100000000#u64 (by decide)
  obtain ⟨mo, hmo, hmov⟩ := rem_u64_ok i4 100#u64 (by decide)
  obtain ⟨i6, hi6, hi6v⟩ := div_u64_ok v 1000000#u64 (by decide)
  obtain ⟨d, hdd, hdv⟩ := rem_u64_ok i6 100#u64 (by decide)
  obtain ⟨clock, hcl, hclv⟩ := rem_u64_ok v 1000000#u64 (by decide)
  simp at hyv hi4v hmov hi6v hdv hclv
  rw [hi4v] at hmov; rw [hi6v] at hdv; rw [hvv] at hyv hmov hdv hclv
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
  · obtain ⟨dd, hdm, hddv⟩ := (days_in_month_effect fy mo).1 hmon
    rw [hdm]
    simp only [Library.result_branch_ok, bind_tc_ok, bind_ok, clock_finish_effect]
    unfold CalOkNat
    simp only []
    rw [hmov] at hmon
    rw [hfyv', hmov] at hddv
    split_ifs <;> simp_all [eq_iff_val] <;> omega
  · rw [(days_in_month_effect fy mo).2 hmon]
    simp only [Library.result_branch_err, Library.result_residual_same, bind_tc_ok, bind_ok]
    have hn : ¬ CalOkNat utc s.time_value.val := by
      intro h; simp only [CalOkNat] at h; exact hmon (by rw [hmov]; exact ⟨h.1, h.2.1⟩)
    simp [hn]

theorem time_digits_finish_effect (s : asn1.Check) (utc : Bool) (hd : s.time_digits.val ≤ fullDigits utc) :
    asn1.Check.time_digits_finish s .Der utc =
      ok (if s.time_digits.val = fullDigits utc then .Ok () else .Err .Time) := by
  have heq : asn1.Rules.Insts.CoreCmpPartialEqRules.eq asn1.Rules.Der asn1.Rules.Der = ok true :=
    rules_eq_effect .Der .Der
  unfold asn1.Check.time_digits_finish
  cases utc <;> simp only [fullDigits, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok, heq,
      core.num.Usize.is_multiple_of, UScalar.is_multiple_of] at hd ⊢ <;>
    split_ifs <;> simp_all [eq_iff_val] <;> scalar_tac

theorem time_finish_effect (s : asn1.Check) (utc : Bool) (hutc : decide (s.tag.number = 23#u32) = utc)
    (hd : s.time_digits.val ≤ fullDigits utc) (hv : s.time_value.val < 10 ^ 14)
    (hp : s.time_phase = 0#u8 ∨ s.time_phase = 1#u8 ∨ s.time_phase = 3#u8) :
    asn1.Check.time_finish s .Der =
      ok (if s.time_digits.val = fullDigits utc ∧ CalOkNat utc s.time_value.val ∧ s.time_phase = 3#u8
        then .Ok () else .Err .Time) := by
  have hber : asn1.Rules.Insts.CoreCmpPartialEqRules.eq asn1.Rules.Der asn1.Rules.Ber = ok false :=
    rules_eq_effect .Der .Ber
  unfold asn1.Check.time_finish
  rw [hutc, time_digits_finish_effect s utc hd]
  by_cases hfull : s.time_digits.val = fullDigits utc
  · simp only [hfull, ↓reduceIte, bind_tc_ok, bind_ok, Library.result_branch_ok, hber, true_and]
    rcases hp with hp | hp | hp <;> rw [hp]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hne : ¬ (0#u8 = 3#u8) := by decide
      simp only [hne, and_false, ↓reduceIte]
      rfl
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hne : ¬ (1#u8 = 3#u8) := by decide
      simp only [hne, and_false, ↓reduceIte]
      rfl
    · change s.calendar_finish utc 0#u64 false = _
      rw [calendar_finish_effect s utc hfull hv]
      simp only [and_true]
  · simp only [hfull, ↓reduceIte, bind_tc_ok, bind_ok, Library.result_branch_err,
      Library.result_residual_same, false_and]

end Asn1Proofs.Effect

import Http1SendDateLoops
import Http1SendDateCalendar
import Http1BridgeClass

/-! # Bridge: `send::imf_fixdate` against `Http1Spec.Ref.parseImfFixdate`

`send::imf_fixdate` checks a Date value a sender writes (RFC 9110 5.6.7, the
IMF-fixdate of 29 octets, with the calendar and weekday checks). The reference
is `Http1Spec.Ref.parseImfFixdate` (`rfc/http1/Http1Reference/Date.lean`).

The loops are in `Http1SendDateLoops`, the calendar facts in
`Http1SendDateCalendar`. This file bridges the `digits` runs to `dig2` and `dig4`,
the pass check to the reference's octet tests, the leaf to `httpDateValidB`, and
states `imf_fixdate_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes of_spec specByte_eq_iff)
open Http1Bridge (atVal range atVal_lt at_spec part_spec exact_spec is_digit_spec)

set_option autoImplicit false

namespace Http1Rfc.SendDate

open Http1Spec.Ref (dig2 dig4 dayIndex monthIndex httpDateValidB parseImfFixdate dayIndex_iff monthIndex_iff httpDateValidB_iff)
open Http1Spec (dayNames monthNames HttpDate bComma bSP bColon isLeapYear)

/-! ## `digits` against `dig2` and `dig4` -/

theorem digitAt_sp (a : U8) : digitAt a.val = Http1Spec.isDigit (specByte a) := by
  unfold digitAt specByte
  simp [Wire.val_lt a]

theorem digitVal_sp (a : U8) (h : Http1Spec.isDigit (specByte a) = true) :
    48 ≤ a.val ∧ a.val ≤ 57 ∧ Http1Spec.digitVal (specByte a) = a.val - 48 := by
  have hlt := Wire.val_lt a
  have h' : Http1Spec.isDigit (UInt8.ofNat a.val) = true := h
  exact ⟨(isDigit_ofNat a.val hlt h').1, (isDigit_ofNat a.val hlt h').2,
    digitVal_ofNat a.val hlt h'⟩

theorem digits2_eq (l : List U8) (s : Nat) (a b : U8) (ha : atVal l s = a.val)
    (hb : atVal l (s + 1) = b.val) :
    digitsSpec l s 2 0 = dig2 (specByte a) (specByte b) := by
  rw [digitsSpec_succ, digitsSpec_succ, digitsSpec_zero, ha, hb, digitAt_sp, digitAt_sp]
  unfold dig2
  by_cases hda : Http1Spec.isDigit (specByte a) = true
  · by_cases hdb : Http1Spec.isDigit (specByte b) = true
    · obtain ⟨hA1, hA2, hvA⟩ := digitVal_sp a hda
      obtain ⟨hB1, hB2, hvB⟩ := digitVal_sp b hdb
      simp only [hda, hdb, Bool.and_self, ↓reduceIte]
      congr 1
      rw [hvA, hvB]
      unfold digitStep
      omega
    · simp [hda, hdb]
  · simp [hda]

theorem digits4_eq (l : List U8) (s : Nat) (a b c e : U8) (ha : atVal l s = a.val)
    (hb : atVal l (s + 1) = b.val) (hc : atVal l (s + 1 + 1) = c.val)
    (he : atVal l (s + 1 + 1 + 1) = e.val) :
    digitsSpec l s 4 0 = dig4 (specByte a) (specByte b) (specByte c) (specByte e) := by
  rw [digitsSpec_succ, digitsSpec_succ, digitsSpec_succ, digitsSpec_succ, digitsSpec_zero,
    ha, hb, hc, he, digitAt_sp, digitAt_sp, digitAt_sp, digitAt_sp]
  unfold dig4
  by_cases hda : Http1Spec.isDigit (specByte a) = true
  · by_cases hdb : Http1Spec.isDigit (specByte b) = true
    · by_cases hdc : Http1Spec.isDigit (specByte c) = true
      · by_cases hde : Http1Spec.isDigit (specByte e) = true
        · obtain ⟨hA1, hA2, hvA⟩ := digitVal_sp a hda
          obtain ⟨hB1, hB2, hvB⟩ := digitVal_sp b hdb
          obtain ⟨hC1, hC2, hvC⟩ := digitVal_sp c hdc
          obtain ⟨hE1, hE2, hvE⟩ := digitVal_sp e hde
          simp only [hda, hdb, hdc, hde, Bool.and_self, ↓reduceIte]
          congr 1
          rw [hvA, hvB, hvC, hvE]
          unfold digitStep
          omega
        · simp [hde]
      · simp [hdc]
    · simp [hdb]
  · simp [hda]

/-! ## The reference's 29 octets: the pass, and the digit fields -/

theorem sp_const (b : U8) (k : Nat) (hk : k < 256) (c : Http1Spec.Byte) (hc : c = UInt8.ofNat k) :
    (specByte b = c) ↔ b.val = k := by
  subst hc
  unfold specByte
  constructor
  · intro h
    have h2 := congrArg UInt8.toNat h
    have hb := Wire.val_lt b
    simp at h2
    rw [Nat.mod_eq_of_lt hk] at h2
    exact h2
  · intro h
    rw [h]

theorem sp_bComma (b : U8) : (specByte b = bComma) ↔ b.val = 44 :=
  sp_const b 44 (by norm_num) bComma rfl

theorem sp_bSP (b : U8) : (specByte b = bSP) ↔ b.val = 32 :=
  sp_const b 32 (by norm_num) bSP rfl

theorem sp_bColon (b : U8) : (specByte b = bColon) ↔ b.val = 58 :=
  sp_const b 58 (by norm_num) bColon rfl

theorem sp_G (b : U8) : (specByte b = 0x47) ↔ b.val = 71 :=
  sp_const b 71 (by norm_num) 0x47 rfl

theorem sp_M (b : U8) : (specByte b = 0x4D) ↔ b.val = 77 :=
  sp_const b 77 (by norm_num) 0x4D rfl

theorem sp_T (b : U8) : (specByte b = 0x54) ↔ b.val = 84 :=
  sp_const b 84 (by norm_num) 0x54 rfl

/-- The reference parser on the 29 octets, with its pass written as octet values. -/
theorem parse_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
    b21 b22 b23 b24 b25 b26 b27 b28 : U8) :
    parseImfFixdate [specByte b0, specByte b1, specByte b2, specByte b3, specByte b4,
        specByte b5, specByte b6, specByte b7, specByte b8, specByte b9, specByte b10,
        specByte b11, specByte b12, specByte b13, specByte b14, specByte b15, specByte b16,
        specByte b17, specByte b18, specByte b19, specByte b20, specByte b21, specByte b22,
        specByte b23, specByte b24, specByte b25, specByte b26, specByte b27, specByte b28] =
      if b3.val = 44 ∧ b4.val = 32 ∧ b7.val = 32 ∧ b11.val = 32 ∧ b16.val = 32 ∧
          b19.val = 58 ∧ b22.val = 58 ∧ b25.val = 32 ∧ b26.val = 71 ∧ b27.val = 77 ∧
          b28.val = 84 then
        (dayIndex (specByte b0) (specByte b1) (specByte b2)).bind fun weekday =>
        (dig2 (specByte b5) (specByte b6)).bind fun day =>
        (monthIndex (specByte b8) (specByte b9) (specByte b10)).bind fun month =>
        (dig4 (specByte b12) (specByte b13) (specByte b14) (specByte b15)).bind fun year =>
        (dig2 (specByte b17) (specByte b18)).bind fun hour =>
        (dig2 (specByte b20) (specByte b21)).bind fun minute =>
        (dig2 (specByte b23) (specByte b24)).bind fun second =>
          let d : HttpDate := ⟨weekday, day, month, year, hour, minute, second⟩
          if httpDateValidB d then some d else none
      else none := by
  have key : (specByte b3 == bComma && specByte b4 == bSP && specByte b7 == bSP &&
      specByte b11 == bSP && specByte b16 == bSP && specByte b19 == bColon &&
      specByte b22 == bColon && specByte b25 == bSP && specByte b26 == 0x47 &&
      specByte b27 == 0x4D && specByte b28 == 0x54) = true ↔
      (b3.val = 44 ∧ b4.val = 32 ∧ b7.val = 32 ∧ b11.val = 32 ∧ b16.val = 32 ∧
        b19.val = 58 ∧ b22.val = 58 ∧ b25.val = 32 ∧ b26.val = 71 ∧ b27.val = 77 ∧
        b28.val = 84) := by
    simp only [Bool.and_eq_true, beq_iff_eq, sp_bComma, sp_bSP, sp_bColon, sp_G, sp_M, sp_T]
    tauto
  unfold parseImfFixdate
  simp only [key]

/-! ## The leaf: the checks on the fields, the calendar, and the weekday -/

/-- The leaf of `imf_fixdate` on values: `wk` the day-name index (7 when none), `mo`
the month (0 when none), and the day `n`, the year, hour, minute and second. -/
def leafNat (wk mo n yr hr mi se : Nat) : Bool :=
  if mo = 0 ∨ yr < 1900 ∨ n = 0 ∨ 23 < hr ∨ 59 < mi ∨ 60 < se then false
  else if monthDays (isLeapYear yr) mo < n then false
  else decide (wk = (daysBefore yr mo + n - 1) % 7)

theorem leafNat_eq (wk mo n yr hr mi se : Nat) (hmo : mo ≤ 12) (hyr : yr ≤ 9999) :
    leafNat wk mo n yr hr mi se = httpDateValidB ⟨wk, n, mo, yr, hr, mi, se⟩ := by
  rw [Bool.eq_iff_iff, httpDateValidB_iff]
  unfold leafNat HttpDate.Valid
  simp only [daysInMonth_eq]
  by_cases h1 : mo = 0 ∨ yr < 1900 ∨ n = 0 ∨ 23 < hr ∨ 59 < mi ∨ 60 < se
  · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · by_cases h2 : monthDays (isLeapYear yr) mo < n
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, false_iff]
      omega
    · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
      have hw := weekday_eq_days yr mo n (by omega) (by omega) hmo (by omega)
      constructor <;> intro h <;> omega

theorem u32_rem (a b : U32) (h : b.val ≠ 0) :
    ∃ z : U32, a % b = ok z ∧ z.val = a.val % b.val :=
  of_spec (UScalar.rem_spec a h)

theorem u32_div (a b : U32) (h : b.val ≠ 0) :
    ∃ z : U32, a / b = ok z ∧ z.val = a.val / b.val :=
  UScalar.div_spec a h

theorem u32_mul (a b : U32) (h : a.val * b.val ≤ UScalar.max UScalarTy.U32) :
    ∃ z : U32, a * b = ok z ∧ z.val = a.val * b.val :=
  of_spec (UScalar.mul_spec h)

theorem u32_sub (a b : U32) (h : b.val ≤ a.val) :
    ∃ z : U32, a - b = ok z ∧ z.val = a.val - b.val :=
  ⟨(of_spec (UScalar.sub_spec h)).choose, (of_spec (UScalar.sub_spec h)).choose_spec.1,
    (of_spec (UScalar.sub_spec h)).choose_spec.2.1⟩

theorem maxday_gen (ld : Bool) (month : U32) :
    ∃ x : U32, (match month with
      | 2#uscalar => if ld then ok 29#u32 else ok 28#u32
      | 4#uscalar => ok 30#u32
      | 6#uscalar => ok 30#u32
      | 9#uscalar => ok 30#u32
      | 11#uscalar => ok 30#u32
      | _ => ok 31#u32) = ok x ∧ x.val = monthDays ld month.val :=
  monthDaysRes_spec ld month

/-- `loop2`'s leap flag, read from the octets of the year. -/
theorem leap_eq (n1 i6 i7 i8 : U32) (h6 : i6.val = n1.val % 4) (h7 : i7.val = n1.val % 100)
    (h8 : i8.val = n1.val % 400) :
    ((i6 = 0#u32) && ((i7 != 0#u32) || (i8 = 0#u32))) = isLeapYear n1.val := by
  have z : (0#u32 : U32).val = 0 := rfl
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    UScalar.eq_equiv, h6, h7, h8, z, isLeapYear]

theorem eq_iff' (x k : U32) : (x = k) ↔ x.val = k.val := UScalar.eq_equiv x k

theorem lt_iff' (x k : U32) : (x < k) ↔ x.val < k.val := UScalar.lt_equiv x k

/-- The leaf's test of the fields, as the translated `||` chain reads it. -/
theorem cond_iff (month n1 n n2 n3 n4 : U32) :
    (((((month = 0#u32) || (n1 < 1900#u32)) || (n = 0#u32)) ||
      (n2 > 23#u32)) || (n3 > 59#u32)) || (n4 > 60#u32) = true ↔
      (month.val = 0 ∨ n1.val < 1900 ∨ n.val = 0 ∨ 23 < n2.val ∨ 59 < n3.val ∨ 60 < n4.val) := by
  have l23 : (23#u32 : U32).val = 23 := rfl
  have l59 : (59#u32 : U32).val = 59 := rfl
  have l60 : (60#u32 : U32).val = 60 := rfl
  have l1900 : (1900#u32 : U32).val = 1900 := rfl
  have l0 : (0#u32 : U32).val = 0 := rfl
  simp [Bool.or_eq_true, gt_iff_lt, eq_iff', l0, l1900, l23, l59, l60, or_assoc]

theorem monthsBefore_le (leap : Bool) (m : Nat) (hm : m ≤ 12) : monthsBefore leap m ≤ 366 := by
  have key : ∀ k, k ≤ 12 → ∀ l : Bool, monthsBefore l k ≤ 366 := by decide
  exact key m hm leap

/-- The leaf of `imf_fixdate` (the checks after the digit runs, the calendar and the
weekday), as the translated code writes it, is `leafNat`. -/
theorem leaf_rust (wk month n n1 n2 n3 n4 : U32) (h9999 : n1.val ≤ 9999)
    (hmo : month.val ≤ 12) (hn99 : n.val ≤ 99) :
    (if (((((month = 0#u32) || (n1 < 1900#u32)) || (n = 0#u32)) ||
        (n2 > 23#u32)) || (n3 > 59#u32)) || (n4 > 60#u32)
      then ok false
      else do
        let i6 ← n1 % 4#u32
        let i7 ← n1 % 100#u32
        let i8 ← n1 % 400#u32
        let max_day ←
          match month with
          | 2#uscalar =>
            if (i6 = 0#u32) && ((i7 != 0#u32) || (i8 = 0#u32))
            then ok 29#u32
            else ok 28#u32
          | 4#uscalar => ok 30#u32
          | 6#uscalar => ok 30#u32
          | 9#uscalar => ok 30#u32
          | 11#uscalar => ok 30#u32
          | _ => ok 31#u32
        if n > max_day
        then ok false
        else
          let y ← n1 - 1#u32
          let i9 ← 365#u32 * y
          let i10 ← y / 4#u32
          let i11 ← i9 + i10
          let i12 ← y / 100#u32
          let i13 ← i11 - i12
          let i14 ← y / 400#u32
          let days ← i13 + i14
          let days1 ←
            http1.send.imf_fixdate_loop2 month ((i6 = 0#u32) && ((i7
              != 0#u32) || (i8 = 0#u32))) days 1#u32
          let i15 ← days1 + n
          let i16 ← i15 - 1#u32
          let i17 ← i16 % 7#u32
          ok (wk = i17)) = ok (leafNat wk.val month.val n.val n1.val n2.val n3.val n4.val) := by
  split
  · rename_i hc
    have hcN := (cond_iff month n1 n n2 n3 n4).mp hc
    congr 1
    unfold leafNat
    simp only [hcN, ↓reduceIte]
  · rename_i hc
    have hcN : ¬ (month.val = 0 ∨ n1.val < 1900 ∨ n.val = 0 ∨ 23 < n2.val ∨ 59 < n3.val ∨
        60 < n4.val) := fun h => hc ((cond_iff month n1 n n2 n3 n4).mpr h)
    have k1 : (1#u32 : U32).val = 1 := rfl
    have k4 : (4#u32 : U32).val = 4 := rfl
    have k7 : (7#u32 : U32).val = 7 := rfl
    have k100 : (100#u32 : U32).val = 100 := rfl
    have k365 : (365#u32 : U32).val = 365 := rfl
    have k400 : (400#u32 : U32).val = 400 := rfl
    have hmx32 : UScalar.max UScalarTy.U32 = 4294967295 := by scalar_tac
    obtain ⟨i6, hi6, hi6v⟩ := u32_rem n1 4#u32 (by omega)
    rw [k4] at hi6v
    rw [hi6]
    simp only [bind_ok]
    obtain ⟨i7, hi7, hi7v⟩ := u32_rem n1 100#u32 (by omega)
    rw [k100] at hi7v
    rw [hi7]
    simp only [bind_ok]
    obtain ⟨i8, hi8, hi8v⟩ := u32_rem n1 400#u32 (by omega)
    rw [k400] at hi8v
    rw [hi8]
    simp only [bind_ok]
    have hld := leap_eq n1 i6 i7 i8 hi6v hi7v hi8v
    obtain ⟨mx, hmx, hmxv⟩ := maxday_gen ((i6 = 0#u32) && ((i7 != 0#u32) || (i8 = 0#u32))) month
    rw [hmx]
    simp only [bind_ok]
    rw [hld] at hmxv
    rw [hld]
    split
    · rename_i hcmp
      have hm : mx.val < n.val := (UScalar.lt_equiv mx n).mp hcmp
      rw [hmxv] at hm
      congr 1
      unfold leafNat
      simp only [hcN, hm, ↓reduceIte]
    · rename_i hcmp
      have hm : ¬ mx.val < n.val := fun h => hcmp ((UScalar.lt_equiv mx n).mpr h)
      rw [hmxv] at hm
      obtain ⟨y, hy, hyv⟩ := u32_sub n1 1#u32 (by omega)
      rw [k1] at hyv
      rw [hy]
      simp only [bind_ok]
      obtain ⟨i9, hi9, hi9v⟩ := u32_mul 365#u32 y (by rw [k365]; omega)
      rw [k365] at hi9v
      rw [hi9]
      simp only [bind_ok]
      obtain ⟨i10, hi10, hi10v⟩ := u32_div y 4#u32 (by omega)
      rw [k4] at hi10v
      rw [hi10]
      simp only [bind_ok]
      obtain ⟨i11, hi11, hi11v⟩ := u32_add i9 i10 (by omega)
      rw [hi11]
      simp only [bind_ok]
      obtain ⟨i12, hi12, hi12v⟩ := u32_div y 100#u32 (by omega)
      rw [k100] at hi12v
      rw [hi12]
      simp only [bind_ok]
      obtain ⟨i13, hi13, hi13v⟩ := u32_sub i11 i12 (by omega)
      rw [hi13]
      simp only [bind_ok]
      obtain ⟨i14, hi14, hi14v⟩ := u32_div y 400#u32 (by omega)
      rw [k400] at hi14v
      rw [hi14]
      simp only [bind_ok]
      obtain ⟨days, hdays, hdaysv⟩ := u32_add i13 i14 (by omega)
      rw [hdays]
      simp only [bind_ok]
      have hdays_eq : days.val = 365 * (n1.val - 1) + (n1.val - 1) / 4 - (n1.val - 1) / 100 +
          (n1.val - 1) / 400 := by
        rw [hdaysv, hi13v, hi11v, hi12v, hi9v, hi10v, hi14v, hyv]
      obtain ⟨days1, hd1, hd1v⟩ := loop2_spec month (isLeapYear n1.val) (month.val - 1) 1#u32 days
        (by omega) (by omega) (by omega)
      rw [hd1]
      simp only [bind_ok]
      have hdb : days1.val = daysBefore n1.val month.val := by
        rw [hd1v, hdays_eq, k1]
        rfl
      have hdb_le : days1.val ≤ 4000000 := by
        rw [hdb]
        unfold daysBefore
        have := monthsBefore_le (isLeapYear n1.val) month.val hmo
        omega
      obtain ⟨i15, hi15, hi15v⟩ := u32_add days1 n (by omega)
      rw [hi15]
      simp only [bind_ok]
      obtain ⟨i16, hi16, hi16v⟩ := u32_sub i15 1#u32 (by omega)
      rw [k1] at hi16v
      rw [hi16]
      simp only [bind_ok]
      obtain ⟨i17, hi17, hi17v⟩ := u32_rem i16 7#u32 (by omega)
      rw [k7] at hi17v
      rw [hi17]
      simp only [bind_ok]
      congr 1
      unfold leafNat
      simp only [hcN, hm, ↓reduceIte]
      rw [decide_eq_decide, eq_iff', hi17v, hi16v, hi15v, hdb]

theorem monthIndex_le (a b c : U8) : (monthIndex (specByte a) (specByte b) (specByte c)).getD 0 ≤ 12 := by
  cases h : monthIndex (specByte a) (specByte b) (specByte c) with
  | none => simp
  | some m =>
    have := ((monthIndex_iff _ _ _ _).mp h).2.1
    simp only [Option.getD_some]
    exact this

def sl2 : Slice U8 := Array.to_slice (Array.make 2#usize [44#u8, 32#u8])

def sl4 : Slice U8 := Array.to_slice (Array.make 4#usize [32#u8, 71#u8, 77#u8, 84#u8])

theorem sl2_lift : lift (Array.to_slice (Array.make 2#usize [44#u8, 32#u8])) = ok sl2 := rfl

theorem sl2_val : sl2.val = [44#u8, 32#u8] := rfl

theorem sl4_lift : lift (Array.to_slice (Array.make 4#usize [32#u8, 71#u8, 77#u8, 84#u8])) = ok sl4 := rfl

theorem sl4_val : sl4.val = [32#u8, 71#u8, 77#u8, 84#u8] := rfl

/-- The valid weekday index is below 7, so a date with 7 as its weekday is not valid. -/
theorem valid_wd7 (day mo yr hr mi se : Nat) : httpDateValidB ⟨7, day, mo, yr, hr, mi, se⟩ = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [httpDateValidB_iff] at h
  have hw : 7 = Http1Spec.weekdayOf yr mo day := h.2.2.2.2.2.2.2.2.2
  have := Http1Spec.Ref.weekdayOf_le yr mo day
  omega

theorem imf29 (bytes : Slice U8) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : U8)
    (b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : U8)
    (b20 b21 b22 b23 b24 b25 b26 b27 b28 : U8)
    (hb : bytes.val = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28]) :
    http1.send.imf_fixdate bytes = ok (parseImfFixdate [specByte b0, specByte b1, specByte b2, specByte b3, specByte b4, specByte b5, specByte b6, specByte b7, specByte b8, specByte b9, specByte b10, specByte b11, specByte b12, specByte b13, specByte b14, specByte b15, specByte b16, specByte b17, specByte b18, specByte b19, specByte b20, specByte b21, specByte b22, specByte b23, specByte b24, specByte b25, specByte b26, specByte b27, specByte b28]).isSome := by
  rw [parse_eq]
  unfold http1.send.imf_fixdate
  have hlen : Slice.len bytes = 29#usize := UScalar.eq_of_val_eq (by
    rw [Slice.len_val]
    show bytes.val.length = 29
    rw [hb]
    rfl)
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨s, hs, hsv⟩ := part_spec bytes 3#usize 5#usize
  rw [hs]
  simp only [bind_ok]
  rw [sl2_lift]
  simp only [bind_ok]
  rw [exact_spec]
  simp only [bind_ok]
  obtain ⟨a1, ha1, ha1v⟩ := at_spec bytes 7#usize
  rw [ha1]
  simp only [bind_ok]
  obtain ⟨a2, ha2, ha2v⟩ := at_spec bytes 11#usize
  rw [ha2]
  simp only [bind_ok]
  obtain ⟨a3, ha3, ha3v⟩ := at_spec bytes 16#usize
  rw [ha3]
  simp only [bind_ok]
  obtain ⟨a4, ha4, ha4v⟩ := at_spec bytes 19#usize
  rw [ha4]
  simp only [bind_ok]
  obtain ⟨a5, ha5, ha5v⟩ := at_spec bytes 22#usize
  rw [ha5]
  simp only [bind_ok]
  obtain ⟨s2, hs2, hs2v⟩ := part_spec bytes 25#usize 29#usize
  rw [hs2]
  simp only [bind_ok]
  rw [sl4_lift]
  simp only [bind_ok]
  rw [exact_spec]
  simp only [bind_ok]
  have hsN : s.val = [b3, b4] := by rw [hsv, hb]; rfl
  have hs2N : s2.val = [b25, b26, b27, b28] := by rw [hs2v, hb]; rfl
  have ha1N : a1.val = b7.val := by rw [ha1v, hb]; rfl
  have ha2N : a2.val = b11.val := by rw [ha2v, hb]; rfl
  have ha3N : a3.val = b16.val := by rw [ha3v, hb]; rfl
  have ha4N : a4.val = b19.val := by rw [ha4v, hb]; rfl
  have ha5N : a5.val = b22.val := by rw [ha5v, hb]; rfl
  rw [hsN, hs2N, sl2_val, sl4_val]
  by_cases hP : b3.val = 44 ∧ b4.val = 32 ∧ b7.val = 32 ∧ b11.val = 32 ∧ b16.val = 32 ∧
      b19.val = 58 ∧ b22.val = 58 ∧ b25.val = 32 ∧ b26.val = 71 ∧ b27.val = 77 ∧ b28.val = 84
  obtain ⟨p3, p4, p7, p11, p16, p19, p22, p25, p26, p27, p28⟩ := hP
  have e3 : b3 = 44#u8 := UScalar.eq_of_val_eq p3
  have e4 : b4 = 32#u8 := UScalar.eq_of_val_eq p4
  have e25 : b25 = 32#u8 := UScalar.eq_of_val_eq p25
  have e26 : b26 = 71#u8 := UScalar.eq_of_val_eq p26
  have e27 : b27 = 77#u8 := UScalar.eq_of_val_eq p27
  have e28 : b28 = 84#u8 := UScalar.eq_of_val_eq p28
  have f1 : a1 = 32#u16 := UScalar.eq_of_val_eq (by rw [ha1N, p7]; rfl)
  have f2 : a2 = 32#u16 := UScalar.eq_of_val_eq (by rw [ha2N, p11]; rfl)
  have f3 : a3 = 32#u16 := UScalar.eq_of_val_eq (by rw [ha3N, p16]; rfl)
  have f4 : a4 = 58#u16 := UScalar.eq_of_val_eq (by rw [ha4N, p19]; rfl)
  have f5 : a5 = 58#u16 := UScalar.eq_of_val_eq (by rw [ha5N, p22]; rfl)
  simp only [p3, p4, p7, p11, p16, p19, p22, p25, p26, p27, p28, true_and, ↓reduceIte]
  rw [e3, e4, e25, e26, e27, e28, f1, f2, f3, f4, f5]
  split
  · rename_i h
    exact absurd h (by decide)
  · rename_i h
    obtain ⟨wk, hwk, hwkv⟩ := loop0_spec bytes (7 - (0#usize).val) 0#usize 7#u32 rfl (by decide)
    rw [hwk]
    simp only [bind_ok]
    have hwkN : wk.val = (dayIndex (specByte b0) (specByte b1) (specByte b2)).getD 7 := by
      rw [hwkv, hb]
      exact wkFold_eq b0 b1 b2
    obtain ⟨mo, hmo, hmov⟩ := loop1_spec bytes (12 - (0#usize).val) 0#usize 0#u32 rfl (by decide)
    rw [hmo]
    simp only [bind_ok]
    have hmoN : mo.val = (monthIndex (specByte b8) (specByte b9) (specByte b10)).getD 0 := by
      rw [hmov, hb]
      exact moFold_eq b8 b9 b10
    have hmo12 : mo.val ≤ 12 := by
      rw [hmoN]
      exact monthIndex_le b8 b9 b10
    obtain ⟨oD, hoD, hoDv⟩ := digits_spec bytes 5#usize 2#usize (by scalar_tac)
    rw [hoD]
    simp only [bind_ok]
    have hDD : oD.map (fun x : U32 => x.val) = dig2 (specByte b5) (specByte b6) := by
      rw [hoDv]
      exact digits2_eq bytes.val 5 b5 b6 (by rw [hb]; rfl) (by rw [hb]; rfl)
    cases oD with
    | none =>
      simp only [Option.map_none] at hDD
      rw [← hDD]
      simp
    | some vD =>
      simp only [Option.map_some] at hDD
      rw [← hDD]
      dsimp only
      obtain ⟨oY, hoY, hoYv⟩ := digits_spec bytes 12#usize 4#usize (by scalar_tac)
      rw [hoY]
      simp only [bind_ok]
      have hDY : oY.map (fun x : U32 => x.val) = dig4 (specByte b12) (specByte b13) (specByte b14) (specByte b15) := by
        rw [hoYv]
        exact digits4_eq bytes.val 12 b12 b13 b14 b15 (by rw [hb]; rfl) (by rw [hb]; rfl) (by rw [hb]; rfl) (by rw [hb]; rfl)
      cases oY with
      | none =>
        simp only [Option.map_none] at hDY
        rw [← hDY]
        simp
      | some vY =>
        simp only [Option.map_some] at hDY
        rw [← hDY]
        dsimp only
        obtain ⟨oH, hoH, hoHv⟩ := digits_spec bytes 17#usize 2#usize (by scalar_tac)
        rw [hoH]
        simp only [bind_ok]
        have hDH : oH.map (fun x : U32 => x.val) = dig2 (specByte b17) (specByte b18) := by
          rw [hoHv]
          exact digits2_eq bytes.val 17 b17 b18 (by rw [hb]; rfl) (by rw [hb]; rfl)
        cases oH with
        | none =>
          simp only [Option.map_none] at hDH
          rw [← hDH]
          simp
        | some vH =>
          simp only [Option.map_some] at hDH
          rw [← hDH]
          dsimp only
          obtain ⟨oMI, hoMI, hoMIv⟩ := digits_spec bytes 20#usize 2#usize (by scalar_tac)
          rw [hoMI]
          simp only [bind_ok]
          have hDMI : oMI.map (fun x : U32 => x.val) = dig2 (specByte b20) (specByte b21) := by
            rw [hoMIv]
            exact digits2_eq bytes.val 20 b20 b21 (by rw [hb]; rfl) (by rw [hb]; rfl)
          cases oMI with
          | none =>
            simp only [Option.map_none] at hDMI
            rw [← hDMI]
            simp
          | some vMI =>
            simp only [Option.map_some] at hDMI
            rw [← hDMI]
            dsimp only
            obtain ⟨oSE, hoSE, hoSEv⟩ := digits_spec bytes 23#usize 2#usize (by scalar_tac)
            rw [hoSE]
            simp only [bind_ok]
            have hDSE : oSE.map (fun x : U32 => x.val) = dig2 (specByte b23) (specByte b24) := by
              rw [hoSEv]
              exact digits2_eq bytes.val 23 b23 b24 (by rw [hb]; rfl) (by rw [hb]; rfl)
            cases oSE with
            | none =>
              simp only [Option.map_none] at hDSE
              rw [← hDSE]
              simp
            | some vSE =>
              simp only [Option.map_some] at hDSE
              rw [← hDSE]
              dsimp only
              have hyr : vY.val ≤ 9999 := ((Http1Spec.Ref.dig4_iff _ _ _ _ _).mp hDY.symm).1
              have hn99 : vD.val ≤ 99 := ((Http1Spec.Ref.dig2_iff _ _ _).mp hDD.symm).1
              erw [leaf_rust wk mo vD vY vH vMI vSE hyr hmo12 hn99]
              congr 1
              simp only [Option.bind]
              rcases hW : (dayIndex (specByte b0) (specByte b1) (specByte b2)) with _ | wd
              · have hw7 : wk.val = 7 := by simp [hwkN, hW]
                rw [leafNat_eq _ _ _ _ _ _ _ hmo12 hyr, hw7, valid_wd7]
                simp
              · rcases hM : (monthIndex (specByte b8) (specByte b9) (specByte b10)) with _ | mo'
                · have hm0 : mo.val = 0 := by simp [hmoN, hM]
                  simp [leafNat, hm0]
                · have hwN : wk.val = wd := by simp [hwkN, hW]
                  have hmN : mo.val = mo' := by simp [hmoN, hM]
                  rw [leafNat_eq _ _ _ _ _ _ _ hmo12 hyr, hwN, hmN]
                  dsimp only
                  split_ifs with hv
                  · simp [hv]
                  · simp only [Bool.not_eq_true] at hv
                    simp [hv]

  · simp only [hP, ↓reduceIte, Option.isSome_none]
    split
    · rfl
    · rename_i h
      exfalso
      apply hP
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_contra hne
        apply h
        have h' : b3 ≠ 44#u8 := fun e => hne (by rw [e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : b4 ≠ 32#u8 := fun e => hne (by rw [e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : a1 ≠ 32#u16 := fun e => hne (by rw [← ha1N, e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : a2 ≠ 32#u16 := fun e => hne (by rw [← ha2N, e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : a3 ≠ 32#u16 := fun e => hne (by rw [← ha3N, e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : a4 ≠ 58#u16 := fun e => hne (by rw [← ha4N, e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : a5 ≠ 58#u16 := fun e => hne (by rw [← ha5N, e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : b25 ≠ 32#u8 := fun e => hne (by rw [e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : b26 ≠ 71#u8 := fun e => hne (by rw [e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : b27 ≠ 77#u8 := fun e => hne (by rw [e]; rfl)
        simp [h']
      · by_contra hne
        apply h
        have h' : b28 ≠ 84#u8 := fun e => hne (by rw [e]; rfl)
        simp [h']


theorem list29 {α : Type} (xs : List α) (h : xs.length = 29) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 : α, xs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28] := by
  rcases xs with _ | ⟨b0, xs⟩
  · simp at h
  rcases xs with _ | ⟨b1, xs⟩
  · simp at h
  rcases xs with _ | ⟨b2, xs⟩
  · simp at h
  rcases xs with _ | ⟨b3, xs⟩
  · simp at h
  rcases xs with _ | ⟨b4, xs⟩
  · simp at h
  rcases xs with _ | ⟨b5, xs⟩
  · simp at h
  rcases xs with _ | ⟨b6, xs⟩
  · simp at h
  rcases xs with _ | ⟨b7, xs⟩
  · simp at h
  rcases xs with _ | ⟨b8, xs⟩
  · simp at h
  rcases xs with _ | ⟨b9, xs⟩
  · simp at h
  rcases xs with _ | ⟨b10, xs⟩
  · simp at h
  rcases xs with _ | ⟨b11, xs⟩
  · simp at h
  rcases xs with _ | ⟨b12, xs⟩
  · simp at h
  rcases xs with _ | ⟨b13, xs⟩
  · simp at h
  rcases xs with _ | ⟨b14, xs⟩
  · simp at h
  rcases xs with _ | ⟨b15, xs⟩
  · simp at h
  rcases xs with _ | ⟨b16, xs⟩
  · simp at h
  rcases xs with _ | ⟨b17, xs⟩
  · simp at h
  rcases xs with _ | ⟨b18, xs⟩
  · simp at h
  rcases xs with _ | ⟨b19, xs⟩
  · simp at h
  rcases xs with _ | ⟨b20, xs⟩
  · simp at h
  rcases xs with _ | ⟨b21, xs⟩
  · simp at h
  rcases xs with _ | ⟨b22, xs⟩
  · simp at h
  rcases xs with _ | ⟨b23, xs⟩
  · simp at h
  rcases xs with _ | ⟨b24, xs⟩
  · simp at h
  rcases xs with _ | ⟨b25, xs⟩
  · simp at h
  rcases xs with _ | ⟨b26, xs⟩
  · simp at h
  rcases xs with _ | ⟨b27, xs⟩
  · simp at h
  rcases xs with _ | ⟨b28, xs⟩
  · simp at h
  rcases xs with _ | ⟨b29, xs⟩
  · exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, rfl⟩
  · simp at h

theorem parse_ne29 (L : Http1Spec.Bytes) (h : L.length ≠ 29) : parseImfFixdate L = none := by
  unfold parseImfFixdate
  split <;> simp_all

/-- `send::imf_fixdate` checks the octets of a sender's Date value exactly when the
reference parser `Http1Spec.Ref.parseImfFixdate` (RFC 9110 5.6.7, with the calendar and
weekday checks of RFC 5322 3.3) parses them as an IMF-fixdate. -/
theorem imf_fixdate_spec (bytes : Slice U8) :
    http1.send.imf_fixdate bytes = ok (parseImfFixdate (Http1Bridge.sb bytes)).isSome := by
  by_cases hl : bytes.val.length = 29
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, hb⟩ := list29 bytes.val hl
    have hsb : Http1Bridge.sb bytes = [specByte b0, specByte b1, specByte b2, specByte b3,
        specByte b4, specByte b5, specByte b6, specByte b7, specByte b8, specByte b9,
        specByte b10, specByte b11, specByte b12, specByte b13, specByte b14, specByte b15,
        specByte b16, specByte b17, specByte b18, specByte b19, specByte b20, specByte b21,
        specByte b22, specByte b23, specByte b24, specByte b25, specByte b26, specByte b27,
        specByte b28] := by
      unfold Http1Bridge.sb
      rw [hb]
      rfl
    rw [hsb]
    exact imf29 bytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
      b20 b21 b22 b23 b24 b25 b26 b27 b28 hb
  · have hsb : (Http1Bridge.sb bytes).length ≠ 29 := by
      unfold Http1Bridge.sb specBytes
      rw [List.length_map]
      exact hl
    have hne : (Slice.len bytes != 29#usize) = true := by
      rw [bne_iff_ne, ne_eq]
      intro e
      apply hl
      have := congrArg UScalar.val e
      rw [Slice.len_val] at this
      exact this
    unfold http1.send.imf_fixdate
    simp only [hne, ↓reduceIte]
    rw [parse_ne29 _ hsb]
    rfl

end Http1Rfc.SendDate

#print axioms Http1Rfc.SendDate.wkName_spec
#print axioms Http1Rfc.SendDate.moName_spec
#print axioms Http1Rfc.SendDate.digits_loop_spec
#print axioms Http1Rfc.SendDate.digits_spec
#print axioms Http1Rfc.SendDate.loop0_spec
#print axioms Http1Rfc.SendDate.loop1_spec
#print axioms Http1Rfc.SendDate.monthDaysRes_spec
#print axioms Http1Rfc.SendDate.loop2_spec
#print axioms Http1Rfc.SendDate.imf_fixdate_spec

import Http1Reference.Version

/-!
# HTTP-date: IMF-fixdate (RFC 9110 5.6.7)

IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT, the one format a
sender generates: 29 octets, every field at a fixed offset. The parser reads
them in one pass and keeps only a semantically valid date-time (RFC 5322 3.3).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## 2DIGIT and 4DIGIT -/

/-- 2DIGIT: its value. -/
def dig2 (a b : Byte) : Option Nat :=
  if isDigit a && isDigit b then some (digitVal a * 10 + digitVal b) else none

theorem dig2_iff (a b : Byte) (n : Nat) : dig2 a b = some n ↔ n ≤ 99 ∧ d2 n = [a, b] := by
  unfold dig2 d2
  constructor
  · intro h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      obtain ⟨a1, a2⟩ := digit_dec hd.1
      obtain ⟨b1, b2⟩ := digit_dec hd.2
      cases h
      refine ⟨by omega, ?_⟩
      have e1 : (digitVal a * 10 + digitVal b) / 10 % 10 = digitVal a := by omega
      have e2 : (digitVal a * 10 + digitVal b) % 10 = digitVal b := by omega
      rw [e1, e2, a2, b2]
    · cases h
  · rintro ⟨hn, h⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := digit_enc (d := n / 10 % 10) (Nat.mod_lt _ (by decide))
    obtain ⟨b1, b2⟩ := digit_enc (d := n % 10) (Nat.mod_lt _ (by decide))
    simp only [a1, b1, a2, b2, Bool.and_self, ite_true, Option.some.injEq]
    omega

/-- 4DIGIT: its value. -/
def dig4 (a b c e : Byte) : Option Nat :=
  if isDigit a && isDigit b && isDigit c && isDigit e then
    some (digitVal a * 1000 + digitVal b * 100 + digitVal c * 10 + digitVal e)
  else none

theorem dig4_iff (a b c e : Byte) (n : Nat) :
    dig4 a b c e = some n ↔ n ≤ 9999 ∧ d4 n = [a, b, c, e] := by
  unfold dig4 d4
  constructor
  · intro h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      obtain ⟨a1, a2⟩ := digit_dec hd.1.1.1
      obtain ⟨b1, b2⟩ := digit_dec hd.1.1.2
      obtain ⟨c1, c2⟩ := digit_dec hd.1.2
      obtain ⟨e1, e2⟩ := digit_dec hd.2
      cases h
      refine ⟨by omega, ?_⟩
      have q1 : (digitVal a * 1000 + digitVal b * 100 + digitVal c * 10 + digitVal e) / 1000 % 10
          = digitVal a := by omega
      have q2 : (digitVal a * 1000 + digitVal b * 100 + digitVal c * 10 + digitVal e) / 100 % 10
          = digitVal b := by omega
      have q3 : (digitVal a * 1000 + digitVal b * 100 + digitVal c * 10 + digitVal e) / 10 % 10
          = digitVal c := by omega
      have q4 : (digitVal a * 1000 + digitVal b * 100 + digitVal c * 10 + digitVal e) % 10
          = digitVal e := by omega
      rw [q1, q2, q3, q4, a2, b2, c2, e2]
    · cases h
  · rintro ⟨hn, h⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := digit_enc (d := n / 1000 % 10) (Nat.mod_lt _ (by decide))
    obtain ⟨b1, b2⟩ := digit_enc (d := n / 100 % 10) (Nat.mod_lt _ (by decide))
    obtain ⟨c1, c2⟩ := digit_enc (d := n / 10 % 10) (Nat.mod_lt _ (by decide))
    obtain ⟨e1, e2⟩ := digit_enc (d := n % 10) (Nat.mod_lt _ (by decide))
    simp only [a1, b1, c1, e1, a2, b2, c2, e2, Bool.and_self, ite_true, Option.some.injEq]
    omega

/-! ## day-name and month -/

/-- day-name (case-sensitive): 0 = Monday ... 6 = Sunday. -/
def dayIndex : Byte → Byte → Byte → Option Nat
  | 0x4D, 0x6F, 0x6E => some 0
  | 0x54, 0x75, 0x65 => some 1
  | 0x57, 0x65, 0x64 => some 2
  | 0x54, 0x68, 0x75 => some 3
  | 0x46, 0x72, 0x69 => some 4
  | 0x53, 0x61, 0x74 => some 5
  | 0x53, 0x75, 0x6E => some 6
  | _, _, _ => none

theorem dayIndex_iff (a b c : Byte) (i : Nat) :
    dayIndex a b c = some i ↔ i ≤ 6 ∧ dayNames.getD i [] = [a, b, c] := by
  constructor
  · intro h
    unfold dayIndex at h
    split at h <;> cases h <;> exact ⟨by decide, rfl⟩
  · rintro ⟨hi, h⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      e | e | e | e | e | e | e <;> subst e <;>
    · replace h : [_, _, _] = [a, b, c] := h
      simp only [List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl

/-- month (case-sensitive): 1 = January ... 12 = December. -/
def monthIndex : Byte → Byte → Byte → Option Nat
  | 0x4A, 0x61, 0x6E => some 1
  | 0x46, 0x65, 0x62 => some 2
  | 0x4D, 0x61, 0x72 => some 3
  | 0x41, 0x70, 0x72 => some 4
  | 0x4D, 0x61, 0x79 => some 5
  | 0x4A, 0x75, 0x6E => some 6
  | 0x4A, 0x75, 0x6C => some 7
  | 0x41, 0x75, 0x67 => some 8
  | 0x53, 0x65, 0x70 => some 9
  | 0x4F, 0x63, 0x74 => some 10
  | 0x4E, 0x6F, 0x76 => some 11
  | 0x44, 0x65, 0x63 => some 12
  | _, _, _ => none

theorem monthIndex_iff (a b c : Byte) (m : Nat) :
    monthIndex a b c = some m ↔ 1 ≤ m ∧ m ≤ 12 ∧ monthNames.getD (m - 1) [] = [a, b, c] := by
  constructor
  · intro h
    unfold monthIndex at h
    split at h <;> cases h <;> exact ⟨by decide, by decide, rfl⟩
  · rintro ⟨h1, h12, h⟩
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12) with
      e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
    · replace h : [_, _, _] = [a, b, c] := h
      simp only [List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl

/-! ## Semantic validity (RFC 5322 3.3) -/

/-- `HttpDate.Valid` is decidable. -/
def httpDateValidB (d : HttpDate) : Bool :=
  decide (1 ≤ d.month) && decide (d.month ≤ 12) && decide (1 ≤ d.day) &&
    decide (d.day ≤ daysInMonth d.year d.month) && decide (1900 ≤ d.year) &&
    decide (d.year ≤ 9999) && decide (d.hour ≤ 23) && decide (d.minute ≤ 59) &&
    decide (d.second ≤ 60) && d.weekday == weekdayOf d.year d.month d.day

theorem httpDateValidB_iff (d : HttpDate) : httpDateValidB d = true ↔ d.Valid := by
  simp only [httpDateValidB, HttpDate.Valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc]

theorem daysInMonth_le (y m : Nat) : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split
  · split <;> decide
  all_goals decide

theorem weekdayOf_le (y m d : Nat) : weekdayOf y m d ≤ 6 := by
  unfold weekdayOf
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

/-! ## IMF-fixdate -/

/-- IMF-fixdate (RFC 9110 5.6.7), read in one pass over its 29 octets: day-name "," SP
2DIGIT SP month SP 4DIGIT SP 2DIGIT ":" 2DIGIT ":" 2DIGIT SP "GMT", and semantically
valid (RFC 5322 3.3). -/
def parseImfFixdate : Bytes → Option HttpDate
  | [w0, w1, w2, k0, k1, d0, d1, k2, m0, m1, m2, k3, y0, y1, y2, y3, k4, h0, h1, k5, i0, i1,
      k6, s0, s1, k7, g0, g1, g2] =>
    if k0 == bComma && k1 == bSP && k2 == bSP && k3 == bSP && k4 == bSP && k5 == bColon &&
        k6 == bColon && k7 == bSP && g0 == 0x47 && g1 == 0x4D && g2 == 0x54 then
      (dayIndex w0 w1 w2).bind fun weekday =>
      (dig2 d0 d1).bind fun day =>
      (monthIndex m0 m1 m2).bind fun month =>
      (dig4 y0 y1 y2 y3).bind fun year =>
      (dig2 h0 h1).bind fun hour =>
      (dig2 i0 i1).bind fun minute =>
      (dig2 s0 s1).bind fun second =>
        let d : HttpDate := ⟨weekday, day, month, year, hour, minute, second⟩
        if httpDateValidB d then some d else none
    else none
  | _ => none

theorem gmt_octets : str " GMT" = [bSP, 0x47, 0x4D, 0x54] := by rfl

theorem parseImfFixdate_iff (raw : Bytes) (d : HttpDate) :
    parseImfFixdate raw = some d ↔ ImfFixdate raw d := by
  unfold ImfFixdate
  constructor
  · intro h
    unfold parseImfFixdate at h
    split at h
    · split at h
      · rename_i hk
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hk
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨wd, hwd, day, hday, mo, hmo, yr, hyr, hh, hhh, mi, hmi, ss, hss, h⟩ := h
        split at h
        · rename_i hvalid
          cases h
          refine ⟨(httpDateValidB_iff _).mp hvalid, ?_⟩
          simp only [HttpDate.renderImf, HttpDate.monthName, HttpDate.renderTime,
            ((dayIndex_iff _ _ _ _).mp hwd).2, ((dig2_iff _ _ _).mp hday).2,
            ((monthIndex_iff _ _ _ _).mp hmo).2.2, ((dig4_iff _ _ _ _ _).mp hyr).2,
            ((dig2_iff _ _ _).mp hhh).2, ((dig2_iff _ _ _).mp hmi).2,
            ((dig2_iff _ _ _).mp hss).2, gmt_octets, List.cons_append, List.nil_append]
        · cases h
      · cases h
    · cases h
  · rintro ⟨hv, rfl⟩
    have hvB := (httpDateValidB_iff d).mpr hv
    obtain ⟨hm1, hm12, hd1, hdm, hy1, hy2, hh, hmi, hs, hw⟩ := hv
    have hdm' := daysInMonth_le d.year d.month
    have hw' : d.weekday ≤ 6 := hw ▸ weekdayOf_le _ _ _
    obtain ⟨weekday, day, month, year, hour, minute, second⟩ := d
    simp only at hm1 hm12 hd1 hdm hy1 hy2 hh hmi hs hw' hdm' hvB
    obtain ⟨w0, w1, w2, hwn⟩ : ∃ a b c, dayNames.getD weekday [] = [a, b, c] := by
      rcases (by omega : weekday = 0 ∨ weekday = 1 ∨ weekday = 2 ∨ weekday = 3 ∨ weekday = 4 ∨
        weekday = 5 ∨ weekday = 6) with e | e | e | e | e | e | e <;> subst e <;>
      exact ⟨_, _, _, rfl⟩
    obtain ⟨m0, m1, m2, hmn⟩ : ∃ a b c, monthNames.getD (month - 1) [] = [a, b, c] := by
      rcases (by omega : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨
        month = 6 ∨ month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨
        month = 12) with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
      exact ⟨_, _, _, rfl⟩
    obtain ⟨d0, d1, hdn⟩ : ∃ a b, d2 day = [a, b] := ⟨_, _, rfl⟩
    obtain ⟨y0, y1, y2, y3, hyn⟩ : ∃ a b c e, d4 year = [a, b, c, e] := ⟨_, _, _, _, rfl⟩
    obtain ⟨h0, h1, hhn⟩ : ∃ a b, d2 hour = [a, b] := ⟨_, _, rfl⟩
    obtain ⟨i0, i1, hin⟩ : ∃ a b, d2 minute = [a, b] := ⟨_, _, rfl⟩
    obtain ⟨s0, s1, hsn⟩ : ∃ a b, d2 second = [a, b] := ⟨_, _, rfl⟩
    have e1 := (dayIndex_iff _ _ _ _).mpr ⟨hw', hwn⟩
    have e2 := (dig2_iff _ _ _).mpr ⟨(by omega : day ≤ 99), hdn⟩
    have e3 := (monthIndex_iff _ _ _ _).mpr ⟨hm1, hm12, hmn⟩
    have e4 := (dig4_iff _ _ _ _ _).mpr ⟨hy2, hyn⟩
    have e5 := (dig2_iff _ _ _).mpr ⟨(by omega : hour ≤ 99), hhn⟩
    have e6 := (dig2_iff _ _ _).mpr ⟨(by omega : minute ≤ 99), hin⟩
    have e7 := (dig2_iff _ _ _).mpr ⟨(by omega : second ≤ 99), hsn⟩
    simp only [HttpDate.renderImf, HttpDate.monthName, HttpDate.renderTime, hwn, hmn, hdn, hyn,
      hhn, hin, hsn, gmt_octets, List.cons_append, List.nil_append, parseImfFixdate,
      beq_self_eq_true, Bool.and_self, ite_true, e1, e2, e3, e4, e5, e6, e7, Option.bind_some,
      hvB]

/-! ## Checks -/

/-- RFC 9110 5.6.7. -/
example : parseImfFixdate (str "Sun, 06 Nov 1994 08:49:37 GMT") =
    some ⟨6, 6, 11, 1994, 8, 49, 37⟩ := by rfl
/-- RFC 9110 6.6.1. -/
example : parseImfFixdate (str "Tue, 15 Nov 1994 08:12:31 GMT") =
    some ⟨1, 15, 11, 1994, 8, 12, 31⟩ := by rfl
/-- The wrong weekday. -/
example : parseImfFixdate (str "Mon, 06 Nov 1994 08:49:37 GMT") = none := by rfl
/-- No such day. -/
example : parseImfFixdate (str "Sun, 30 Feb 1994 08:49:37 GMT") = none := by rfl
/-- The day is 2DIGIT. -/
example : parseImfFixdate (str "Sun, 6 Nov 1994 08:49:37 GMT") = none := by rfl
/-- day-name is case-sensitive. -/
example : parseImfFixdate (str "sun, 06 Nov 1994 08:49:37 GMT") = none := by rfl
/-- The rfc850-date of the same instant is not an IMF-fixdate. -/
example : parseImfFixdate (str "Sunday, 06-Nov-94 08:49:37 GMT") = none := by rfl
/-- The asctime-date of the same instant is not an IMF-fixdate. -/
example : parseImfFixdate (str "Sun Nov  6 08:49:37 1994") = none := by rfl

end Http1Spec.Ref

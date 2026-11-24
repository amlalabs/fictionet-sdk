import Http1Reference.Date

/-! # The calendar `send::imf_fixdate` counts with

`send::imf_fixdate` takes the weekday of a date as the number of days from
1 January of year 1 (a Monday), modulo 7. `Http1Spec.weekdayOf` is Zeller's
congruence. Both repeat every 400 years (146097 days is 7 * 20871, and
Zeller's `k`, `j` move by 21 when the year moves by 400), so the agreement
over all years reduces to one 400-year cycle, checked by `decide`.

Everything here is `Nat` arithmetic; the loops of `send::imf_fixdate` are in
`Http1SendDate`. -/

namespace Http1Rfc.SendDate

open Http1Spec

set_option autoImplicit false

/-- The days in month `m`, in a year whose leap flag is `leap`, as `loop2` of
`imf_fixdate` adds them. -/
def monthDays (leap : Bool) (m : Nat) : Nat :=
  match m with
  | 2 => if leap then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- The days of the months 1 up to (not including) `m`. -/
def monthsBefore (leap : Bool) (m : Nat) : Nat :=
  ((List.range' 1 (m - 1)).map (monthDays leap)).sum

/-- The days from 1 January of year 1 to the first day of month `m` of year `y`
(the `days` of `imf_fixdate`, before the day of the month is added). -/
def daysBefore (y m : Nat) : Nat :=
  365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 + monthsBefore (isLeapYear y) m

/-- `daysInMonth` is `monthDays` at the year's leap flag. -/
theorem daysInMonth_eq (y m : Nat) : daysInMonth y m = monthDays (isLeapYear y) m := by
  cases m <;> rfl

/-- The leap flag repeats every 400 years. -/
theorem isLeapYear_add400 (y : Nat) : isLeapYear (y + 400) = isLeapYear y := by
  have h1 : (y + 400) % 4 = y % 4 := by omega
  have h2 : (y + 400) % 100 = y % 100 := by omega
  have h3 : (y + 400) % 400 = y % 400 := by omega
  simp only [isLeapYear, h1, h2, h3]

/-- The `k`, `j` part of Zeller's congruence in `weekdayOf`, for the year `yy`
and the month `mm` (3 to 14). -/
def zellerX (yy mm : Nat) : Nat :=
  (13 * (mm + 1)) / 5 + yy % 100 + (yy % 100) / 4 + (yy / 100) / 4 + 5 * (yy / 100)

/-- The year Zeller's congruence works in. -/
def zYear (y m : Nat) : Nat := if m ≤ 2 then y + 399 else y + 400

/-- The month Zeller's congruence works in. -/
def zMonth (m : Nat) : Nat := if m ≤ 2 then m + 12 else m

theorem weekdayOf_eq (y m d : Nat) :
    weekdayOf y m d = ((d + zellerX (zYear y m) (zMonth m)) % 7 + 5) % 7 := by
  by_cases h : m ≤ 2
  · simp only [weekdayOf, zellerX, zYear, zMonth, h, ↓reduceIte]
    omega
  · simp only [weekdayOf, zellerX, zYear, zMonth, h, ↓reduceIte]
    omega

theorem zYear_add400 (y m : Nat) : zYear (y + 400) m = zYear y m + 400 := by
  unfold zYear
  split <;> omega

theorem zellerX_add400 (yy mm : Nat) : zellerX (yy + 400) mm % 7 = zellerX yy mm % 7 := by
  have a1 : (yy + 400) % 100 = yy % 100 := by omega
  have a2 : (yy + 400) / 100 = yy / 100 + 4 := by omega
  have a3 : (yy / 100 + 4) / 4 = yy / 100 / 4 + 1 := by omega
  unfold zellerX
  rw [a1, a2, a3]
  omega

theorem daysBefore_add400 (y m : Nat) (hy : 1 ≤ y) :
    daysBefore (y + 400) m % 7 = daysBefore y m % 7 := by
  unfold daysBefore
  rw [isLeapYear_add400]
  have e : y + 400 - 1 = (y - 1) + 400 := by omega
  have a1 : (y - 1 + 400) / 4 = (y - 1) / 4 + 100 := by omega
  have a2 : (y - 1 + 400) / 100 = (y - 1) / 100 + 4 := by omega
  have a3 : (y - 1 + 400) / 400 = (y - 1) / 400 + 1 := by omega
  rw [e, a1, a2, a3]
  omega

/-- The 400-year cycle, checked: the days before the first of the month agree
with Zeller's value, mod 7, for every year 1 to 400 and every month. -/
theorem zeller_cycle : ∀ y, y < 401 → ∀ m, m < 13 → 1 ≤ y → 1 ≤ m →
    daysBefore y m % 7 = (zellerX (zYear y m) (zMonth m) + 6) % 7 := by
  decide +kernel

/-- The agreement for every year from 1 and every month 1 to 12. -/
theorem zeller (y m : Nat) (hy : 1 ≤ y) (hm1 : 1 ≤ m) (hm : m ≤ 12) :
    daysBefore y m % 7 = (zellerX (zYear y m) (zMonth m) + 6) % 7 := by
  have key : ∀ q r, 1 ≤ r → r ≤ 400 →
      daysBefore (r + 400 * q) m % 7 = (zellerX (zYear (r + 400 * q) m) (zMonth m) + 6) % 7 := by
    intro q
    induction q with
    | zero =>
      intro r h1 h2
      have := zeller_cycle r (by omega) m (by omega) h1 hm1
      simpa using this
    | succ q ih =>
      intro r h1 h2
      have e : r + 400 * (q + 1) = (r + 400 * q) + 400 := by omega
      rw [e, zYear_add400]
      have ihv := ih r h1 h2
      have hd := daysBefore_add400 (r + 400 * q) m (by omega)
      have hz := zellerX_add400 (zYear (r + 400 * q) m) (zMonth m)
      omega
  have := key ((y - 1) / 400) ((y - 1) % 400 + 1) (by omega) (by omega)
  have e : (y - 1) % 400 + 1 + 400 * ((y - 1) / 400) = y := by omega
  rw [e] at this
  exact this

/-- The weekday of `imf_fixdate`: the day count plus the day, less one, mod 7,
is the weekday of the date (`weekdayOf`, 0 = Monday). -/
theorem weekday_eq_days (y m d : Nat) (hy : 1 ≤ y) (hm1 : 1 ≤ m) (hm : m ≤ 12) (hd : 1 ≤ d) :
    (daysBefore y m + d - 1) % 7 = weekdayOf y m d := by
  rw [weekdayOf_eq]
  have := zeller y m hy hm1 hm
  omega

end Http1Rfc.SendDate

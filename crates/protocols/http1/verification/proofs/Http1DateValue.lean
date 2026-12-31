import Http1BridgeEncoderField
import Http1SendDate

/-! # A date a sender may write is a valid field value -/

set_option autoImplicit false

namespace Http1Rfc.SendDate

open Http1Spec Http1Spec.Ref Http1Bridge.Encoder
open Http1Bridge (fieldByte)

private theorem digit (n : Nat) : fieldByte (48 + UInt8.ofNat (n % 10)) = true :=
  (show ∀ d < 10, fieldByte (48 + UInt8.ofNat d) = true by decide +kernel) _
    (Nat.mod_lt _ (by decide))

private theorem weekday (w : Nat) : (dayNames.getD w []).all fieldByte = true := by
  by_cases inside : w < 7
  · exact (show ∀ d < 7, (dayNames.getD d []).all fieldByte = true by decide +kernel) w inside
  · rw [List.getD_eq_default _ _ (show dayNames.length ≤ w by simpa [dayNames] using inside)]
    rfl

private theorem starts (rest : Bytes) : ∀ w, edgeFirst (dayNames.getD w [] ++ bComma :: rest) = false
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

private theorem month (m : Nat) : (monthNames.getD m []).all fieldByte = true := by
  by_cases inside : m < 12
  · exact (show ∀ d < 12, (monthNames.getD d []).all fieldByte = true by decide +kernel) m inside
  · rw [List.getD_eq_default _ _ (show monthNames.length ≤ m by simpa [monthNames] using inside)]
    rfl

theorem imf_value {v : Bytes} (stamp : (parseImfFixdate v).isSome = true) :
    fieldValueB v = true ∧ v.length = 29 := by
  obtain ⟨d, read⟩ := Option.isSome_iff_exists.mp stamp
  refine ⟨?_, by_contra fun other => by simp [parse_ne29 v other] at stamp⟩
  obtain ⟨_, rfl⟩ := (parseImfFixdate_iff v d).mp read
  have zone : (str " GMT").all fieldByte = true := by decide +kernel
  have marks : fieldByte bComma = true ∧ fieldByte bSP = true ∧ fieldByte bColon = true := by
    decide +kernel
  have last : edgeLast d.renderImf = false := by
    simp only [HttpDate.renderImf, edgeLast, List.getLast?_append]
    rfl
  have first : edgeFirst d.renderImf = false := by
    simp only [HttpDate.renderImf, List.append_assoc, List.cons_append]
    exact starts _ _
  have all : d.renderImf.all fieldByte = true := by
    simp [HttpDate.renderImf, HttpDate.renderTime, HttpDate.monthName, d2, d4, digit, month,
      weekday, zone, marks, -List.getD_eq_getElem?_getD, -List.all_eq_true]
  rw [value_iff, all, first, last]
  rfl

end Http1Rfc.SendDate

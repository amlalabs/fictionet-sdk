import Http1Reference.Lang

/-!
# HTTP-version (RFC 9112 2.3)

HTTP-version = HTTP-name "/" DIGIT "." DIGIT, with HTTP-name = %s"HTTP"
(case-sensitive): exactly eight octets.

The file also holds the two facts about one decimal digit that every numeric
field uses (the status code, the 2DIGIT and 4DIGIT of an HTTP-date).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## One DIGIT (RFC 5234 B.1) -/

/-- The octet written for a digit value is a DIGIT, and it reads back as that value. -/
theorem digit_enc {d : Nat} (hd : d < 10) :
    isDigit (0x30 + d).toUInt8 = true ∧ digitVal (0x30 + d).toUInt8 = d := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
    d = 9) with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- A DIGIT has a value below ten, and writing that value gives the octet back. -/
theorem digit_dec {x : Byte} (h : isDigit x = true) :
    digitVal x ≤ 9 ∧ (0x30 + digitVal x).toUInt8 = x := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  have h1 : 48 ≤ x.toNat := h.1
  have h2 : x.toNat ≤ 57 := h.2
  unfold digitVal
  refine ⟨by omega, ?_⟩
  have e : 0x30 + (x.toNat - 0x30) = x.toNat := by omega
  rw [e]
  exact UInt8.ofNat_toNat

/-! ## HTTP-version -/

theorem version_render (v : Version) :
    v.render = [0x48, 0x54, 0x54, 0x50, 0x2F, (0x30 + v.major).toUInt8, bDot,
      (0x30 + v.minor).toUInt8] := by
  unfold Version.render
  rfl

/-- The version written by exactly these octets. -/
def parseVersion : Bytes → Option Version
  | [0x48, 0x54, 0x54, 0x50, 0x2F, a, 0x2E, b] =>
    if isDigit a && isDigit b then some ⟨digitVal a, digitVal b⟩ else none
  | _ => none

theorem parseVersion_iff (s : Bytes) (v : Version) :
    parseVersion s = some v ↔ v.Valid ∧ v.render = s := by
  constructor
  · intro h
    unfold parseVersion at h
    split at h
    · rename_i a b
      split at h
      · rename_i hd
        simp only [Bool.and_eq_true] at hd
        obtain ⟨ha1, ha2⟩ := digit_dec hd.1
        obtain ⟨hb1, hb2⟩ := digit_dec hd.2
        cases h
        refine ⟨⟨ha1, hb1⟩, ?_⟩
        rw [version_render]
        simp only [ha2, hb2]
        rfl
      · cases h
    · cases h
  · rintro ⟨⟨hM, hm⟩, rfl⟩
    obtain ⟨a1, a2⟩ := digit_enc (Nat.lt_succ_of_le hM)
    obtain ⟨b1, b2⟩ := digit_enc (Nat.lt_succ_of_le hm)
    rw [version_render]
    cases v
    simp_all [parseVersion, bDot]

end Http1Spec.Ref

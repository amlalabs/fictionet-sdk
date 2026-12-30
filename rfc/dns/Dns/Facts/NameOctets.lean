import Dns.Facts.NameWalk

set_option autoImplicit false

namespace Dns.NameText

/-- The three digits are in range and their positional value is the octet. -/
theorem decimal_digits (x : UInt8) :
    let a := (48 + x / 100).toNat
    let b := (48 + x / 10 % 10).toNat
    let c := (48 + x % 10).toNat
    48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 ∧ 48 ≤ c ∧ c ≤ 57 ∧
      (a - 48) * 100 + (b - 48) * 10 + (c - 48) = x.toNat := by
  have hx := UInt8.toNat_lt x
  simp [UInt8.toNat_add, UInt8.toNat_div, UInt8.toNat_mod]
  omega

theorem write_decimal (a b c x : UInt8)
    (ha : 48 ≤ a.toNat ∧ a.toNat ≤ 57) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57)
    (hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57)
    (num : x.toNat = (a.toNat - 48) * 100 + (b.toNat - 48) * 10 + (c.toNat - 48)) :
    (Octet.decimal x).text = [92, a, b, c] := by
  have := UInt8.toNat_lt x
  simp [Octet.text, ← UInt8.toNat_inj, UInt8.toNat_add, UInt8.toNat_div, UInt8.toNat_mod]
  omega

theorem Octet.no_dot (o : Octet) (ok : o.allowed = true) (t u : Bytes) :
    o.text ++ t ≠ 46 :: u := by
  cases o <;> simp [Octet.allowed, Octet.text] at * <;> grind

/-- One permitted spelling of an octet never begins another. -/
theorem Octet.unique {o p : Octet} {t u : Bytes}
    (a : o.allowed = true) (b : p.allowed = true) (h : o.text ++ t = p.text ++ u) :
    o = p ∧ t = u := by
  cases o <;> cases p <;> simp [Octet.allowed, Octet.text] at a b h ⊢
  all_goals grind

/-- A backslash followed by a digit requires three digits in all. -/
theorem Octet.leading {o : Octet} {t xs : Bytes} {x : UInt8}
    (ok : o.allowed = true) (eq : o.text ++ t = x :: xs) :
    x.toNat < 128 ∧ (x = 92 → ∃ y ys, xs = y :: ys ∧ y.toNat < 128 ∧
      (48 ≤ y.toNat ∧ y.toNat ≤ 57 → ∃ a b rest, ys = a :: b :: rest ∧
       (48 ≤ a.toNat ∧ a.toNat ≤ 57) ∧ (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
       (y.toNat - 48) * 100 + (a.toNat - 48) * 10 + (b.toNat - 48) ≤ 255)) := by
  cases o with
  | literal z =>
    simp [Octet.text] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp [Octet.allowed, UInt8.lt_iff_toNat_lt] at ok
    exact ⟨ok.1.1, fun h => absurd h ok.2⟩
  | quoted z =>
    simp [Octet.text] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp [Octet.allowed, UInt8.lt_iff_toNat_lt] at ok
    exact ⟨by decide, fun _ => ⟨z, t, rfl, ok.1, fun _ => by omega⟩⟩
  | decimal z =>
    simp [Octet.text] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have := decimal_digits z
    have := UInt8.toNat_lt z
    exact ⟨by decide, fun _ => ⟨_, _, rfl, by omega, fun _ =>
      ⟨_, _, _, rfl, by omega, by omega, by omega⟩⟩⟩

end Dns.NameText

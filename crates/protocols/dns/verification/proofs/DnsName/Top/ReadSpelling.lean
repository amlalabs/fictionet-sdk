import DnsName.Top.TextInput
import DnsEngine.Effect.Names.IsDigit

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

/-- The translated reader either consumes the exact spelling of an octet
or rules out every spelling at this position. -/
theorem one_octet (s : Slice U8) (pos : Usize) (inside : pos.val < s.length)
    (notDot : s.val[pos.val] ≠ 46#u8) :
    names.read_octet s pos ⦃ r => Next s pos.val r ⦄ := by
  unfold names.read_octet
  step*
  · apply Next.malformed
    intro o t ok eq
    rw [rest_cons first_post] at eq
    have small := (Octet.leading ok eq).1
    rw [byte_nat] at small
    scalar_tac
  · apply Next.found (.literal (byte first)) _ _ rfl (by omega) (by omega)
    · have h : first ≠ 92#u8 := by simpa using (show (first != 92#u8) = true from by assumption)
      have u : byte first ≠ 92 := fun eq => h (UScalar.eq_of_val_eq (congrArg UInt8.toNat eq))
      have v := byte_dot (first_post ▸ notDot : first ≠ 46#u8)
      simp [Octet.allowed, UInt8.lt_iff_toNat_lt, u, v]
      scalar_tac
    · rw [rest_cons first_post, i_post]
      rfl
  all_goals
    have slash : first = 92#u8 := by
      apply UScalar.eq_of_val_eq
      change first.val = 92
      simpa using (show ¬(first != 92#u8) = true from by assumption)
    have h₁ := rest_cons first_post
    rw [slash] at h₁
  · apply Next.malformed
    intro o t ok eq
    rw [h₁] at eq
    obtain ⟨y, ys, tail, _⟩ := (Octet.leading ok eq).2 rfl
    have len := congrArg List.length tail
    rw [rest_length, List.length_cons] at len
    scalar_tac
  all_goals
    have h₂ := rest_cons second_post
    rw [i1_post] at h₂
    rw [h₂] at h₁
  · apply Next.malformed
    intro o t ok eq
    rw [h₁] at eq
    obtain ⟨_, _, tail, _, need⟩ := (Octet.leading ok eq).2 rfl
    cases tail
    obtain ⟨a, b', u, more, _⟩ := need (b_post.mp (by assumption))
    have len := congrArg List.length more
    rw [rest_length, List.length_cons, List.length_cons] at len
    scalar_tac
  all_goals
    try
      have h₃ := rest_cons third_post
      have h₄ := rest_cons fourth_post
      rw [i2_post] at h₃
      rw [i3_post] at h₄
      rw [h₃, h₄] at h₁
  · apply Next.malformed
    intro o t ok eq
    rw [h₁] at eq
    obtain ⟨_, _, tail, _, need⟩ := (Octet.leading ok eq).2 rfl
    cases tail
    obtain ⟨_, _, _, more, _, _, fits⟩ := need (b_post.mp (by assumption))
    cases more
    simp only [byte_nat] at fits
    scalar_tac
  · refine .found (.decimal (byte i13)) rfl ?_ rfl (by omega) (by scalar_tac)
    rw [h₁, write_decimal (byte second) (byte third) (byte fourth) (byte i13)
        (b_post.mp (by assumption)) (b1_post.mp (by grind)) (b2_post.mp (by grind))
        (by simp only [byte_nat]; scalar_tac), i14_post]
    rfl
  · apply Next.malformed
    intro o t ok eq
    rw [h₁] at eq
    obtain ⟨_, _, tail, _, need⟩ := (Octet.leading ok eq).2 rfl
    cases tail
    obtain ⟨_, _, _, more, a, c, _⟩ := need (b_post.mp (by assumption))
    cases more
    exact (by assumption : ¬(b1 && b2) = true) (Bool.and_eq_true _ _ |>.mpr
      ⟨b1_post.mpr a, b2_post.mpr c⟩)
  · apply Next.malformed
    intro o t ok eq
    rw [h₁] at eq
    obtain ⟨_, _, tail, small, _⟩ := (Octet.leading ok eq).2 rfl
    cases tail
    rw [byte_nat] at small
    scalar_tac
  · refine .found (.quoted (byte second)) ?_ ?_ rfl (by omega) (by scalar_tac)
    · have nd : ¬(48 ≤ second.val ∧ second.val ≤ 57) := fun h =>
        (by assumption : ¬b = true) (b_post.mpr h)
      simp [Octet.allowed, UInt8.lt_iff_toNat_lt]
      scalar_tac
    · rw [h₁, i2_post]
      rfl

end DnsName.Text

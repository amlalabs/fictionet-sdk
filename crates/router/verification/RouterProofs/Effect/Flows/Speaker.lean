import FictionetRouter.Groups.flows_speaker
import RouterProofs.Effect.Common
import RouterProofs.Effect.Flows.QuoteAndPorts
import Library

/-! # Effect of `flows::speaker`

`flows::speaker` returns `(at, upper)` without error for every slice `p`.
When `at = 0`, `upper` is valid on `p`; when `at > 0`, `at ≤ p.length`, `upper`
is valid on `p[at..]`, and whenever `upper ≠ Hidden`, `at ≥ 28`, `at < p.length`,
and `p` and `p[at..]` share the same IP version (with `40 ≤ p.length` and
`48 ≤ at` for IPv6). -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

/-- Postcondition of `flows::speaker` on `p`. -/
structure SpeakerPost (p : Slice U8) (at_ : Usize) (u : flows.Upper) : Prop where
  at_le : at_.val ≤ p.length
  said_valid : ∀ s : Slice U8, s.val = p.val.drop at_.val → UpperValid s u
  outer_ge : at_.val > 0 → 20 ≤ p.length ∧ (at_.val < p.length → 28 ≤ at_.val)
  same_ver : ∀ s : Slice U8, at_.val > 0 → u ≠ .Hidden →
    s.val = p.val.drop at_.val →
    (p.val[0]!.val / 16 = 4 ∧ s.val[0]!.val / 16 = 4) ∨
    (40 ≤ p.length ∧ 48 ≤ at_.val ∧ p.val[0]!.val / 16 = 6 ∧ s.val[0]!.val / 16 = 6)

theorem speaker_spec (hlen : HeaderLenSpec) (p : Slice U8) :
    flows.speaker p ⦃ res => SpeakerPost p res.1 res.2 ⦄ := by
  unfold flows.speaker
  step with upper_spec hlen p as ⟨u0, hu0⟩
  step with quote_of_spec p u0 hu0 as ⟨o, ho⟩
  cases o with
  | none =>
    rw [WP.spec_ok]
    refine ⟨by scalar_tac, ?_, fun h => by simp at h, fun _ h => by simp at h⟩
    intro s hs
    have hsp : s = p := Effect.Common.slice_eq (by simpa using hs)
    rw [hsp]; exact hu0
  | some at_ =>
    obtain ⟨h20, hle, h28, hv6⟩ := ho at_ rfl
    by_cases hlt : at_ < Slice.len p
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < p.length := by scalar_tac
      have h0 : 0 < p.length := by omega
      step as ⟨ba, hba⟩
      step as ⟨va, hva, _⟩
      step as ⟨b0, hb0⟩
      step as ⟨v0, hv0, _⟩
      have hva' : va.val = p.val[at_.val]!.val / 16 := by
        simp only [getElem!_pos p.val at_.val hlt']
        rw [hva, hba, Nat.shiftRight_eq_div_pow]
      have hv0' : v0.val = p.val[0]!.val / 16 := by
        simp only [getElem!_pos p.val 0 h0]
        rw [hv0, hb0, Nat.shiftRight_eq_div_pow]
      by_cases hne : va != v0
      · simp only [hne, ↓reduceIte, WP.spec_ok]
        refine ⟨hle, fun _ _ => trivial, fun _ => ⟨by omega, fun _ => h28 hlt'⟩, ?_⟩
        intro _ _ hnh _; exact absurd rfl hnh
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hveq : p.val[at_.val]!.val / 16 = p.val[0]!.val / 16 := by
          have hvv : va.val = v0.val := by simpa using hne
          rw [← hva', ← hv0', hvv]
        step as ⟨s, hs, hslen⟩
        step with upper_spec hlen s as ⟨u, hu⟩
        refine ⟨hle, ?_, fun _ => ⟨by omega, fun _ => h28 hlt'⟩, ?_⟩
        · intro s' hs'
          have : s' = s := Effect.Common.slice_eq (hs'.trans hs.symm)
          rw [this]; exact hu
        · intro s' _ hnh hs'
          have hs_eq : s' = s := Effect.Common.slice_eq (hs'.trans hs.symm)
          subst s'
          have hs0 : s.val[0]! = p.val[at_.val]! := by
            simp only [hs, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
          cases u with
          | Hidden => exact absurd rfl hnh
          | Elsewhere _ =>
            rcases hu with ⟨_, hv4s⟩ | ⟨_, hv6s⟩
            · exact Or.inl ⟨by rw [← hveq, ← hs0]; exact hv4s, hv4s⟩
            · have hp6 : p.val[0]!.val / 16 = 6 := by rw [← hveq, ← hs0]; exact hv6s
              have ⟨h40, h48⟩ := hv6 hp6
              exact Or.inr ⟨by omega, h48 hlt', hp6, hv6s⟩
          | Here _ _ =>
            rcases hu with ⟨_, _, _, hv4s⟩ | ⟨_, _, _, hv6s⟩
            · exact Or.inl ⟨by rw [← hveq, ← hs0]; exact hv4s, hv4s⟩
            · have hp6 : p.val[0]!.val / 16 = 6 := by rw [← hveq, ← hs0]; exact hv6s
              have ⟨h40, h48⟩ := hv6 hp6
              exact Or.inr ⟨by omega, h48 hlt', hp6, hv6s⟩
    · simp only [hlt, ↓reduceIte]
      have hge : p.length ≤ at_.val := by scalar_tac
      step as ⟨s, hs, hslen⟩
      step with upper_spec hlen s as ⟨u, hu⟩
      refine ⟨hle, ?_, fun _ => ⟨by omega, fun hc => by omega⟩, ?_⟩
      · intro s' hs'
        have : s' = s := Effect.Common.slice_eq (hs'.trans hs.symm)
        rw [this]; exact hu
      · intro s' _ hnh hs'
        have hs_eq : s' = s := Effect.Common.slice_eq (hs'.trans hs.symm)
        subst hs_eq
        cases u with
        | Hidden => exact absurd rfl hnh
        | Elsewhere _ => rcases hu with ⟨h20s, _⟩ | ⟨h40s, _⟩ <;> omega
        | Here _ _ => rcases hu with ⟨h20s, _⟩ | ⟨h40s, _⟩ <;> omega

theorem speaker_ok (hlen : HeaderLenSpec) (p : Slice U8) :
    ∃ res, flows.speaker p = ok res ∧ SpeakerPost p res.1 res.2 :=
  Library.ok_of_spec (speaker_spec hlen p)

end RouterProofs.Flows

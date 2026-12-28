import FictionetRouter.Groups.header_may_be_told
import Ipv6Carries
import RouterProofs.Effect.Header.Ipv4HeaderLen
import RouterProofs.Effect.Header.AsksOrAnswers
import RouterProofs.Effect.Header.ValidSeen

/-! # Eligibility for ICMP error replies

`header.may_be_told` terminates on every `ValidSeen` header, parameterized
over totality of the `kinds` address classifiers. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

/-- Parameterized totality contract for the `kinds` address predicates used by
`header.may_be_told`. -/
structure KindsPredTotal : Prop where
  is_unicast : ∀ a, ∃ b, kinds.is_unicast a = ok b
  is_v4 : ∀ a, ∃ b, kinds.is_v4 a = ok b
  is_link_local : ∀ a, ∃ b, kinds.is_link_local a = ok b

theorem may_be_told_spec (hk : KindsPredTotal) (seen : header.Seen)
    (hvalid : ValidSeen seen) :
    header.may_be_told seen ⦃ _ => True ⦄ := by
  unfold header.may_be_told
  obtain ⟨b, hb⟩ := hk.is_unicast seen.source
  obtain ⟨b1, hb1⟩ := hk.is_unicast seen.destination
  rw [hb, bind_ok, hb1, bind_ok]
  by_cases hnu : (¬ b) || (¬ b1)
  · simp only [hnu, ↓reduceIte, WP.spec_ok]
  · simp only [hnu, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b2, hb2⟩ := hk.is_v4 seen.source
    obtain ⟨b3, hb3⟩ := hk.is_link_local seen.source
    rw [hb2, bind_ok, hb3, bind_ok]
    by_cases hll : b2 && b3
    · simp only [hll, ↓reduceIte, WP.spec_ok]
    · simp only [hll, Bool.false_eq_true, ↓reduceIte]
      cases hsrc : seen.source with
      | V4 _ =>
        rcases hvalid with ⟨_, _, _, _, h20, _, _, hihl_le, _, _⟩ | ⟨_, _, hs6, _⟩
        · step as ⟨_, _⟩
          step as ⟨_, _⟩
          simp only [lift, bind_ok]
          step as ⟨proto, _⟩
          by_cases hicmp : proto = fictionet_proto_ip.ip.protocol.ICMP
          · simp only [hicmp, ↓reduceIte]
            step with ipv4_header_len_spec seen.octets (by omega) as ⟨ihl, hihl_eq, _⟩
            step as ⟨s, _⟩
            step with asks_or_answers_spec s as ⟨_⟩
          · simp only [hicmp, ↓reduceIte, WP.spec_ok]
        · rw [hsrc] at hs6; cases hs6
      | V6 _ =>
        step with Ipv6Carries.carries_icmp6_error_rfc seen.octets as ⟨_, _⟩

end RouterProofs.Effect.Header

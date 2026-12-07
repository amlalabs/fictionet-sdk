import Library
import FictionetLayerLink

/-! # `discovery::Link::claim_of`, the one place proofs read it

`claim_of` classifies a new Neighbor Cache entry's eviction claim: `Router` for
an address on the Default Router List, `Peer` for a step that sends no
solicitation, and `Send` for a step that solicits. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `discovery::Link::claim_of`. -/
inductive ClaimOfRun (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (solicit : nd.Solicit) :
    nd.Claim → Prop
  | router (listed : nd.Nd.is_router mem s.nd address = ok true) :
      ClaimOfRun s address solicit .Router
  | peer (unlisted : nd.Nd.is_router mem s.nd address = ok false)
      (idle : solicit = .Nothing) :
      ClaimOfRun s address solicit .Peer
  | send (unlisted : nd.Nd.is_router mem s.nd address = ok false)
      (active : solicit ≠ .Nothing) :
      ClaimOfRun s address solicit .Send

theorem claim_of_effect (s : Link M A N O N6 R6 D6 Ow OU) (address : U128)
    (solicit : nd.Solicit) (claim : nd.Claim) :
    discovery.Link.claim_of mem s address solicit = ok claim ↔
      ClaimOfRun mem s address solicit claim := by
  constructor
  · intro h
    unfold discovery.Link.claim_of at h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte, ok.injEq] at h
      subst h
      exact .router hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases solicit with
      | Nothing =>
        simp only [Std.bind_ok, ↓reduceIte, ok.injEq] at h
        subst h
        exact .peer hb rfl
      | Multicast =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact .send hb (by intro hc; cases hc)
      | Unicast =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact .send hb (by intro hc; cases hc)
  · intro h
    unfold discovery.Link.claim_of
    cases h with
    | router listed =>
      rw [listed, Std.bind_ok]
      simp
    | peer unlisted idle =>
      subst idle
      rw [unlisted, Std.bind_ok]
      simp
    | send unlisted active =>
      rw [unlisted, Std.bind_ok]
      cases solicit with
      | Nothing => exact absurd rfl active
      | Multicast => simp
      | Unicast => simp

end LinkEffect

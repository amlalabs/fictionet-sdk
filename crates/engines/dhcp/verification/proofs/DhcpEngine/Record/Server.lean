import FictionetEngineDhcp

/-! # Parts of the translated DHCP server record

`Part` names each field of `fictionet_engine_dhcp.server.State`. `Part.Same p s s'` says `s'` keeps
part `p` of `s`.

Effect lemmas and invariant frames name only the `Part`s a step changes;
every untouched part is carried automatically. -/

open Aeneas Aeneas.Std
open fictionet_engine_dhcp

namespace DhcpServerRecord

/-- One field of `fictionet_engine_dhcp.server.State`. -/
inductive Part where
  | nowMs | bindingsLen | offersLen | declinedLen | declinedOutsideMax | heads
  | bindings | offers | declined | places | joined
  deriving DecidableEq, Repr

section Same

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `s'` keeps part `p` of `s`. -/
def Part.Same : Part → server.State M B O D Pl J Po Va Pa Cl Cs Su → server.State M B O D Pl J Po Va
    Pa Cl Cs Su → Prop
  | .nowMs, s, s' => s'.now_ms = s.now_ms
  | .bindingsLen, s, s' => s'.bindings_len = s.bindings_len
  | .offersLen, s, s' => s'.offers_len = s.offers_len
  | .declinedLen, s, s' => s'.declined_len = s.declined_len
  | .declinedOutsideMax, s, s' => s'.declined_outside_max = s.declined_outside_max
  | .heads, s, s' => s'.heads = s.heads
  | .bindings, s, s' => s'.bindings = s.bindings
  | .offers, s, s' => s'.offers = s.offers
  | .declined, s, s' => s'.declined = s.declined
  | .places, s, s' => s'.places = s.places
  | .joined, s, s' => s'.joined = s.joined

/-- Every part in `ps` is kept from `s` to `s'`. -/
def ServerAgree (ps : List Part) (s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ p ∈ ps, p.Same s s'

theorem Part.Same.refl (p : Part) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) : p.Same s s :=
    by
  cases p <;> rfl

theorem Part.Same.symm {p : Part} {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h : p.Same s s') : p.Same s' s := by
  cases p <;> exact Eq.symm h

theorem Part.Same.trans {p : Part} {s s₁ s₂ : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h1 : p.Same s s₁) (h2 : p.Same s₁ s₂) : p.Same s s₂ := by
  cases p <;> exact Eq.trans h2 h1

theorem same_of_eq {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} (h : s' = s) (p : Part) :
    p.Same s s' := by
  subst h; exact Part.Same.refl p _

theorem same_mono {cs₁ cs₂ : List Part} {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (hsub : ∀ p ∈ cs₁, p ∈ cs₂) (h : ∀ p, p ∉ cs₁ → p.Same s s') :
    ∀ p, p ∉ cs₂ → p.Same s s' :=
  fun p hp => h p (fun h1 => hp (hsub p h1))

theorem same_trans {cs₁ cs₂ : List Part} {s s₁ s₂ : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h1 : ∀ p, p ∉ cs₁ → p.Same s s₁) (h2 : ∀ p, p ∉ cs₂ → p.Same s₁ s₂) :
    ∀ p, p ∉ cs₁ ++ cs₂ → p.Same s s₂ := by
  intro p hp
  rw [List.mem_append, not_or] at hp
  exact (h1 p hp.1).trans (h2 p hp.2)

end Same

end DhcpServerRecord

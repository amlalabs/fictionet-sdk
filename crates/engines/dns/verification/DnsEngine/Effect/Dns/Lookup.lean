import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::lookup`, the one place proofs read it

A lookup request: refused silently when its handle is in use, failed with
`Busy` when there is no room for another lookup, otherwise admitted
(`Dns::admit`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Dns

variable {L S A C Q P X : Usize}

/-- What `Dns::lookup` does. -/
inductive Lookup (s : Dns L S A C Q P X) (request : fictionet_engine_dns.Lookup S) :
    Option Output → Dns L S A C Q P X → Prop
  | inUse (used : Dns.handle_in_use s request.handle = ok true) : Lookup s request none s
  | busy (used : Dns.handle_in_use s request.handle = ok false)
      (full : Dns.lookup_room s = ok false) :
      Lookup s request (some (Output.Failed request.handle Failure.Busy)) s
  | admitted {s' : Dns L S A C Q P X} (used : Dns.handle_in_use s request.handle = ok false)
      (room : Dns.lookup_room s = ok true) (admit : Dns.admit s request = ok s') :
      Lookup s request none s'

/-- The effect of `Dns::lookup`. -/
theorem lookup_effect (s s' : Dns L S A C Q P X) (request : fictionet_engine_dns.Lookup S)
    (out : Option Output) :
    Dns.lookup s request = ok (out, s') ↔ Lookup s request out s' := by
  unfold Dns.lookup
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .busy hb hb1
      · simp only [↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .admitted hb hb1 hs1
    · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inUse hb
  · intro h
    cases h with
    | inUse used => rw [used, bind_ok]; rfl
    | busy used full => rw [used, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, full, bind_ok]
    | admitted used room admit =>
      rw [used, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, room, bind_ok, admit]

end DnsEffect.Dns

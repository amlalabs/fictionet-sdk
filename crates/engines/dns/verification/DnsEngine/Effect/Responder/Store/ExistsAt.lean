import DnsEngine.Effect.Responder.Store.FirstAt

/-! # `Server::exists_at`, the one place proofs read it

`exists_at` is whether `first_at` with no TYPE answers a row. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The effect of `Server::exists_at` on what `first_at` answered. -/
theorem exists_at_eq (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) {o : Option Usize} (first : responder.store.Server.first_at MI s z x a none = ok o) :
    responder.store.Server.exists_at MI s z x a = ok o.isSome := by
  unfold responder.store.Server.exists_at
  rw [first, bind_ok]; rfl

/-- What a run of `Server::exists_at` read. -/
theorem exists_at_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (b : Bool) :
    responder.store.Server.exists_at MI s z x a = ok b ↔
      ∃ o, responder.store.Server.first_at MI s z x a none = ok o ∧ b = o.isSome := by
  constructor
  · intro h
    have h' := h
    unfold responder.store.Server.exists_at at h'
    obtain ⟨o, ho, -⟩ := bind_ok_iff.mp h'
    exact ⟨o, ho, DnsEffect.Lib.ok_inj (h.symm.trans (exists_at_eq MI s z x a ho))⟩
  · rintro ⟨o, ho, rfl⟩
    exact exists_at_eq MI s z x a ho

end DnsEffect.Responder.Store

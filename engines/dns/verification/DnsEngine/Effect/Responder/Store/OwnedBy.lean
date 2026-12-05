import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::owned_by`, the one place proofs read it

`owned_by` reads row `i` and the octets arena and compares the row's owner
with the name at `a` in `x` (`zones::same_name`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The effect of `Server::owned_by` on the row and the arena it reads. -/
theorem owned_by_eq (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    (a : Usize) {row : responder.RecordRow} {o : Slice U8}
    (read : responder.store.Server.record MI s i = ok row)
    (octets : responder.store.Server.octets MI s = ok o) :
    responder.store.Server.owned_by MI s i x a = zones.same_name o row.owner x a := by
  unfold responder.store.Server.owned_by
  simp only [read, octets, bind_ok]

/-- What a run of `Server::owned_by` read. -/
theorem owned_by_effect (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    (a : Usize) (b : Bool) :
    responder.store.Server.owned_by MI s i x a = ok b ↔
      ∃ row o, responder.store.Server.record MI s i = ok row ∧
        responder.store.Server.octets MI s = ok o ∧ zones.same_name o row.owner x a = ok b := by
  constructor
  · intro h
    unfold responder.store.Server.owned_by at h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    exact Exists.intro row ⟨o, hrow, ho, h⟩
  · rintro ⟨row, hrest⟩
    obtain ⟨o, hrow, ho, h⟩ := hrest
    rw [owned_by_eq MI s i x a hrow ho]; exact h

end DnsEffect.Responder.Store

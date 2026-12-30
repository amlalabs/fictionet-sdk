import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::usable`, the one place proofs read it

Whether a zone may use its address record `row`: `row`'s owner is under no
cut of the zone (`cut_of`), or a name server of a cut has it (`serves_cut`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

open DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `usable` answers. -/
inductive Usable (s : responder.Server M Z R B O S X) (row : responder.RecordRow) : Bool → Prop
  | noCut {o : Slice U8} (octets : responder.store.Server.octets MI s = ok o)
      (cut : responder.store.Server.cut_of MI s row.zone o row.owner = ok none) : Usable s row true
  | cut {o : Slice U8} {i : Usize} {b : Bool} (octets : responder.store.Server.octets MI s = ok o)
      (cut : responder.store.Server.cut_of MI s row.zone o row.owner = ok (some i))
      (serves : responder.resolve.Server.serves_cut MI s row = ok b) : Usable s row b

/-- The effect of `Server::usable`. -/
theorem usable_effect (s : responder.Server M Z R B O S X) (row : responder.RecordRow) (b : Bool) :
    responder.resolve.Server.usable MI s row = ok b ↔ Usable MI s row b := by
  unfold responder.resolve.Server.usable
  constructor
  · intro h
    obtain ⟨o, octets, h⟩ := bind_ok_iff.mp h
    obtain ⟨found, cut, h⟩ := bind_ok_iff.mp h
    cases found with
    | none => cases DnsEffect.Lib.ok_inj h; exact .noCut octets cut
    | some i => exact .cut octets cut h
  · rintro (⟨octets, cut⟩ | ⟨octets, cut, serves⟩)
    · simp [octets, cut]
    · simpa [octets, cut] using serves

end DnsEffect.Responder.Resolve

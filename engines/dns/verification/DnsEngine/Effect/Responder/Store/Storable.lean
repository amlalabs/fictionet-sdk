import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::storable`, the one place proofs read it

`storable` is whether a record of TYPE `kind` may be held in a zone: not 0,
OPT (41), TKEY (249), TSIG (250) or SOA, and not a QTYPE 251 to 255
(`storableB`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- Whether a record of TYPE `kind` may be held in a zone. -/
def storableB (kind : U16) : Bool :=
  if ((((kind = 0#u16) || (kind = 41#u16)) || (kind = 249#u16)) || (kind = 250#u16)) ||
      (kind = responder.store.SOA) then false
  else (kind < 251#u16) || (kind > 255#u16)

/-- The effect of `store::storable`. -/
theorem storable_eq (kind : U16) : responder.store.storable kind = ok (storableB kind) := by
  unfold responder.store.storable storableB
  split <;> rfl

end DnsEffect.Responder.Store

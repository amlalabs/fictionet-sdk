import FictionetEngineDns

/-! # `store::one_name`, the one place proofs read it

`one_name` is whether the RDATA of TYPE `kind` is one name: NS, MD, MF,
CNAME (2 to 5), MB, MG, MR (7 to 9) or PTR (12) (`oneNameB`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- Whether the RDATA of TYPE `kind` is one name. -/
def oneNameB (kind : U16) : Bool :=
  (((kind >= 2#u16) && (kind <= 5#u16)) || ((kind >= 7#u16) && (kind <= 9#u16))) || (kind = 12#u16)

/-- The effect of `store::one_name`. -/
theorem one_name_eq (kind : U16) : responder.store.one_name kind = ok (oneNameB kind) := by
  unfold responder.store.one_name oneNameB; rfl

end DnsEffect.Responder.Store

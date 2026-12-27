import FictionetEngineDns

/-! # `store::beside_cname`, the one place proofs read it

`beside_cname` is whether TYPE `kind` may be at a CNAME's owner beside it:
SIG (24), KEY (25), NXT, RRSIG (46) or NSEC (47) (`besideCnameB`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- Whether TYPE `kind` may be beside a CNAME. -/
def besideCnameB (kind : U16) : Bool :=
  ((((kind = 24#u16) || (kind = 25#u16)) || (kind = responder.store.NXT)) || (kind = 46#u16)) ||
    (kind = 47#u16)

/-- The effect of `store::beside_cname`. -/
theorem beside_cname_eq (kind : U16) : responder.store.beside_cname kind = ok (besideCnameB kind) := by
  unfold responder.store.beside_cname besideCnameB; rfl

end DnsEffect.Responder.Store

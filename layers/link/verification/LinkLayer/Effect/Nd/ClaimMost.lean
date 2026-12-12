import FictionetLayerLink

/-! # `nd::claim_most`, the one place proofs read it

`claim_most` returns the highest eviction rank a claim may take: `1` for a peer
message or a host send (a send takes no INCOMPLETE place), and `5` for a listed
default router. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The pure value `nd::claim_most` returns. -/
def claimMostValue : nd.Claim → U8
  | .Peer => 1#u8
  | .Send => 1#u8
  | .Router => 5#u8

/-- The effect lemma of `nd::claim_most`, the only proof that unfolds it. -/
theorem claim_most_eq (claim : nd.Claim) :
    nd.claim_most claim = ok (claimMostValue claim) := by
  unfold nd.claim_most claimMostValue
  cases claim <;> rfl

end LinkEffect

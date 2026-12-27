import FictionetLayerLink

/-! # `nd::may_take`, the one place proofs read it

`may_take` says whether a claim may take a place of a given rank
(`placeRankValue`). A peer's message takes a failed row or an idle `Stale` one,
a packet of this host to send any row but an `Incomplete` one (a lookup under
way), and a listed default router any row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The pure value `nd::may_take` returns. -/
def mayTake (claim : nd.Claim) (rank : U8) : Bool :=
  match claim with
  | .Peer => rank ≤ 1#u8
  | .Send => rank != 2#u8
  | .Router => true

/-- The effect lemma of `nd::may_take`, the only proof that unfolds it. -/
theorem may_take_eq (claim : nd.Claim) (rank : U8) :
    nd.may_take claim rank = ok (mayTake claim rank) := by
  unfold nd.may_take mayTake
  cases claim <;> rfl

end LinkEffect

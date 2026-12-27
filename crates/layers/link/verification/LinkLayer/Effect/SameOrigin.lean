import FictionetLayerLink

/-! # `same_origin`, the one place proofs read it

`same_origin a b` answers whether two origins are the same. `same_origin_eq`
states it; this is the only file that unfolds it. `sameOrigin` is the value
it computes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Whether two origins are the same. -/
def sameOrigin : Origin → Origin → Bool
  | .Ours, .Ours => true
  | .Peer, .Peer => true
  | _, _ => false

theorem same_origin_eq (a b : Origin) : same_origin a b = ok (sameOrigin a b) := by
  cases a <;> cases b <;> rfl

end LinkEffect

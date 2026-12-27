import FictionetEngineDhcp.Groups.Client_renewal_origin
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Entropy

/-! # `Client::renewal_origin`, the one place proofs read it

Form: one equation lemma (`renewal_origin_eq`), since the call always answers.

A retransmission's request counts from now when its 'xid' is new, else from
the request time kept. `renewal_origin_eq` is the only proof that unfolds
`Client.renewal_origin`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The effect lemma of `Client::renewal_origin`. -/
theorem renewal_origin_eq (c : Client B M V D W S OFFERS OUT) (old : U32) :
    Client.renewal_origin asRef cl inst c old =
      ok (if c.xid = old then c.request_at else c.now) := by
  unfold Client.renewal_origin
  by_cases h : c.xid = old <;> simp [h]

end DhcpEffect

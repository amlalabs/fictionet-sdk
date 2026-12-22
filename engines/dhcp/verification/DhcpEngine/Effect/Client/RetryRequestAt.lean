import FictionetEngineDhcp.Groups.Client_renewal_origin
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_retry_request_at
import FictionetEngineDhcp.Groups.Entropy

/-! # `Client::retry_request_at`, the one place proofs read it

Form: one equation lemma (`retry_request_at_eq`), since the call always answers.

In the phases that wait on a server (`retryRenews`) a retransmission's
request time is `Client.renewal_origin`'s; in the others it is kept.
`retry_request_at_eq` is the only proof that unfolds
`Client.retry_request_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The phases whose retransmissions move the request time. -/
def retryRenews : Phase → Bool
  | .Selecting | .Requesting | .Renewing | .Rebinding | .Rebooting => true
  | _ => false

/-- The effect lemma of `Client::retry_request_at`. -/
theorem retry_request_at_eq (c : Client B M V D W S OFFERS OUT) (old : U32) :
    Client.retry_request_at asRef cl inst c old =
      if retryRenews c.phase then Client.renewal_origin asRef cl inst c old
      else ok c.request_at := by
  unfold Client.retry_request_at
  cases c.phase <;> rfl

end DhcpEffect

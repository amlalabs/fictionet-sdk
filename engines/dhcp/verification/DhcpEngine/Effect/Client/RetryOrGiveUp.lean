import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Client.Reached
import DhcpEngine.Effect.Client.BroadcastTried

/-! # `Client::retry_or_give_up`, the one place proofs read it

`retry_or_give_up` gives up once the attempts are spent and the exchange has
broadcast, else retries (`retry_or_give_up_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem retry_or_give_up_eq (c : Client B M V D W S OFFERS OUT) :
    Client.retry_or_give_up asRef cl inst c =
      ok (if decide (c.config.request_attempts ≤ c.tries) && triedOf c then some .GiveUp
        else some .Retry) := by
  unfold Client.retry_or_give_up
  rw [broadcast_tried_eq, bind_ok, ite_ok]

end DhcpClientTimers

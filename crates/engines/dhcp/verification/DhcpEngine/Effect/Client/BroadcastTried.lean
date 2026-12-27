import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Result

/-! # `Client::broadcast_tried`, the one place proofs read it

Form: one equation lemma (`broadcast_tried_eq`), since the call always answers.

`broadcast_tried` answers `triedOf`: whether this exchange has broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.broadcast_tried`: whether this exchange has broadcast. -/
def triedOf (c : Client B M V D W S OFFERS OUT) : Bool :=
  c.known_tried ||
    (match c.phase with
     | .Requesting => decide (c.discover_destination = BROADCAST)
     | _ => c.config.known_server.isNone)

theorem broadcast_tried_eq (c : Client B M V D W S OFFERS OUT) :
    Client.broadcast_tried asRef cl inst c = ok (triedOf c) := by
  unfold Client.broadcast_tried triedOf
  cases hp : c.phase <;> cases hk : c.config.known_server <;> simp_all

end DhcpClientTimers

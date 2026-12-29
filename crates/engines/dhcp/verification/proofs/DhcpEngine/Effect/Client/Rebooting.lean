import FictionetEngineDhcp.Groups.Client_rebooting

/-! # `Client::rebooting`, the one place proofs read it

Form: one equation lemma (`rebooting_eq`), since the call always answers.

`rebooting` answers whether the client is in REBOOTING (`isRebooting`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientRecv

/-- Whether the client is in REBOOTING (`Client.rebooting`). -/
def isRebooting : Phase → Bool
  | .Rebooting => true
  | _ => false

end DhcpClientRecv

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The effect lemma of `Client::rebooting`. -/
theorem rebooting_eq (c : Client B M O Q V W S) :
    Client.rebooting asRef cl inst c = ok (DhcpClientRecv.isRebooting c.phase) := by
  unfold Client.rebooting
  cases c.phase <;> rfl

end DhcpEffect

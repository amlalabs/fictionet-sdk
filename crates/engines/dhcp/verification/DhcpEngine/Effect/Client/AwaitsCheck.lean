import FictionetEngineDhcp.Groups.Client_awaits_check
import DhcpEngine.Effect.Result

/-! # `Client::awaits_check`, the one place proofs read it

Form: one equation lemma (`awaits_check_eq`), since the call always answers.

Whether a DHCPACK's lease is held for its address check before the client
binds: in REQUESTING and REBOOTING (`awaitsOf`). `awaits_check_eq` is the
only proof that unfolds `Client.awaits_check`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- REQUESTING and REBOOTING hold an acknowledged lease for its check. -/
def awaitsOf (c : Client B M V D W S OFFERS OUT) : Bool :=
  match c.phase with
  | .Requesting => true
  | .Rebooting => true
  | _ => false

/-- The effect lemma of `Client::awaits_check`. -/
theorem awaits_check_eq (c : Client B M V D W S OFFERS OUT) :
    Client.awaits_check asRef cl inst c = ok (awaitsOf c) := by
  unfold Client.awaits_check awaitsOf
  cases c.phase <;> rfl

end DhcpEffect

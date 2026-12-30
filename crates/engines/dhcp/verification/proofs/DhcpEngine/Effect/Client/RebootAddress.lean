import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_reboot_address
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_start

/-! # `Client::reboot_address`, the one place proofs read it

Form: one equation lemma (`reboot_address_eq`), since the call always answers.

The address a start asks for again: the remembered lease's, from
INIT-REBOOT only (`rebootOf`). `reboot_address_eq` is the only proof that
unfolds `Client.reboot_address`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The remembered lease's address in INIT-REBOOT; none otherwise. -/
def rebootOf (c : Client B M O Q V W S) : Option core.net.ip_addr.Ipv4Addr :=
  match c.phase with
  | .InitReboot => c.remembered.map (·.configuration.address)
  | _ => none

/-- The effect lemma of `Client::reboot_address`. -/
theorem reboot_address_eq (c : Client B M O Q V W S) :
    Client.reboot_address asRef cl inst c = ok (rebootOf c) := by
  unfold Client.reboot_address rebootOf
  cases c.phase <;> try rfl
  cases c.remembered <;> rfl

end DhcpEffect

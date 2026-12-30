import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_ack_for
import DhcpEngine.Effect.Result

/-! # `Client::ack_for`, the one place proofs read it

Form: one equation lemma (`ack_for_eq`), since the call always answers.

Whether a DHCPACK's 'yiaddr' is the address the outstanding request asked
for (`ackForOf`): the chosen offer's in REQUESTING, the lease's in RENEWING
and REBINDING, the remembered lease's in REBOOTING; no other phase waits for
one. `ack_for_eq` is the only proof that unfolds `Client.ack_for`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- Whether `yiaddr` is the address the outstanding request asked for. -/
def ackForOf (c : Client B M O Q V W S) (yiaddr : U32) : Bool :=
  match c.phase with
  | .Requesting =>
    match c.chosen with
    | none => false
    | some o => decide (o.message.reading.header.yiaddr = yiaddr)
  | .Renewing =>
    match c.lease with
    | none => false
    | some l => decide (num l.configuration.address = yiaddr)
  | .Rebinding =>
    match c.lease with
    | none => false
    | some l => decide (num l.configuration.address = yiaddr)
  | .Rebooting =>
    match c.remembered with
    | none => false
    | some l => decide (num l.configuration.address = yiaddr)
  | _ => false

/-- The effect lemma of `Client::ack_for`. -/
theorem ack_for_eq (c : Client B M O Q V W S) (yiaddr : U32) :
    Client.ack_for asRef cl inst c yiaddr = ok (ackForOf c yiaddr) := by
  unfold Client.ack_for ackForOf
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  cases c.phase <;> (try rfl) <;>
    first
    | (cases c.chosen <;> rfl)
    | (cases c.lease <;> rfl)
    | (cases c.remembered <;> rfl)

end DhcpEffect

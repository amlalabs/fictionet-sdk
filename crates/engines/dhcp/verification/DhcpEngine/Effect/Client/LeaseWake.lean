import FictionetEngineDhcp.Groups.moment
import DhcpEngine.Effect.Client.Moment
import Wakes
import FictionetEngineDhcp.Groups.Client_lease_wake

/-! # `Client::lease_wake`, the one place proofs read it

Form: one equation lemma (`lease_wake_eq`), since the call always answers.

`lease_wake` answers `leaseWakeOf`: the lease moments the client waits for,
by phase. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.lease_wake`. -/
def leaseWakeOf (c : Client B M V D W S OFFERS OUT) : Option U64 :=
  match c.lease with
  | none => none
  | some l =>
    match c.phase with
    | .Bound => Machines.earliest (Machines.earliest l.expires l.t2) l.t1
    | .Renewing => Machines.earliest l.expires l.t2
    | _ => l.expires

theorem lease_wake_eq (c : Client B M V D W S OFFERS OUT) :
    Client.lease_wake asRef cl inst c = ok (leaseWakeOf c) := by
  have he := Machines.earliest_spec
  unfold Client.lease_wake leaseWakeOf
  cases c.lease with
  | none => rfl
  | some l => cases c.phase <;> simp [he, moment_eq]

end DhcpClientTimers

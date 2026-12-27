import FictionetEngineDhcp.Groups.moment
import DhcpEngine.Effect.Client.Moment
import Wakes
import FictionetEngineDhcp.Groups.Client_idle_wake

/-! # `Client::idle_wake`, the one place proofs read it

Form: one equation lemma (`idle_wake_eq`), since the call always answers.

`idle_wake` answers `idleWakeOf`: the exchange moments the client waits
for, by phase. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.idle_wake`. -/
def idleWakeOf (c : Client B M V D W S OFFERS OUT) : Option U64 :=
  match c.phase with
  | .Selecting =>
    if c.offer_count > 0#usize then Machines.earliest c.choose_at c.next_at else c.next_at
  | .Bound | .Informed | .Stopped => none
  | _ => c.next_at

theorem idle_wake_eq (c : Client B M V D W S OFFERS OUT) :
    Client.idle_wake asRef cl inst c = ok (idleWakeOf c) := by
  have he := Machines.earliest_spec
  unfold Client.idle_wake idleWakeOf
  cases c.phase <;> simp [he, moment_eq]
  split <;> simp

end DhcpClientTimers

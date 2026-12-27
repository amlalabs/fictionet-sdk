import FictionetEngineDhcp.Groups.moment
import DhcpEngine.Effect.Client.LeaseWake
import DhcpEngine.Effect.Client.IdleWake
import FictionetEngineDhcp.Groups.Client_wake

/-! # `Client::wake`, the one place proofs read it

Form: one equation lemma (`wake_eq`), since the call always answers.

`wake` answers `wakeOf`: the earliest moment the client waits for
(`wake_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.wake`. -/
def wakeOf (c : Client B M V D W S OFFERS OUT) : Option U64 :=
  match c.candidate with
  | none => Machines.earliest (leaseWakeOf c) (idleWakeOf c)
  | some l => Machines.earliest (leaseWakeOf c) l.expires

theorem wake_eq (c : Client B M V D W S OFFERS OUT) :
    Client.wake asRef cl inst c = ok (wakeOf c) := by
  have he := Machines.earliest_spec
  unfold Client.wake wakeOf
  rw [lease_wake_eq, bind_ok]
  cases c.candidate with
  | none =>
    simp only [idle_wake_eq, bind_ok, he]
    cases Machines.earliest (leaseWakeOf c) (idleWakeOf c) <;> rfl
  | some l =>
    simp only [bind_ok, he, moment_eq]
    cases Machines.earliest (leaseWakeOf c) l.expires <;> rfl

end DhcpClientTimers

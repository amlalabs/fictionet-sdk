import FictionetEngineDhcp.Groups.moment
import DhcpEngine.Effect.Client.LeaseWake
import DhcpEngine.Effect.Client.IdleWake
import FictionetEngineDhcp.Groups.Client_wake

/-! # `Client::wake`, the one place proofs read it

Form: one equation lemma (`wake_eq`), since the call always answers.

`wakeOf` is local. `wake` adds the opening time and answers none if
the earliest moment is beyond the caller's clock. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The next local deadline. -/
def wakeOf (c : Client B M O Q V W S) : Option U64 :=
  match c.candidate with
  | none => Machines.earliest (leaseWakeOf c) (idleWakeOf c)
  | some l => Machines.earliest (leaseWakeOf c) l.expires

theorem wake_eq (c : Client B M O Q V W S) :
    Client.wake asRef cl inst c = ok ((wakeOf c).bind (U64.checked_add c.config.opened)) := by
  have he := Machines.earliest_spec
  unfold Client.wake wakeOf
  rw [lease_wake_eq, bind_ok]
  cases c.candidate with
  | none =>
    simp only [idle_wake_eq, bind_ok, he]
    cases Machines.earliest (leaseWakeOf c) (idleWakeOf c)
    · rfl
    · rename_i w
      simp only [Option.bind_some, lift]
      cases U64.checked_add c.config.opened w <;> rw [bind_ok]
  | some l =>
    simp only [bind_ok, he, moment_eq]
    cases Machines.earliest (leaseWakeOf c) l.expires
    · rfl
    · rename_i w
      simp only [Option.bind_some, lift]
      cases U64.checked_add c.config.opened w <;> rw [bind_ok]

end DhcpClientTimers

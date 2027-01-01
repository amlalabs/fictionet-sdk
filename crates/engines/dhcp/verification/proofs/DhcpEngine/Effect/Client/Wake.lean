import Millis
import DhcpEngine.Effect.Client.LeaseWake
import DhcpEngine.Effect.Client.IdleWake
import FictionetEngineDhcp.Groups.Client_wake

/-! # `Client::wake`, the one place proofs read it

Form: one outcome (`wake_spec`), since the call always answers.

`wakeOf` is local and in milliseconds. `wake` adds the opening time, and is the last moment of the
caller's clock where the sum is past it. -/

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

theorem wake_spec (c : Client B M O Q V W S) :
    ∃ wake, Client.wake asRef cl inst c = ok wake ∧ wake.map (·.micros.val) =
      (wakeOf c).map fun w => min ((c.config.opened_ms.val + w.val) * 1000) U64.max := by
  have first : Client.wake asRef cl inst c = (do
      match wakeOf c with
      | none => ok none
      | some w =>
        let t ← fictionet_core.Time.from_millis
          (core.num.U64.saturating_add c.config.opened_ms w)
        ok (some t)) := by
    unfold Client.wake wakeOf
    rw [lease_wake_eq, bind_ok]
    cases c.candidate <;> simp only [idle_wake_eq, earlier_eq, bind_ok, lift] <;> split <;> simp_all
  rw [first]
  cases wakeOf c with
  | none => exact ⟨none, rfl, rfl⟩
  | some w =>
    obtain ⟨t, run, value⟩ :=
      Machines.from_millis_spec (core.num.U64.saturating_add c.config.opened_ms w)
    refine ⟨some t, by simp [run], ?_⟩
    simp only [Option.map_some, value, Library.u64_saturating_add_val]
    exact congrArg some (by omega)

end DhcpClientTimers

import StackProofs.Top.Accept.WakesForDeadlines

/-! # The wake both calls answer from is no later than Link's and IP's own

The stack selects a wake no later than any layer's (`PublicWakeSelected`). So what a layer's own wake
comes before, the answer of `poll_at` and `poll_delay` comes before too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- The selected wake is at most Link's and at most IP's. -/
theorem selected_le_lower {p : PublicProfile} {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    {wake link ip : U64}
    (selected : PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake)
    (linkRun : p.link.takes.LayerInst.wake state.ifaceState.stack.link = ok link)
    (ipRun : (StackDriven.Prepare.ipTakes p.ip).LayerInst.wake state.ifaceState.stack.ip = ok ip) :
    wake.val ≤ link.val ∧ wake.val ≤ ip.val := by
  obtain ⟨_, _, -, -, run, least⟩ := reached.lower_wake linkRun ipRun
  obtain ⟨lower, _, _, _, lowerRun, -, -, -, -, value⟩ := selected
  obtain rfl := Library.ok_inj (lowerRun.symm.trans run)
  split at least <;> omega

variable {last wake : U64} {asked : fictionet_core.Time} {due : Option fictionet_core.Time} {delay : Option core.time.Duration}

/-- The answer read from a wake no later than `w` is before every time `w` is before. -/
theorem before_under (read : PublicWakeAnswer last asked wake due delay) {w : U64} (le : wake.val ≤ w.val)
    {t : Nat} (early : w.val ≠ U64.max ∧ w.val < t) :
    Before (readMicros last asked) (due.map (·.micros.val)) t := by
  have less : wake.val < t := Nat.lt_of_le_of_lt le early.2
  have bound : w.val ≤ U64.max := by scalar_tac
  have small : instantMicros wake ≤ wake.val * 1000 := min_le_left _ _
  cases read with
  | never isMax =>
    have top : wake.val = U64.max := by rw [isMax]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    omega
  | @dueNow at_ _ _ _ same _ => exact ⟨at_.micros.val, rfl, by split <;> omega⟩
  | @future at_ _ _ later same _ => exact ⟨at_.micros.val, rfl, by split <;> omega⟩

end StackAcceptJoin

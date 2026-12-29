import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollNativeLowerFrame

/-! # Reading a list of calls along a native run that returned -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The goal takes the same call as the hypothesis, and goes on with its answer. -/
macro "follow " h:ident : tactic => `(tactic|
  (first
    | rw [$h:ident]
    | (dsimp only; rw [$h:ident])
    | (have raw := $h; dsimp only at raw; rw [raw]; clear raw)
    | (have raw := $h; dsimp only at raw ⊢; rw [raw]; clear raw)
   try simp only [bind_ok, uncurry_apply_pair]))

theorem stack_sync_link_due_keeps {a b : stackOn! lm im} (run : Stack.sync_link_due lm.mem im.mem a = ok b) :
    b.ip = a.ip ∧ b.last_now = a.last_now := by
  rw [StackEffect.sync_link_due_eq] at run
  split at run <;> (cases Library.ok_inj run; exact ⟨rfl, rfl⟩)

end StackGlue.Poll

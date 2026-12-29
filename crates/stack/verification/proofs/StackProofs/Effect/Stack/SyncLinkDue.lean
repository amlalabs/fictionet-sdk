import StackProofs.Acceptance.OnMemory
import Library
import FictionetStack.Groups.Stack_sync_link_due
import FictionetLayerIp.Groups.routes_ROUTES

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {R MB : Usize}

theorem sync_link_due_eq (self : stackOn! lm R MB) :
    Stack.sync_link_due lm.mem self = (
  do
    if self.link.due < self.link.arp_due
    then ok { self with link_due := self.link.due }
    else ok { self with link_due := self.link.arp_due }) := by
  rfl

/-- The stack notes when the link is next due: the earlier of its two deadlines. -/
theorem sync_link_due_run (s : stackOn! lm R MB) :
    Stack.sync_link_due lm.mem s =
      ok { s with link_due := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due } := by
  rw [sync_link_due_eq]; split <;> rfl

/-- The note changes neither layer nor the clock. -/
theorem sync_link_due_frame {s s' : stackOn! lm R MB}
    (h : Stack.sync_link_due lm.mem s = ok s') :
    s'.link = s.link ∧ s'.ip = s.ip ∧ s'.last_now = s.last_now := by
  rw [sync_link_due_eq] at h
  split_ifs at h <;> (cases Library.ok_inj h; exact ⟨rfl, rfl, rfl⟩)

end StackEffect

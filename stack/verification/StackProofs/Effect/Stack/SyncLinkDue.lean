import FictionetStack.Groups.Stack_sync_link_due
import FictionetLayerIp.Groups.routes_ROUTES

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem sync_link_due_eq (self : Stack R MB) :
    Stack.sync_link_due self = (
  do
    if self.link.due < self.link.arp_due
    then ok { self with link_due := self.link.due }
    else ok { self with link_due := self.link.arp_due }) := by
  rfl

/-- The stack notes when the link is next due: the earlier of its two deadlines. -/
theorem sync_link_due_run (s : Stack R MB) :
    Stack.sync_link_due s =
      ok { s with link_due := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due } := by
  rw [sync_link_due_eq]; split <;> rfl

end StackEffect

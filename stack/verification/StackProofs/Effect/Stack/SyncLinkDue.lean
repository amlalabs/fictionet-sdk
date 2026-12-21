import FictionetStack.Groups.IpArena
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

end StackEffect

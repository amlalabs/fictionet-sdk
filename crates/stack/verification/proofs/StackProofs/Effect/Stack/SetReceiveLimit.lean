import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_set_receive_limit
import LinkLayer.Top.ReceiveLimit

/-! # `Stack::set_receive_limit` -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- `Stack::set_receive_limit` stores the limit in Link and changes nothing else. -/
theorem set_receive_limit_eq (s : stackOn! lm im) (limit : Usize) :
    Stack.set_receive_limit lm.mem im.mem s limit = ok { s with link := { s.link with receive_limit := limit } } := by
  unfold Stack.set_receive_limit
  rw [LinkLayerTop.set_receive_limit_eq, Std.bind_ok]

/-- The limit a stack has, set again. -/
theorem set_receive_limit_kept (s : stackOn! lm im) : Stack.set_receive_limit lm.mem im.mem s s.link.receive_limit = ok s :=
  set_receive_limit_eq s _

end StackEffect

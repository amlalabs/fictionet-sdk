import FictionetStack.Groups.tx_Stack_has_ip_owed

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem has_ip_owed_eq (self : Stack R MB) :
    tx.Stack.has_ip_owed self = (do
  if self.ip.host.icmp.len > 0#usize
  then let b ← tx.Stack.ip_head_waits_on_link self
       ok (¬ b)
  else ok false
  ) := by
  rfl

end StackEffect.Tx

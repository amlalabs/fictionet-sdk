import StackProofs.Acceptance.OnMemory
import StackWork.Loops.ConfigureRequests
import LinkWork.AddressWithdraw

/-! # Work of configured IPv4 withdrawal -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

theorem Stack.configure_ipv4_withdraw_work (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (link : lm.State) :
    Bounded (Stack.configure_loop0 lm.mem addrs limit link 0#usize)
      (link.addresses_len.val *
        (3 + limit.val + fictionet_layer_link.Counted.Link.withdraw4Work link.owed_len.val)) :=
  Stack.configure_loop0_work addrs limit link 0#usize (fun next => next.owed_len.val ≤ link.owed_len.val) _
    (fun next address fewer =>
      fictionet_layer_link.Counted.Link.withdraw4_configured_work next address _ fewer)
    (fun next at_ address after cost fewer active held run =>
      have both := fictionet_layer_link.Counted.Link.withdraw_address_decreases next at_ address after cost
        active held run
      ⟨both.2.trans fewer, both.1⟩)
    (le_refl _)

end fictionet_stack.Counted

import StackProofs.Acceptance.OnMemory
import StackWork.Loops.ConfigureRequests
import LinkWork.AddressWithdraw

/-! # Work of configured IPv4 withdrawal -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

theorem Stack.configure_ipv4_withdraw_work {im : IpMemory} (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (link : lm.State) :
    Bounded (Stack.configure_loop0 lm.mem im.mem addrs limit link 0#usize)
      (link.addresses_len.val *
        (4 + limit.val + fictionet_layer_link.Counted.Link.withdraw4Work
          link.owed_len.val link.neighbours.val.length)) :=
  Stack.configure_loop0_work addrs limit link 0#usize 
    (fun next => next.owed_len.val ≤ link.owed_len.val ∧ next.neighbours = link.neighbours) _
    (fun next address held => held.2 ▸
      fictionet_layer_link.Counted.Link.withdraw4_configured_work next address _ held.1)
    (fun next at_ address after cost before active held run =>
      have both := fictionet_layer_link.Counted.Link.withdraw_address_decreases next at_ address after cost
        active held run
      have frame := LinkAddress4.address4_frame lm.mem
        ((fictionet_layer_link.Counted.Link.address4.erase lm.mem next (.Withdraw address) after).mpr ⟨cost, run⟩)
      ⟨⟨both.2.trans before.1, by rw [frame]; exact before.2⟩, both.1⟩)
    ⟨le_refl _, rfl⟩

end fictionet_stack.Counted

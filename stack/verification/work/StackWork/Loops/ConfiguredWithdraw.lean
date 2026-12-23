import StackWork.Loops.ConfigureRequests
import LinkWork.AddressWithdraw

/-! # Work of configured IPv4 withdrawal -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem Stack.configure_ipv4_withdraw_work (link : ArrayLink) (kept : Usize) :
    Bounded (Stack.configure_loop0 link kept)
      (link.addresses_len.val * (1 + (13 + (1 +
        (fictionet_layer_link.Counted.Link.neighbours_len.cost + 8 *
          (2 + fictionet_layer_link.Counted.spaced_from.cost +
            fictionet_layer_link.Counted.Link.ready_at.cost)))))) := by
  exact Stack.configure_loop0_work link kept _
    fictionet_layer_link.Counted.Link.withdraw4_configured_work
    fun link address => fictionet_layer_link.Counted.Link.withdraw_held_address_decreases link address kept

end fictionet_stack.Counted

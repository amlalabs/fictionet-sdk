import StackWork.Loops.ConfigureRequests
import LinkWork.AddressWithdraw

/-! # Work of configured IPv4 withdrawal -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem Stack.configure_ipv4_withdraw_work (link : ArrayLink) :
    Bounded (Stack.configure_loop0 link)
      (link.addresses_len.val * (1 + (13 + (1 +
        (fictionet_layer_link.Counted.Link.neighbours_len.cost + 8 *
          (2 + fictionet_layer_link.Counted.spaced_from.cost +
            fictionet_layer_link.Counted.Link.ready_at.cost)))))) := by
  exact Stack.configure_loop0_work link _
    fictionet_layer_link.Counted.Link.withdraw4_configured_work
    fictionet_layer_link.Counted.Link.withdraw_first_address_decreases

end fictionet_stack.Counted

import StackWork.Loops.ConfigureRequests
import LinkWork.AddressSixCalls

/-! # Work of withdrawing held IPv6 addresses from configured storage -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private def configured (link : ArrayLink) : Prop :=
  link.owed_start.val < 8 ∧ link.owed_len.val ≤ 8 ∧ link.nd.own_len.val ≤ 4

private noncomputable def withdrawWork : Nat :=
  1 + (1 + ((2 + 8 * (9 + 3 * 8)) + (1 + (8 + (12 + (1 +
    (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + (4 + 2 +
      8 * (1 + fictionet_layer_link.Counted.discovery.Link.ns_ready_at.cost +
        fictionet_layer_link.Counted.discovery.active_at.cost) + 2))))))))))

theorem Stack.configure_ipv6_withdraw_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : ArrayLink) (at_ : Usize)
    (start : link.owed_start.val < 8) (len : link.owed_len.val ≤ 8)
    (own : link.nd.own_len.val ≤ 4) :
    Bounded (Stack.configure_loop3 addrs now limit link at_)
      ((link.nd.own_len.val - at_.val) * (3 + limit.val + withdrawWork)) := by
  apply Stack.configure_loop3_work addrs now limit link at_ configured withdrawWork
    ?_ ?_ ⟨start, len, own⟩
  · intro link address held
    exact fictionet_layer_link.Counted.discovery.Link.request_withdraw_configured_work
      link now address 8 held.2.1
  · intro link index own next count valid active held run
    obtain ⟨start', len', own', dec⟩ :=
      fictionet_layer_link.Counted.discovery.Link.request_withdraw_progress
        link now index own next count valid.1 valid.2.1 valid.2.2 active held run
    exact ⟨⟨start', len', own'⟩, dec⟩

end fictionet_stack.Counted

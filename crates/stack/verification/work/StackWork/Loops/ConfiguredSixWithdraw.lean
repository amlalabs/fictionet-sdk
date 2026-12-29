import StackProofs.Acceptance.OnMemory
import StackWork.Loops.ConfigureRequests
import LinkWork.AddressSixCalls

/-! # Work of withdrawing held IPv6 addresses from configured storage -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private def configured (places : Nat) (link : lm.State) : Prop :=
  link.owed_start.val < 8 ∧ link.owed_len.val ≤ 8 ∧ link.nd.own_len.val ≤ 4 ∧ link.nd.cache.val.length = places

/-- The work of withdrawing one address with `places` places in the Neighbor Cache. -/
private noncomputable def withdrawWork (places : Nat) : Nat :=
  1 + (1 + ((2 + 8 * (9 + 3 * 8)) + (1 + (8 + (12 +
    (1 + fictionet_layer_link.Counted.discovery.Link.configured_due_cost places))))))

theorem Stack.configure_ipv6_withdraw_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : lm.State) (at_ : Usize)
    (start : link.owed_start.val < 8) (len : link.owed_len.val ≤ 8)
    (own : link.nd.own_len.val ≤ 4) :
    Bounded (Stack.configure_loop2 lm.mem addrs now limit link at_)
      ((link.nd.own_len.val - at_.val) * (4 + limit.val + withdrawWork link.nd.cache.val.length)) := by
  apply Stack.configure_loop2_work addrs now limit link at_ (configured link.nd.cache.val.length)
    (withdrawWork link.nd.cache.val.length) ?_ ?_ ⟨start, len, own, rfl⟩
  · intro link address held
    rw [← held.2.2.2]
    exact fictionet_layer_link.Counted.discovery.Link.request_withdraw_configured_work
      link now address 8 held.2.1
  · intro link index own next count valid active held run
    obtain ⟨start', len', own', dec⟩ :=
      fictionet_layer_link.Counted.discovery.Link.request_withdraw_progress
        link now index own next count valid.1 valid.2.1 valid.2.2.1 active held run
    have places := request_places ⟨count, run⟩
    exact ⟨⟨start', len', own', places.trans valid.2.2.2⟩, dec⟩

end fictionet_stack.Counted

import StackWork.Loops.ConfigureRequests
import LinkWork.AddressSixInstallFrame

/-! # Work of installing IPv6 addresses with configured ring storage -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private def configuredRing (link : ArrayLink) : Prop :=
  link.owed_start.val < 8 ∧ link.owed_len.val ≤ 8

theorem Stack.configure_ipv6_install_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : ArrayLink) (at_ : Usize)
    (start : link.owed_start.val < 8) (len : link.owed_len.val ≤ 8) :
    Bounded (Stack.configure_loop2 addrs now limit link at_)
      ((limit.val - at_.val) * (1 + (1 +
        fictionet_layer_link.Counted.discovery.Link.configured_install_cost 8))) := by
  apply Stack.configure_loop2_valid_work addrs now limit link at_ configuredRing
    (1 + fictionet_layer_link.Counted.discovery.Link.configured_install_cost 8)
    ?_ ?_ ⟨start, len⟩
  · intro link address held
    exact fictionet_layer_link.Counted.discovery.Link.request_install_configured_work
      link now address false 8 held.2
  · intro link address next count held run
    obtain ⟨start', len'⟩ := fictionet_layer_link.Counted.discovery.Link.request_install_ring_keeps
      link now address false next count held.1 held.2 run
    exact ⟨start', Nat.le_trans len' held.2⟩

end fictionet_stack.Counted

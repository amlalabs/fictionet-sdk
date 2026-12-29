import StackProofs.Acceptance.OnMemory
import StackWork.Loops.ConfigureRequests
import StackWork.Loops.AbsentInstall
import LinkWork.AddressSixInstallFrame

/-! # Work of installing IPv6 addresses with configured ring storage -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private def configuredRing (link : lm.State) : Prop :=
  link.owed_start.val < 8 ∧ link.owed_len.val ≤ 8

theorem Stack.configure_ipv6_install_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : lm.State) (at_ : Usize)
    (start : link.owed_start.val < 8) (len : link.owed_len.val ≤ 8) :
    Bounded (Stack.configure_loop3 lm.mem addrs now limit link at_)
      ((limit.val - at_.val) * (1 + (1 +
        fictionet_layer_link.Counted.discovery.Link.configured_install_cost 8))) := by
  have loop := Stack.configure_loop3_valid_work addrs now limit link at_ configuredRing
    (1 + fictionet_layer_link.Counted.discovery.Link.absent_install_cost 8)
    (fun link address held absent =>
      fictionet_layer_link.Counted.discovery.Link.request_install_absent_work
        link now address false 8 held.1 held.2 held.2 absent)
    (fun link address next count held run => by
      obtain ⟨start', len'⟩ :=
        fictionet_layer_link.Counted.discovery.Link.request_install_ring_keeps
          link now address false next count held.1 held.2 run
      exact ⟨start', Nat.le_trans len' held.2⟩)
    ⟨start, len⟩
  apply loop.mono
  apply Nat.mul_le_mul_left
  have fits := fictionet_layer_link.Counted.discovery.Link.absent_install_cost_fits 8
  omega

end fictionet_stack.Counted

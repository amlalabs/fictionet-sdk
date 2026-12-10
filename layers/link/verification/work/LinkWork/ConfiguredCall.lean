import LinkWork.AddressWithdraw
import LinkWork.ReportQuery

/-! # Work composition for the link control entrance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private noncomputable def ipv4Work : Nat :=
  13 + (1 + (Link.neighbours_len.cost + 8 * (2 + spaced_from.cost + Link.ready_at.cost)))

theorem Link.address4_configured_work (self : ArrayLink)
    (request : fictionet_interface_packets.Address4Request) :
    Bounded (Link.address4 Mem self request) ipv4Work := by
  cases request with
  | Install address =>
    apply (Link.install4_configured_work self address).mono
    unfold ipv4Work
    omega
  | Withdraw address => exact Link.withdraw4_configured_work self address

theorem Link.call_configured_work (self : ArrayLink) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (A C : Nat)
    (requestCost : ∀ self now request, Bounded (discovery.Link.request Mem self now request) A)
    (confirmCost : ∀ self now confirm, Bounded (discovery.Link.confirm6 Mem self now confirm) C) :
    Bounded (Link.call Mem self now call)
      (1 + (Link.advance.cost + (ipv4Work + A + C + 10 + discovery.Link.parameters.cost))) := by
  unfold Link.call
  apply Bounded.bind_tick
  apply Bounded.bind (Link.advance.bounded Mem self now)
  intro next
  have ipv4 := Link.address4_configured_work next
  have report := address_report_work next
  cases call <;> bound_done_split

end fictionet_layer_link.Counted

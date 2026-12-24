import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeUnifiedIpOrigin

/-! # A record without an IPv6 packet has only covered events -/

open Aeneas.Std
open fictionet_layer_ip fictionet_interface_packets
open Machines Machines.Calls IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

/-- An IPv6 packet the link sent up, which IP took. -/
def packet6 : IpEv → Bool
  | .below (.Packet (.Ipv6 _ _)) => true
  | _ => false

/-- **When no IPv6 packet has come, every event of the record is covered.** -/
theorem covered_without6 {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (none6 : h.any packet6 = false) : ∀ e ∈ l, CoveredEvent c₀ e := by
  intro e member ev p known judges
  obtain ⟨_, _, came⟩ := ipNativeRouted_kept_six_from_below kept member known
    (by cases ev <;> first | rfl | cases judges)
  exact (List.any_eq_false.mp none6 _ came rfl).elim

#print axioms covered_without6

end StackGlue.Poll

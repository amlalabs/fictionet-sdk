import LinkLayer.Top.Known
import NetProofs.Lemmas.Calls.Stands
import NetProofs.Top.Network.Neighbour.Taught
import StackProofs.Top.Accept.LinkKeeps

/-! # After `Net::learn_neighbor` a send to the neighbour goes to its link address -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- `NeighbourMeetsItsUse.known` for the call that runs. -/
theorem neighbour_known (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress) (reached : Reached n)
    (ran : nativeNetwork.learnNeighbor p n address link = ok next) (ethernet : n.iface.core.stack.link.medium = .Ethernet)
    (one : OfStation n (number4 address.octets)) (place : HasPlace n (number4 address.octets))
    (unknown : linkOf n (number4 address.octets) = ok none) :
    linkOf next (number4 address.octets) = ok (some link) := by
  obtain ⟨_, _, _, _, _, _, stood⟩ := reached.standing
  obtain ⟨_, taught, after⟩ := neighbour_taught ran
  obtain ⟨_, _, _, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran taught
  have soon : n.iface.core.stack.last_now.val < U64.max := by
    have most : n.iface.core.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := stood.with_.reached.lower.maxTime
    rw [max_instant_ms_val] at most
    scalar_tac
  unfold linkOf
  rw [after]
  refine LinkLayerTop.LinkCalled.now_known stood.link.called learned ?_ unknown place
    (stood.with_.reached.link_keeps ethernet) soon
  rintro (group | all | ⟨_, directed⟩)
  · exact one.1 group
  · exact one.2.1 all
  · exact one.2.2 directed

#print axioms neighbour_known

end NetAccept

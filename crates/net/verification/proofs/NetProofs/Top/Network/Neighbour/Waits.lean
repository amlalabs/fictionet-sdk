import IpLayer.Top.NothingDeferred
import NetProofs.Top.Network.Neighbour.Taught
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.SocketDispatch
import TcpLayer.Top.Wake.NothingDeferred
import UdpLayer.Top.NothingDeferred

/-! # After `Net::learn_neighbor` nothing waits for a link address -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- `NeighbourMeetsItsUse.waits` for the call that runs. -/
theorem neighbour_waits (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress) (ran : nativeNetwork.learnNeighbor p n address link = ok next) :
    NothingWaits next := by
  obtain ⟨_, taught, after⟩ := neighbour_taught ran
  obtain ⟨_, _, _, -, ip, heard, rfl⟩ := StackEffect.learn_neighbour4_ran taught
  obtain ⟨_, _, tcp, udp, sockets⟩ := StackEffect.socket_unblocked_ran heard
  rw [StackGlue.socket_udp_unblock_eq] at udp
  obtain ⟨_, told, rest⟩ := Library.bind_ok_inv udp
  obtain rfl := Library.ok_inj rest
  constructor
  · rw [after]
    exact IpLayerTop.nothing_deferred ip
  · rw [sockets]
    exact TcpLayerTop.nothing_deferred tcp
  · rw [sockets]
    exact UdpLayerTop.nothing_deferred told

#print axioms neighbour_waits

end NetAccept

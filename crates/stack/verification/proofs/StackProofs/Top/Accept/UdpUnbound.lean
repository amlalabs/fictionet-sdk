import StackProofs.Effect.Sockets.UdpQueueLengths
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Glue.PollPublicUdpBindTable

/-! # A socket without a port may take one

A bind asks that the socket has no port and that its queues have room. A socket the program holds has room, so a bind
refuses it only for its port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {read : p.Iface} {copied : p.UdpTable} {slot : Usize}
  {row : fictionet_layer_udp.Socket p.U p.P}

theorem StandsWith.udp_unbound (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (table : UdpBindTable before read copied)
    (selected : sockets.udp.UdpSockets.row_of p.udp copied handle = ok (.Ok slot))
    (there : (udpRowsOf p.udp).row copied.udp.rows slot = ok (some row)) (free : row.port = 0#u16) :
    UdpLayerSim.Unbound (udpMemOf p.udp) row := by
  obtain ⟨_, _, at_⟩ := udp_socket_there stands.reached ((table.row_of handle).symm.trans selected)
  obtain ⟨_, again, same_⟩ := table.aged.steady.sizes p.storage.udpLayer at_.rowAt
  cases Library.ok_inj (there.symm.trans again)
  have mine := stands.program.udp_held minted at_
  exact StackEffect.UdpHasQueues.unbound ((stands.sizes.udpSockets handle mine slot _ at_.place at_.rowAt).same_ same_)
    (stands.sizes.udpRoom handle mine) free

end StackAccept

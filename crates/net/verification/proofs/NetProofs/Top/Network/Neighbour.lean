import NetProofs.Top.Network.DueByNow
import NetProofs.Top.Network.Neighbour.Known
import NetProofs.Top.Network.Neighbour.Waits
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.UdpStatusBusy
import TcpLayer.Top.Wake.Prepared

/-! # `Net::learn_neighbor` meets its use

What waited for the link address may go, so with something to send the stack's wake is not past its clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p} {address : fictionet_net.core.net.ip_addr.Ipv4Addr}
  {link : fictionet_net.address.EthernetAddress}

/-- After the call the network still stands, and its next call returns. -/
private theorem neighbour_stands (reached : Reached n) (ran : nativeNetwork.learnNeighbor p n address link = ok next) :
    Standing next ∧ ∃ dev : p.D, Live (stateOf next dev) := by
  obtain ⟨dev, live⟩ := reached.live
  have call : PublicCall p (stateOf n dev) (stateOf next dev) := .learnNeighbour4 _ link _ _ (neighbour_call ran)
  exact ⟨reached.standing.step call, dev, live.step call⟩

/-- `NeighbourMeetsItsUse.due` for the call that runs. -/
private theorem neighbour_due (h : sockets.UdpHandle) (status : sockets.udp.UdpStatus) (now : time.Instant) (reached : Reached n)
    (ran : nativeNetwork.learnNeighbor p n address link = ok next)
    (read : sockets.udp_calls.UdpSockets.status p.udp next.sockets.udp h = ok (.Ok status)) (queued : 0 < status.send_queue.val)
    (after : next.iface.core.now.micros.val ≤ now.micros.val) :
    ∃ due left, nativeNetwork.pollAt p next now = ok (some due, left) ∧ due.micros.val ≤ max now.micros.val 0 := by
  obtain ⟨⟨_, _, _, _, _, _, stood⟩, live⟩ := neighbour_stands reached ran
  exact due_by_now stood live (fun _ _ inTime => (inTime.at_once stood.with_.reached stood.datagramPaths.waits
    (neighbour_waits p n next address link ran).udp read queued).trans_le (Nat.zero_le _)) after

/-- `NeighbourMeetsItsUse.segment` for the call that runs. -/
private theorem neighbour_segment (now : time.Instant) (reached : Reached n)
    (ran : nativeNetwork.learnNeighbor p n address link = ok next)
    (waits : ∃ heard unit left, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok heard ∧
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        p.tcp.fictionet_layer_tcpmemoryMemoryInst heard n.iface.core.stack.last_now = ok (some unit, left))
    (after : next.iface.core.now.micros.val ≤ now.micros.val) :
    ∃ due left, nativeNetwork.pollAt p next now = ok (some due, left) ∧ due.micros.val ≤ max now.micros.val 0 := by
  obtain ⟨⟨_, _, _, _, _, _, stood⟩, live⟩ := neighbour_stands reached ran
  have free := (neighbour_waits p n next address link ran).tcp
  obtain ⟨_, unit, left, told, ready⟩ := waits
  obtain ⟨_, taught, core⟩ := neighbour_taught ran
  obtain ⟨_, _, _, -, -, heard, rfl⟩ := StackEffect.learn_neighbour4_ran taught
  obtain ⟨_, _, tcp, -, sockets⟩ := StackEffect.socket_unblocked_ran heard
  obtain rfl := Library.ok_inj (tcp.symm.trans told)
  have ready : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      p.tcp.fictionet_layer_tcpmemoryMemoryInst next.sockets.tcp.host next.iface.core.stack.last_now = ok (some unit, left) := by
    rw [sockets, core]; exact ready
  refine due_by_now stood live (fun wake selected _ => ?_) after
  obtain ⟨_, tcpWake, _, _, -, run, -, -, -, least⟩ := selected.layers
  have due : tcpWake.val ≤ max next.sockets.tcp.host.clock.val next.iface.core.stack.last_now.val :=
    TcpLayerTop.prepared_is_due stood.with_.reached.tcp.1 free ready run
  have clock : next.sockets.tcp.host.clock.val ≤ next.iface.core.stack.last_now.val := stood.tcp_clock
  omega

theorem neighbour_meets_its_use : NeighbourMeetsItsUse nativeNetwork where
  known := neighbour_known
  waits := neighbour_waits
  due _ _ _ _ _ := neighbour_due
  segment _ _ _ _ _ := neighbour_segment

#print axioms neighbour_meets_its_use

end NetAccept

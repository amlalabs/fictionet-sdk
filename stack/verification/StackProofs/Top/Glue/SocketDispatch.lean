import StackProofs.Top.Glue.TransportDispatch
import FictionetStack.Groups.sockets_upper_SocketSet_arrive_udp_cold
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_too_big_taken
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_unblocked
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_arrive

/-! The typed socket set's calls to the TCP and UDP transport pair. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes transportsLearns)

variable {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O)
variable (udp : sockets.UdpMemory UM UE U P D A)

/-- The layer states carried by the typed set, including their storage. -/
abbrev socketTransports (s : sockets.SocketSet TM UM TE B G C O UE U P D A) :
    upper.Transports TM UM B G C O U P D A :=
  ⟨s.tcp.host, s.udp.udp⟩

/-- Reading a path lesson gives the pair's answer and writes back both layer
states, with TCP asked first. -/
theorem socket_too_big_taken_eq (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (turn holder : layer.Turn) :
    (do
      let (lesson, next) ← sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp s
      ok (lesson, socketTransports next)) =
    (do
      let (lesson, pair) ← (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).learned
        ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩
      ok (lesson, { tcp := pair.first, udp := pair.second })) := by
  rw [← transport_too_big_taken_eq tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst (socketTransports s) turn holder]
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    upper.Transports.Insts.Fictionet_stackUpper.too_big_taken
  simp only [Std.bind_tc_eq, Std.bind_assoc, socketTransports]
  congr 1
  funext result
  obtain ⟨lesson, nextTcp⟩ := result
  cases lesson
  · simp only [Std.bind_assoc, uncurry_apply_pair]
    congr 1
    funext next
    obtain ⟨answer, nextUdp⟩ := next
    simp only [Std.bind_ok, uncurry_apply_pair]
  · simp only [Std.bind_ok, uncurry_apply_pair]

/-- The UDP shortcut for an unblocked layer writes back exactly what a call
to the layer would write back. -/
private theorem socket_udp_unblock_eq (s : sockets.udp.UdpSockets UM UE U P D A) :
    sockets.udp.UdpSockets.unblock udp s =
      (do
        let next ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
          udp.fictionet_layer_udpmemoryMemoryInst s.udp
        ok { s with udp := next }) := by
  unfold sockets.udp.UdpSockets.unblock
  split
  · rfl
  · rename_i idle
    unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    simp only [idle, Bool.false_eq_true, ite_false, Std.bind_ok]

/-- Unblocking the typed set retains the pair's complete TCP and UDP states.
Marking TCP input only changes the socket set's scheduling fields. -/
theorem socket_unblocked_eq (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (turn holder : layer.Turn) :
    (do
      let next ← sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp s
      ok (socketTransports next)) =
    (do
      let pair ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
        ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩
      ok { tcp := pair.first, udp := pair.second }) := by
  rw [← transport_unblocked_eq tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst (socketTransports s) turn holder]
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked
    sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    upper.Transports.Insts.Fictionet_stackUpper.unblocked
  simp only [Std.bind_tc_eq, Std.bind_ok, Std.bind_assoc, socket_udp_unblock_eq, socketTransports]

/-- A TCP record or a record neither transport handles gives the pair's
refusal and both full layer writebacks. -/
theorem socket_arrive_except_udp_eq (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (turn holder : layer.Turn) (now : U64) (record : _) (number : U8)
    (routed : fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok number) (notUdp : number ≠ fictionet_layer_udp.PROTOCOL) :
    (do
      let (refusal, next) ← sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp s now record
      ok (refusal, socketTransports next)) =
    (do
      let (answer, pair) ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive
        ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩ now record
      ok (arrivalRefusal answer, { tcp := pair.first, udp := pair.second })) := by
  rw [← transport_arrive_eq tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst (socketTransports s) turn holder now record]
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive
    upper.Transports.Insts.Fictionet_stackUpper.arrive
    sockets.tcp.TcpSockets.mark_input
  by_cases isTcp : number = fictionet_layer_tcp.PROTOCOL
  · simp only [routed, isTcp, ↓reduceIte, Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok,
      socketTransports]
    split
    all_goals
      simp only [Std.bind_ok]
      congr 1
      funext result
      obtain ⟨answer, nextTcp⟩ := result
      cases answer <;> simp only [Std.bind_ok, uncurry_apply_pair]
  · simp only [routed, isTcp, notUdp, ↓reduceIte, Std.bind_tc_eq, Std.bind_ok]

#print axioms socket_arrive_except_udp_eq
#print axioms socket_too_big_taken_eq
#print axioms socket_unblocked_eq

end StackGlue

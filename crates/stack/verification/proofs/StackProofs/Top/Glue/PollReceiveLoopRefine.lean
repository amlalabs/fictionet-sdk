import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.BareIngress
import StackProofs.Top.Glue.EthernetIngress

/-! # The delivery that the receive loop picks for its medium, and the calls of the socket set

On its own medium each entrance is `Stack.deliver_frame`. The calls of the socket set are those of the two
transports. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (transportsTakes transportsLearns)

variable {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-! ## Medium fast-entrance dispatch and zero-readiness refinement -/

/-- The exact frame delivery helper selected inside `receive_frames_loop`. -/
def deliverForBranch (IS_IP ACQUIRING : Bool)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (st : stackOn! lm im)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (frame : Slice U8) :
    Result (stackOn! lm im ×
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :=
  if ACQUIRING then Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) st ss frame
  else if IS_IP then Stack.deliver_frame_ip lm.mem im.mem (socketUpper tcp udp) st ss frame
  else Stack.deliver_frame_eth lm.mem im.mem (socketUpper tcp udp) st ss frame

/-- On any `(IS_IP, ACQUIRING)` branch, `deliverForBranch` equals `Stack.deliver_frame`
once non-acquiring calls match `s.stack.link.medium`. -/
theorem deliver_branch_eq (IS_IP ACQUIRING : Bool)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (st : stackOn! lm im)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (frame : Slice U8)
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → st.link.medium = .Ip) ∧ (IS_IP = false → st.link.medium = .Ethernet)) :
    deliverForBranch IS_IP ACQUIRING tcp udp st ss frame =
      Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) st ss frame := by
  unfold deliverForBranch
  cases ACQUIRING with
  | true => rfl
  | false =>
    obtain ⟨hIp, hEth⟩ := mediumOk rfl
    cases IS_IP with
    | true => exact StackGlue.deliver_frame_ip_eq (socketUpper tcp udp) st ss frame (hIp rfl)
    | false => exact StackGlue.deliver_frame_eth_eq (socketUpper tcp udp) st ss frame (hEth rfl)

/-- Pure socket-set dispatch equations (matching `SocketDispatch` /
`SocketUdpArrival`), without any caller-supplied readiness assumptions. -/
structure SocketDispatchHyp
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : ifaceOn! lm im)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) : Prop where
  unblockedEq :
    (do
      let next ← (socketUpper tcp udp).unblocked ss
      ok (socketTransports next)) =
    (do
      let pair ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          control.turn, control.chosen, control.holder⟩
      ok ⟨pair.first, pair.second⟩)
  arriveEq : ∀ record,
    (do
      let (refusal, next) ← (socketUpper tcp udp).arrive ss s.stack.last_now record
      ok (refusal, socketTransports next)) =
    (do
      let (answer, pair) ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          control.turn, control.chosen, control.holder⟩ s.stack.last_now record
      ok (StackGlue.arrivalRefusal answer, ⟨pair.first, pair.second⟩))
  tooBigEq : ∀ ss1 holder1,
    (do
      let (lesson, next) ← (socketUpper tcp udp).too_big_taken ss1
      ok (lesson, socketTransports next)) =
    (do
      let (lesson, pair) ← (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).learned
        ⟨ss1.tcp.host, fictionet_layer_tcp.PROTOCOL, ss1.udp.udp, fictionet_layer_udp.PROTOCOL,
          control.turn, control.chosen, holder1⟩
      ok (lesson, ⟨pair.first, pair.second⟩))

end StackGlue.Poll

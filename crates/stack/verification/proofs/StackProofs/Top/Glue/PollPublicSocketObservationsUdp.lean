import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpPeek
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpStatus

/-! # The public reads of a UDP socket at a public state, in both storage forms -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section
variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr

/-- One public read of a UDP socket, with its arguments, its answer and the native
call that gave it. It has one state: the native calls return no other. -/
inductive NativeUdpObservation (udp : sockets.UdpMemory UM UE U P Rows Addr) (state : State) : Type where
  | options (handle : sockets.UdpHandle) (answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.options udp state.sockets.udp handle = ok answer) :
      NativeUdpObservation udp state
  | status (handle : sockets.UdpHandle) (answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.status udp state.sockets.udp handle = ok answer) :
      NativeUdpObservation udp state
  | peek (handle : sockets.UdpHandle)
      (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.peek udp state.sockets.udp handle = ok answer) :
      NativeUdpObservation udp state
  | peekSlice (handle : sockets.UdpHandle) (out : Slice U8)
      (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (written : Slice U8)
      (ran : sockets.udp_calls.UdpSockets.peek_slice udp state.sockets.udp handle out = ok (answer, written)) :
      NativeUdpObservation udp state

end

section
variable {UM UE U P Rows Addr : Type}

end

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFill
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFillHistory

/-! # The source history over `send_room` and what its caller writes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- One `send_room` on a socket of `set`, whatever it answers, with what its caller writes. -/
theorem PublicSourceHistory.OnRows.room {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError} (initial : history.OnRows udp c₀ facts₀ n set)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp set.udp st handle len to_ written answer after)
    (length : ∀ first, answer = .Ok first → written.length = first.length) :
    history.OnRows udp c₀ facts₀ n { set with udp := after } :=
  initial.filled storage (call.filled length)

end StackGlue.Poll

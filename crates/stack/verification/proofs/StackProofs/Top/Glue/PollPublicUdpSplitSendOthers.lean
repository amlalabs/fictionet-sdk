import StackProofs.Top.Glue.PollPublicUdpSplitSendSlice
import FictionetLayerUdp.Groups.Udp_refuse
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_set_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_take_error
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice

/-! # Native calls that make no reservation

`UdpReservationsKept` of some literal calls that may come between `send_room` and
`send_written`, and what it takes to show it of another. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {P : Type}

theorem udpQueue_pop_payload {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q q' : Queue M P}
    (ran : Queue.pop refM mutM refP mutP q = ok q') : q'.payload = q.payload := by
  cases (UdpQueue.pop_effect refM mutM refP mutP q q').1 ran <;> rfl

end StackGlue.Poll

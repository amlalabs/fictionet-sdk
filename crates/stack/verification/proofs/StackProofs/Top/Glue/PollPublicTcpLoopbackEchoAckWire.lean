import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire
import StackProofs.Lemmas.StandardMessages

/-! # Native raw ACK words read from the exact emitted echo ACK frame -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- Decode the actual public echo ACK's IPv4 payload with the native raw word
reads used by the advancing ACK path. -/
theorem LoopbackTcpEchoAckPoll.wireFields
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {clientAck : Bool} {receiver peer : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {window : U16}
    (poll : LoopbackTcpEchoAckPoll ifc ss pkt clientAck receiver peer extra window)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (bytes : Slice U8) (fromFrame : bytes.val = poll.frame.val.drop 20) :
    Nonempty (LoopbackFinalAckWireFields bytes receiver.incarnation.ends.remote_port receiver.incarnation.ends.local_port
      poll.sequence poll.acknowledgment window) := by
  have length : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [fromFrame, List.length_drop, show poll.frame.val.length = 40 from poll.frameLength]
  have encoded := loopback_take_from_frame poll.frame poll.datagram _ poll.ipv4 poll.ihl poll.payload bytes fromFrame
  rw [network] at encoded
  exact loopback_ack_wire_fields_window receiver.incarnation.ends.remote_port receiver.incarnation.ends.local_port
    poll.sequence poll.acknowledgment window bytes length encoded

#print axioms LoopbackTcpEchoAckPoll.wireFields

end StackGlue.Poll

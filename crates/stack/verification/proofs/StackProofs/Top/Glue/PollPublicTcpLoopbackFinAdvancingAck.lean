import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerClose
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.InRange
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt
import StackProofs.Lemmas.StandardMessages

/-! # The actual first close ACK and the native sent-FIN ACK step -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv TcpLayerTopCloseArriveAckSyncSpec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The raw native data used to take the exact ACK emitted by the second
close poll, with the window it advertised. -/
theorem LoopbackTcpSecondClosePoll.wireFields
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {window : U16}
    (poll : LoopbackTcpSecondClosePoll ifc ss pkt receiver client extra window)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (bytes : Slice U8) (fromFrame : bytes.val = poll.frame.val.drop 20) :
    Nonempty (LoopbackFinalAckWireFields bytes receiver.incarnation.ends.remote_port
      receiver.incarnation.ends.local_port poll.sequence poll.acknowledgment window) := by
  have length : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [fromFrame, List.length_drop, show poll.frame.val.length = 40 from poll.packetLength]
  have encoded := loopback_take_from_frame poll.frame poll.datagram _ poll.ipv4 poll.ihl poll.payload bytes fromFrame
  rw [network] at encoded
  exact loopback_ack_wire_fields_window receiver.incarnation.ends.remote_port receiver.incarnation.ends.local_port
    poll.sequence poll.acknowledgment window bytes length encoded

/-- Native preconditions for accepting the exact ACK of the sole outstanding
FIN. The flight condition covers the actual configured packet records. -/
structure LoopbackFinAdvancingAckReady (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .LastAck
  fin : row.incarnation.send.fin = .Sent row.incarnation.send.una
  unitFlight : row.incarnation.send.max.val = row.incarnation.send.una.val + 1
  sendNext : row.incarnation.send.next = row.incarnation.send.max
  coldMask : ColdMaskSound row
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  flight : PlanningFlightWf (runsLaw vecTcpStorageLaws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked
    (row.incarnation.send.una.val + 1) row.incarnation.send.max.val
  issSpace : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  pastIss : row.incarnation.send.iss.val < row.incarnation.send.una.val
  maxBound : row.incarnation.send.max.val ≤ seq.LIMIT.val
  recvBound : row.incarnation.recv.next.val < seq.LIMIT.val
  shift : row.incarnation.agreed.send_shift.val ≤ 14
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rttBound : (RttProofs.tcp row.incarnation.rtt).Bounded

#print axioms LoopbackTcpSecondClosePoll.wireFields

end StackGlue.Poll

import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollTcpPrepareRows
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpLayer.Lemmas.Queue.TakeOwedRows
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.TooLargeChosen

/-! Lift finite `InterfaceOf.tcp_turn` runs from any `EgressCursor` (or from a
matched first step after an idle lower call or idle UDP primary leg) into
`TurnHistoryOutcome`, preserving exact socket writebacks, `RelatedByRows`,
`PollReach`, ordered `TxDeviceTrace`, and shared-prepare `RetryHandoff`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackGlue (tcpLayer udpLayer)
open StackDriven.Prepare (chainPrepare)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

section Framing

/-- Updating `tcp.due_at` leaves `tcp.host` and `RelatedByRows` unchanged. -/
theorem tcp_due_at_keeps_relatedByRows
    {pt : Point} (wake : U64)
    (related : RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined) :
    RelatedByRows rowOps pt.concrete.ifaceState
      { pt.concrete.sockets with tcp := { pt.concrete.sockets.tcp with due_at := wake } }
      pt.control pt.joined :=
  related

/-- `TcpSockets.egress_done` never mutates `tcp.host`, preserving `RelatedByRows`
and all non-`tcp` socket state. -/
theorem egress_done_keeps_relatedByRows_point
    {pt : Point} {active : Bool} {done : sockets.tcp.TcpSockets TM TE B G C O}
    (related : RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (swept : sockets.tcp.TcpSockets.egress_done tcp pt.concrete.sockets.tcp active = ok done) :
    done.host = pt.concrete.sockets.tcp.host ∧
    RelatedByRows rowOps pt.concrete.ifaceState
      { pt.concrete.sockets with tcp := done } pt.control pt.joined := by
  unfold sockets.tcp.TcpSockets.egress_done at swept
  split at swept
  · obtain rfl := Library.ok_inj swept
    exact ⟨rfl, related⟩
  · obtain ⟨_, -, eq⟩ := Library.bind_ok_inv swept
    obtain rfl := Library.ok_inj eq
    exact ⟨rfl, related⟩

end Framing

#print axioms tcp_due_at_keeps_relatedByRows
#print axioms egress_done_keeps_relatedByRows_point
end StackGlue.Poll

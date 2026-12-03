import TcpLayerTopHandshakeSynRecvArmListenRestore
import TcpLayerStepClock
import TcpLayerTopHandshakeSynRecvDue
import TcpLayerTopHandshakeSynRecvUnsentRoute
import TcpLayerTopHandshakeSynRecvCrossingStep
import TcpLayerTopHandshakeSynRecvKeepsAwaited
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusReturns
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopRowsInvPlusPrepareEmitDefs
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopChallengeWire
import TcpLayerTopHandshakeSynRecvGoStep
import TcpLayerTopHandshakeSynRecvSynCheck
import TcpLayerTopDataGeneralEnvTraceSyn
import TcpLayerTopHandshakeSynRecvEndNextRestoreSlot
import TcpLayerTopRowReadsFrame
import TcpLayerTopHandshakeSynRecvDuePlusSelected
import TcpLayerTopHandshakeSynRecvDuePlusUnsentQuiet

/-! # TcpLayerTopHandshakeSynRecvDuePlus: connected_synRecv_plus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowsInvPlusReturns
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-- **Full `SYN-RECEIVED` Phase 1 arrival over `TcpTopInvPlus`:** wires
`connected_synRecv_of_routes_of_tcpTopInvPlus`, `synRecv_unsent_route_plus`,
`synRecv_due_arrive_plus`, and `synRecv_crossingOffers_of_match` — eliminating
`rowReads`, `synRecvUnsentFresh`, `twStay`, `hco`, `hnc`, and `SYN-RECEIVED`
`hchallenge` completely. -/
theorem connected_synRecv_plus {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsentDue : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (dueInputs : SynRecvDuePlusInputs mem laws config key s l h now)
    (awaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (hproc : SynRecvProcArm) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hdue := synRecv_due_arrive_plus H prepare unsentDue dueInputs
  exact TcpLayerTopChallengeWire.connected_synRecv_of_routes_of_tcpTopInvPlus H prepare
    (synRecv_unsent_route_plus H prepare hdue)
    hdue
    awaited
    (fun _ _ _ hsr _ _ _ _ _ hm => synRecv_crossingOffers_of_match hsr hm)
    hproc

#print axioms connected_synRecv_plus

end TcpLayerTopHandshakeSynRecvDuePlus

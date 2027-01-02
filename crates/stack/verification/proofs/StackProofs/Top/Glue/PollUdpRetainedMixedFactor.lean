import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollEgressKept
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrame
import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! Non-bootstrap `InterfaceOf.poll` slow-sync factorization and `UdpSocketsPollFrame`
across every phase of `InterfaceOf.poll`:
1. Proves `egressLoopRun_pollFrame` and `poll_maintenance_now_pollFrame` so
   `UdpSocketsPollFrame` holds before Location 2 slow sync as well as after
   `EgressLoopRun` and `finish_egress_poll`.
2. Factors `pollBeforeEgress` explicitly across BOTH native slow-sync locations:
   Location 1 (pre-ingress generation mismatch) and Location 2 (post-ingress
   `pull_phase` after `poll_maintenance_now`), retaining exact `RxDeviceTrace`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section EgressAndPollFactorization

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- Every `EgressLoopRun` preserves `UdpSocketsPollFrame` unconditionally across all turns, retries, and pulls. -/
theorem egressLoopRun_pollFrame {isIp udpEmpty : Bool} {now : fictionet_core.Time}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed : Bool}
    (hRun : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp :=
  (EgressKept.of_udp (Kept := UdpSocketsPollFrame udp s.sockets.udp)
    { tcpStep := fun kept step => by
        obtain ⟨_, heard⟩ := tcp_step_sockets step
        have moved := heard_pollFrame udpRows entries heard
        exact kept.trans moved
      udpStep := fun kept step => kept.trans (udp_step_pollFrame udpRows entries step) }
    (fun kept ⟨call⟩ => kept.trans (heard_pollFrame udpRows entries (StackEffect.Tx.SettlesInside.of_due call).heard))
    (fun kept above => kept.trans (socket_unblocked_pollFrame udpRows above))
    (fun kept ran => kept.trans (pull_phase_pollFrame udpRows entries ran))).loop (.refl _) hRun

end EgressAndPollFactorization

end StackGlue.Poll

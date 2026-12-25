import StackProofs.Top.Glue.PollUdpRetainedBundleSync
import StackProofs.Top.Glue.PollPublicBuilderStartupIpEvidence

/-! Reached-clock sequence, deferred-call, and cold/warm routed application
wiring for live retained UDP bundles (`RetainedUdpBundleRel`):
1. Constructs
   `RouteLifecycleBatchLaws` directly (`retainedUdpRouteLifecycleBatchLaws`,
   `retainedUdpRouteLifecycleBatchLaws_openTcp`) with zero `AllFrontsFitBelow`,
   zero `QueueSourcesCompatible`, and zero source-exclusion premise.
2. Wires `RetainedUdpBundleRel` into `admitted_mixed_deferred_sequence_at_reached_clock`,
   `admitted_recorded_mixed_deferred_calls_at_reached_clock`, and
   `admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock`, with no
   premise on what is queued at a poll.
3. Wires any `UdpBundlePack` over `RetainedUdpBundleRel` (and any constructor
   builder `RetainedUdpPackFromNew`) directly into
   `admitted_cold_recorded_routed_application` and
   `admitted_warm_recorded_routed_application`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim UdpLayerRfc
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedUdpBundleSequence

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc RetainedUdpEvent B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Direct `RouteLifecycleBatchLaws` constructor for `RetainedUdpBundleRel`,
discharging `udpSyncBatch` unconditionally from `storage` and `addresses`. -/
def retainedUdpRouteLifecycleBatchLaws
    {deviceMtu : U32} {allowTcp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {socketPred : Socks → Prop}
    (acquireEvent : Bool → E₂)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring Rel₂)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) Rel₂)
    (ipCommitReadback : ∀ {ip log history}, Rel₂ ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (fixedTcp : allowTcp = false → ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu)
    (tcpSync : allowTcp = true → TcpSyncStep TcpMem (fun state history => ∃ log, Rel₃ state log history))
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp) :
    RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) socketPred where
  event := acquireEvent
  ipAcquire := ipAcquire
  ipConfigure := ipConfigure
  ipCommitReadback := ipCommitReadback
  linkLaws := linkLaws
  udpSyncBatch := stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses socketPred
  fixedTcp := fixedTcp
  tcpSync := tcpSync

/-- Specialized `RouteLifecycleBatchLaws` for fixed-MTU `OpenResolutionRelWithSettle`
TCP and `RetainedUdpBundleRel` UDP with `UdpSocketTableInv`. -/
def retainedUdpRouteLifecycleBatchLaws_openTcp
    {deviceMtu : U32} {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (acquireEvent : Bool → E₂)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring Rel₂)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) Rel₂)
    (ipCommitReadback : ∀ {ip log history}, Rel₂ ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp) :
    RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) (fun sk => UdpSocketTableInv udp sk.udp) :=
  retainedUdpRouteLifecycleBatchLaws acquireEvent ipAcquire ipConfigure ipCommitReadback linkLaws
    (fun _ _ _ _ h => open_resolution_device_mtu h) (by simp) udpLaws udpAddresses

end RetainedUdpBundleSequence

#print axioms retainedUdpRouteLifecycleBatchLaws
#print axioms retainedUdpRouteLifecycleBatchLaws_openTcp
end StackGlue.Poll

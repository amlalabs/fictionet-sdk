import StackProofs.Top.Glue.PollUdpRetainedBundleSync
import StackProofs.Top.Glue.PollPublicBuilderRoutedApplication

/-! Reached-clock sequence, deferred-call, and cold/warm routed application
wiring for live retained UDP bundles (`RetainedUdpBundleRel`):
1. Lifts `stagedUdpSyncBatchStep_of_retained` to arbitrary socket predicates
   (`stagedUdpSyncBatchStepWhenSocket_of_retained_pred`) and constructs
   `RouteLifecycleBatchLaws` directly (`retainedUdpRouteLifecycleBatchLaws`,
   `retainedUdpRouteLifecycleBatchLaws_openTcp`) with zero `AllFrontsFitBelow`,
   zero `QueueSourcesCompatible`, and zero source-exclusion premise.
2. Wires `RetainedUdpBundleRel` into `admitted_mixed_deferred_sequence_at_reached_clock`,
   `admitted_recorded_mixed_deferred_calls_at_reached_clock`, and
   `admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock` with
   unconditional poll admission (`fun _ _ => True`), eliminating
   `MixedPollSyncAdmission` completely.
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

/-- Unconditional `StagedUdpSyncBatchStepWhenSocket` over `RetainedUdpBundleRel`
for any socket-set predicate `socketPred` (such as `UdpSocketTableInv`):
needs only `StackUdpSourcesValid` and discharges all slow-sync locations with
zero `AllFrontsFitBelow`, zero `QueueSourcesCompatible`, and zero source exclusion. -/
theorem stagedUdpSyncBatchStepWhenSocket_of_retained_pred
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws UdpMem)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (socketPred : Socks → Prop) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ socketPred ss)
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) := by
  intro s ss ss' history hLower hSocket hCond hRel ran
  exact stagedUdpSyncBatchStep_of_retained storage addresses hSendFacts hLower hSocket hCond.1 hRel ran

/-- Direct `RouteLifecycleBatchLaws` constructor for `RetainedUdpBundleRel`,
discharging `udpSyncBatch` unconditionally from `storage`, `addresses`, and
`hSendFacts`. -/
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
    (udpAddresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) socketPred where
  event := acquireEvent
  ipAcquire := ipAcquire
  ipConfigure := ipConfigure
  ipCommitReadback := ipCommitReadback
  linkLaws := linkLaws
  udpSyncBatch := stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses hSendFacts socketPred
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
    (udpAddresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      (RetainedUdpBundleRel UdpMem c₀ facts₀ n) (fun sk => UdpSocketTableInv udp sk.udp) :=
  retainedUdpRouteLifecycleBatchLaws acquireEvent ipAcquire ipConfigure ipCommitReadback linkLaws
    (fun _ _ _ _ h => open_resolution_device_mtu h) (by simp) udpLaws udpAddresses hSendFacts

/-- Unconditional reached-clock replay of `PublicMixedDeferredSequence.WithPollAdmission`
(with `pollAdmission := fun _ _ => True`, eliminating `MixedPollSyncAdmission`,
`AllFrontsFitBelow`, and source exclusion) using `RetainedUdpBundleRel`. -/
theorem admitted_mixed_deferred_sequence_retained_at_reached_clock
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ (RetainedUdpBundleRel UdpMem c₀ facts₀ n) al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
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
    (fixedTcp : ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu (fun _ _ => True) before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final :=
  admitted_mixed_deferred_sequence_at_reached_clock tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf
    (retainedUdpRouteLifecycleBatchLaws acquireEvent ipAcquire ipConfigure ipCommitReadback linkLaws
      (fun _ => fixedTcp) (by simp) udpLaws udpAddresses hSendFacts)
    entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
    stateInv installedBefore calls

/-- Reached-clock replay of `NativeMixedDeferredCalls` over `RetainedUdpBundleRel`,
discharging UDP slow-sync batch laws unconditionally. -/
theorem admitted_recorded_mixed_deferred_calls_retained_at_reached_clock
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ (RetainedUdpBundleRel UdpMem c₀ facts₀ n) al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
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
    (fixedTcp : ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    ∃ ctrlOut final appliedAfter,
      calls.Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final :=
  admitted_recorded_mixed_deferred_calls_at_reached_clock tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf
    (retainedUdpRouteLifecycleBatchLaws acquireEvent ipAcquire ipConfigure ipCommitReadback linkLaws
      (fun _ => fixedTcp) (by simp) udpLaws udpAddresses hSendFacts)
    entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
    stateInv installedBefore calls

/-- Reached-clock replay of `NativeMixedDeferredCalls` followed by a completed
native closing poll over `RetainedUdpBundleRel`, discharging UDP slow-sync
unconditionally (zero `MixedPollSyncAdmission`, zero `AllFrontsFitBelow`, zero
source exclusion). -/
theorem admitted_recorded_mixed_deferred_calls_then_poll_retained_at_reached_clock
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ (RetainedUdpBundleRel UdpMem c₀ facts₀ n) al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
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
    (fixedTcp : ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before middle out : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
    (returned : iface.InterfaceOf.poll driver tcp udp middle.ifaceState timestamp middle.dev middle.sockets =
      ok (answer, out.toTuple)) :
    ∃ ctrlOut final appliedAfter,
      (calls.append (.mixed (.poll timestamp answer returned) (.nil out))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp middle out timestamp answer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final :=
  admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock tcpRows udpLaws tcpEntriesLaw tcpBufLw
    tcpBufInj tcpRingWf
    (retainedUdpRouteLifecycleBatchLaws acquireEvent ipAcquire ipConfigure ipCommitReadback linkLaws
      (fun _ => fixedTcp) (by simp) udpLaws udpAddresses hSendFacts)
    entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
    stateInv installedBefore calls returned

/-- Cold builder-order routed application wired directly to any `UdpBundlePack`
whose layer relation is `RetainedUdpBundleRel`: discharges `udpSync`
unconditionally via `stagedUdpSyncBatchStepWhenSocket_of_retained_pred`. -/
theorem admitted_cold_recorded_routed_application_retained
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {ready firstOut tailOut out : State}
    {firstTime finalTime : time.Instant} {firstAnswer finalAnswer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (linkHands : ∀ {cfg : _root_.Link.Calls.Config}, cfg.deviceMtu = s.cx.device_ip_mtu.val →
      HandsOff (fun u h => ∃ l, configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium u l h)
        (evidenceOk ipEvidence))
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true ipEvidence
      (some (fun st => Last6Fresh (liveRoutes6 st) st)))
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (udpPack : UdpBundlePack UdpMem udpState RetainedUdpEvent)
    (hRel₄ : udpPack.Rel₄ = RetainedUdpBundleRel UdpMem c₀ facts₀ n)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (acquireEvent : Bool → IpEvent)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring ipRel)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) ipRel)
    (ipCommitReadback : ∀ {ip log history}, ipRel ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipPayload : ∀ {ip log history}, ipRel ip log history → IpPayloadFitsMtu ip)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (startup : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ ready)
    (startupShape : startup.IsTcpStartup)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu firstOut tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s (withTcpMtu ss s.cx.device_ip_mtu) link)
      (some (fun st => Last6Fresh (liveRoutes6 st) st)),
    ∃ (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁) (ctrlOut : Control) (final : Layers)
      (appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (startup.append (.mixed (.poll firstTime firstAnswer first)
        (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final :=
  admitted_cold_recorded_routed_application tcpLaws udpLaws tcpEntriesLaw tcpBufInj entries cold
    linkHands ipSpec ipStart ipBoundary v6FromBelow udpPack acquireEvent ipAcquire ipConfigure
    ipCommitReadback
    (hRel₄.symm ▸ stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses hSendFacts
      (fun sk => UdpSocketTableInv udp sk.udp))
    copyValid ipPayload ipMtu startup startupShape first calls finalPoll

/-- Warm builder-order routed application wired directly to any `UdpBundlePack`
whose layer relation is `RetainedUdpBundleRel`: discharges `udpSync`
unconditionally via `stagedUdpSyncBatchStepWhenSocket_of_retained_pred`. -/
theorem admitted_warm_recorded_routed_application_retained
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {tailOut out : State} {finalTime : time.Instant} {finalAnswer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (udpLaws : UdpStorageLaws UdpMem)
    (udpAddresses : UdpAddressesLawful udp)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (linkHands : ∀ {cfg : _root_.Link.Calls.Config}, cfg.deviceMtu = s.cx.device_ip_mtu.val →
      HandsOff (fun u h => ∃ l, configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium u l h)
        (evidenceOk ipEvidence))
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true ipEvidence
      (some (fun st => Last6Fresh (liveRoutes6 st) st)))
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (udpPack : UdpBundlePack UdpMem udpState RetainedUdpEvent)
    (hRel₄ : udpPack.Rel₄ = RetainedUdpBundleRel UdpMem c₀ facts₀ n)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (acquireEvent : Bool → IpEvent)
    (ipAcquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      acquireEvent RfcFormIpReading.IpCall.acquiring ipRel)
    (ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) ipRel)
    (ipCommitReadback : ∀ {ip log history}, ipRel ip log history →
      IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      ipRel source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipPayload : ∀ {ip log history}, ipRel ip log history → IpPayloadFitsMtu ip)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss link)
      (some (fun st => Last6Fresh (liveRoutes6 st) st)),
    ∃ (linkLaws : LinkStagedClockLaws R MB linkPack.Rel₁) (ctrlOut : Control) (final : Layers)
      (appliedAfter : iface.Addressing),
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final :=
  admitted_warm_recorded_routed_application tcpLaws udpLaws tcpEntriesLaw tcpBufInj entries
    ifaceNew startTcp installed onDevice startUdp sockNew
    linkHands ipSpec ipStart ipBoundary v6FromBelow udpPack acquireEvent ipAcquire ipConfigure
    ipCommitReadback
    (hRel₄.symm ▸ stagedUdpSyncBatchStepWhenSocket_of_retained_pred udpLaws udpAddresses hSendFacts
      (fun sk => UdpSocketTableInv udp sk.udp))
    copyValid ipPayload ipMtu calls finalPoll

end RetainedUdpBundleSequence

#print axioms stagedUdpSyncBatchStepWhenSocket_of_retained_pred
#print axioms retainedUdpRouteLifecycleBatchLaws
#print axioms retainedUdpRouteLifecycleBatchLaws_openTcp
#print axioms admitted_mixed_deferred_sequence_retained_at_reached_clock
#print axioms admitted_recorded_mixed_deferred_calls_retained_at_reached_clock
#print axioms admitted_recorded_mixed_deferred_calls_then_poll_retained_at_reached_clock
#print axioms admitted_cold_recorded_routed_application_retained
#print axioms admitted_warm_recorded_routed_application_retained

end StackGlue.Poll

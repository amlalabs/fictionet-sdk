import StackProofs.Top.Glue.PollPublicRoutedMixedSequenceCore

/-! Deferred addressing and final-poll preservation for routed mixed traces. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedSequenceInduction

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
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A native mixed history with addressing updates that are staged for a later
poll. Socket operations and further requests may occur before that poll. -/
inductive PublicMixedDeferredSequence.WithPollAdmission
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (pollAdmission : State → time.Instant → Prop) : State → State → Prop where
  | nil (s : State) : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s s
  | mixed {before middle after : State}
      (call : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before middle)
      (rest : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | setAddressing {before middle after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok middle.ifaceState)
      (devEq : middle.dev = before.dev) (sockEq : middle.sockets = before.sockets)
      (rest : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after

abbrev PublicMixedDeferredSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Prop :=
  PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu
    (MixedPollSyncAdmission driver tcp udp)

inductive PublicMixedDeferredObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : PublicMixedDeferredObservations driver tcp udp s s
  | cons {before middle after : State}
      (obs : PublicMixedDeferredObservation driver tcp udp before middle)
      (rest : PublicMixedDeferredObservations driver tcp udp middle after) :
      PublicMixedDeferredObservations driver tcp udp before after

theorem PublicMixedDeferredObservations.appliedRoutesHistory
    {before after : State}
    (obs : PublicMixedDeferredObservations driver tcp udp before after)
    (applied : iface.Addressing) :
    ∃ appliedAfter, AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  induction obs generalizing applied with
  | nil s => exact ⟨applied, .nil s applied⟩
  | cons head _ ih =>
    obtain ⟨appliedMid, step⟩ := head.appliedRoutesStep (applied := applied)
    obtain ⟨appliedAfter, tail⟩ := ih appliedMid
    exact ⟨appliedAfter, .cons step tail⟩

/-- Replay all mixed and deferred calls on their original states. Each
completed poll records the native transmit trace and whether it accepted the
staged addressing, refused it, or had no update pending. -/
private theorem admitted_mixed_deferred_sequence_with_poll
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {lawSocketPred : Socks → Prop} {pollAdmission : State → time.Instant → Prop}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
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
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ lawSocketPred)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (pollReplay : ∀ {before after : State} {joined : Layers} {control : Control}
      {timestamp : time.Instant} {answer : iface.PollResult},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets control joined →
      pollAdmission before timestamp →
      iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple) →
      ∃ controlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets controlOut final)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  have replay :
      ∃ ctrlOut final, PublicMixedDeferredObservations driver tcp udp before after ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    clear installedBefore applied
    induction calls generalizing ctrl j with
    | nil s => exact ⟨ctrl, j, .nil s, stateInv⟩
    | @mixed start mid _ call _ ih =>
      have ipEq : j.lower.upper = start.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 ipEq
      obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
      have obs := public_mixed_deferred_observation_of_step bounds owed call
      obtain ⟨_, _, live, _⟩ :=
        admitted_routed_mixed_step_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
          tcpRingWf laws entries copyValid pollReplay stateInv call
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
    | @setAddressing start mid _ addressing ran devEq sockEq _ ih =>
      obtain ⟨ifaceEq, _, _, _, _, _, sameRoutes⟩ := iface_set_addressing_exact ran
      have obs : PublicMixedDeferredObservation driver tcp udp start mid :=
        .route (.setAddressing addressing) (.setAddressing addressing ifaceEq devEq sockEq sameRoutes)
      have live := deferredRoute_iface_set_addressing_step stateInv ran
      rw [← sockEq] at live
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
  obtain ⟨ctrlOut, final, obs, liveOut⟩ := replay
  obtain ⟨appliedAfter, history⟩ := obs.appliedRoutesHistory applied
  exact ⟨ctrlOut, final, appliedAfter, obs, history, history.keeps_routes_from installedBefore, liveOut⟩

/-- Replay all mixed and deferred calls on their original states. Each
completed poll records the native transmit trace and whether it accepted the
staged addressing, refused it, or had no update pending. -/
theorem admitted_mixed_deferred_sequence
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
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
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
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
      (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence driver tcp udp deviceMtu before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  refine admitted_mixed_deferred_sequence_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf lawsNoSync entries copyValid ?_ stateInv installedBefore calls
  intro start out joined control timestamp answer live syncAdm ran
  have hTrim := poll_trimmed_of_native (start := start) (out := out) ran
  obtain ⟨ctrlOut, final, _, _, liveOut, _⟩ :=
    admitted_routedMixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent live syncAdm.toTrimmed hTrim
  exact ⟨ctrlOut, final, liveOut⟩

/-- Replay all mixed and deferred calls on their original states. Each
completed poll records the native transmit trace and whether it accepted the
staged addressing, refused it, or had no update pending. -/
theorem admitted_mixed_deferred_sequence_at_reached_clock
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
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
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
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
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu (fun _ _ => True) before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  have pollReplay {before after : State} {j : Layers} {ctrl : Control}
      {timestamp : time.Instant} {answer : iface.PollResult}
      (inv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets ctrl j)
      (_ : True)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      ∃ ctrlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    have hTrim := poll_trimmed_of_native (start := before) (out := after) ran
    obtain ⟨ctrlOut, final, _, _, liveOut, _⟩ :=
      admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
        (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
        (fun t => trimmedDriver_exactTxGrant driver t)
        linkMediumStable ipPayloadFits bareIpMtus ethCoherent inv hTrim
    exact ⟨ctrlOut, final, liveOut⟩
  exact admitted_mixed_deferred_sequence_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf laws entries copyValid pollReplay stateInv installedBefore calls

/-- Interleaved `PublicRoutedMixedSequence` followed by a closing public
`InterfaceOf.poll` carrying the same step-local `MixedPollSyncAdmission`
witness (arbitrary native-TX driver). -/
theorem admitted_routed_mixed_then_poll_native_tx
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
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
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRoutedMixedSequenceObservations driver tcp udp ⟨s, dev', ss⟩ out ∧
      PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        UdpConfiguredStableRel UdpMem c facts n final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃
          (udpConfiguredForm facts c) UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨ctrlMid, jMid, devEq, obsPre, hInstMid, hChgMid, _, hLiveMid, _, _⟩ :=
    admitted_routed_mixed_sequence (bundle := bundle) tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
      tcpRingWf ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
      seed prefixSeq
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨ctrlOut, final, _, _, hLiveOut, hLayers⟩ :=
    admitted_routedMixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent hLiveMid finalSyncAdm.toTrimmed hTrim
  have hLastObs := publicRouteStepObservation_of_poll hChgMid returned
  obtain ⟨hSame, hCx, hChgOut⟩ := poll_keeps_installed_routes hChgMid returned
  have hInstOut := hInstMid.of_same hSame hCx
  exact ⟨ctrlOut, final, devEq,
    obsPre.snoc (.routeAction (.poll timestamp answer) hLastObs hLiveOut.startLive.2.2.1),
    hLastObs, hInstOut, hChgOut, hLiveOut.startLive.2.2.1, hLiveOut.related, hLiveOut.prior, hLayers,
    hLayers.unpacked⟩

/-- Exact-TX specialization of `admitted_routed_mixed_then_poll_native_tx`. -/
theorem admitted_routed_mixed_then_poll_exact_tx
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRoutedMixedSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ out ∧
      PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        UdpConfiguredStableRel UdpMem c facts n final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃
          (udpConfiguredForm facts c) UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨ctrlOut, final, devEq, obs, lastObs, hInst, hChg, hTbl, rows, reach, live, rest⟩ :=
    admitted_routed_mixed_then_poll_native_tx (bundle := bundle) tcpRows udpLaws tcpEntriesLaw tcpBufLw
      tcpBufInj tcpRingWf ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries
      udpAddresses layerFacts copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent seed prefixSeq finalSyncAdm returned
  exact ⟨ctrlOut, final, devEq, obs.toExactTx exactTx, lastObs.toExactTx exactTx,
    hInst, hChg, hTbl, rows, reach, live, rest⟩

end RoutedMixedSequenceInduction

#print axioms admitted_mixed_deferred_sequence
#print axioms admitted_mixed_deferred_sequence_at_reached_clock
#print axioms admitted_routed_mixed_then_poll_native_tx
#print axioms admitted_routed_mixed_then_poll_exact_tx

end StackGlue.Poll

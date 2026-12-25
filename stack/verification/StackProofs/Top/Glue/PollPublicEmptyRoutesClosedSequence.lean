import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedReceipts

/-! # Empty-route six-fit `PollSequence` and interleaved `configure`/`poll` sequences -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open LinkLayerState LinkLayerTop LinkEffect
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section EmptySixFitSequences

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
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
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst


theorem admitted_empty_six_fit_poll_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {bundleInitial : Layers}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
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
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      EmptySixFitContext out.ifaceState.cx ∧
      socketPred out.sockets ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have trimmedNew := (iface_new_trimmed driver address linkSources ports ipv4Ids dev now).trans ifaceNew
  let receipts := AdmittedPollStepReceipts.of_empty_six_fit_native
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws hInvPred tcpRows udpRows entries copyValid ipMtuEq sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  let assembly := AdmittedClockPublicPollAssembly.of_empty_six_fit_live trimmedNew hInitPred seed receipts
  obtain ⟨controlOut, final, devEq, obs, state, rows, reach, live, hist⟩ :=
    admitted_public_poll_sequence_grant_headline tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew assembly seq
  exact ⟨controlOut, final, devEq, obs, state.startLive.2.1, state.startLive.2.2, rows, reach, live, hist⟩

/-- Public exact-TX poll sequence over `EmptySixFitBatchLaws` (for
`LoopbackStorageSpec` and `FixedLoopbackStorageSpec`). -/
theorem admitted_empty_six_fit_poll_sequence_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {bundleInitial : Layers}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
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
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      EmptySixFitContext out.ifaceState.cx ∧
      socketPred out.sockets ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  let receipts := AdmittedPollStepReceipts.of_empty_six_fit_native
    (driver := driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws hInvPred tcpRows udpRows entries copyValid ipMtuEq sizeBound ipHeaderBound exactTx
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  let assembly := AdmittedClockPublicPollAssembly.of_empty_six_fit_live ifaceNew hInitPred seed receipts
  obtain ⟨controlOut, final, devEq, obs, tr, state, rows, reach, live, hist⟩ :=
    admitted_public_poll_sequence_headline tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew assembly seq
  exact ⟨controlOut, final, devEq, obs, tr, state.startLive.2.1, state.startLive.2.2, rows, reach, live, hist⟩

/-- One step in an interleaved sequence of empty-route six-fit
`InterfaceOf.configure` calls (or rejected `false` returns) and public
`InterfaceOf.poll` calls. -/
inductive EmptySixFitPublicStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (sixFit : applied = true → EmptySixFitAddressing before.ifaceState.cx.device_ip_mtu addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      EmptySixFitPublicStep driver tcp udp before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      EmptySixFitPublicStep driver tcp udp before after

/-- Finite interleaved sequence of empty-route six-fit `InterfaceOf.configure`
and public `InterfaceOf.poll` calls. -/
inductive EmptySixFitPublicSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : EmptySixFitPublicSequence driver tcp udp s s
  | cons {s₁ s₂ s₃ : State}
      (step : EmptySixFitPublicStep driver tcp udp s₁ s₂)
      (rest : EmptySixFitPublicSequence driver tcp udp s₂ s₃) :
      EmptySixFitPublicSequence driver tcp udp s₁ s₃

/-- Arbitrary interleaved sequences of empty-route six-fit `InterfaceOf.configure`
calls and public `InterfaceOf.poll` calls preserve `AdmittedEmptySixFitStagedLive`,
`EmptySixFitContext`, `socketPred`, `RelatedByRows`, and `PollReach`. -/
theorem admitted_empty_six_fit_interleaved_sequence
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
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
    (seq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ out) :
    ∃ controlOut final,
      dev' = dev ∧
      EmptySixFitContext out.ifaceState.cx ∧
      socketPred out.sockets ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedEmptySixFitStagedLive bundle laws.linkLaws socketPred)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedEmptySixFitStagedLive bundle laws.linkLaws socketPred)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptySixFitContext_of_iface_new ifaceNew, hInitPred, Or.inl seed.outerInv⟩
  let receipts := AdmittedPollStepReceipts.of_empty_six_fit_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws hInvPred tcpRows udpRows entries copyValid ipMtuEq sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      EmptySixFitPublicSequence driver tcp udp a b →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedEmptySixFitStagedLive bundle laws.linkLaws socketPred)
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ ctrlOut fin,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedEmptySixFitStagedLive bundle laws.linkLaws socketPred)
          (joinedView s ss initControl) b.ifaceState b.sockets ctrlOut fin := by
    intro a b ctrl j hSeq
    induction hSeq generalizing ctrl j with
    | nil _ => exact fun hInv => ⟨ctrl, j, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      intro hInv
      cases step with
      | configure addressing applied sixFit ran devEq sockEq =>
        obtain ⟨jMid, hMid, _⟩ := emptySixFit_iface_configure_step laws hInv copyValid
          (fun rel => by rw [hInv.startLive.2.1]; exact ipMtuEq rel) sixFit ran
        exact ih (sockEq.symm ▸ hMid)
      | poll timestamp answer ran =>
        have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
        obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
          admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
            (fun r => with_addressed_config_api r false) receipts hInv hTrim
        exact ih hMid
  obtain ⟨controlOut, final, hFinal⟩ := hRun seq hInitLive
  exact ⟨controlOut, final, hDevEq, hFinal.startLive.2.2.1, hFinal.startLive.2.2.2.1,
    hFinal, hFinal.related, hFinal.prior⟩

/-- Interleaved `EmptySixFitPublicSequence` followed by a public `InterfaceOf.poll`
for any native-TX driver. -/
theorem admitted_empty_six_fit_interleaved_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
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
    (prefixSeq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
      EmptySixFitContext out.ifaceState.cx ∧
      socketPred out.sockets ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, _, hMidInv, _, _⟩ :=
    admitted_empty_six_fit_interleaved_sequence tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws hInvPred hInitPred entries copyValid ipMtuEq sizeBound
      ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent seed prefixSeq
  let receipts := AdmittedPollStepReceipts.of_empty_six_fit_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws hInvPred tcpRows udpRows entries copyValid ipMtuEq sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun r => with_addressed_config_api r false) receipts hMidInv hTrim
  exact ⟨controlOut, final, devEq, public_grant_poll_step_observation_iff.1 returned,
    hOutInv.startLive.2.2.1, hOutInv.startLive.2.2.2.1, hOutInv.related, hOutInv.prior,
    hFinalLayers, hFinalLayers.unpacked⟩

/-- Interleaved `EmptySixFitPublicSequence` followed by a public `InterfaceOf.poll`
for an exact-TX driver (`LoopbackStorageSpec` / `FixedLoopbackStorageSpec`). -/
theorem admitted_empty_six_fit_interleaved_then_poll_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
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
    (prefixSeq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
      PollStepTrace driver tcp udp mid out timestamp ∧
      EmptySixFitContext out.ifaceState.cx ∧
      socketPred out.sockets ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, _, hMidInv, _, _⟩ :=
    admitted_empty_six_fit_interleaved_sequence tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws hInvPred hInitPred entries copyValid ipMtuEq sizeBound
      ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent seed prefixSeq
  let receipts := AdmittedPollStepReceipts.of_empty_six_fit_staged
    (driver := driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws hInvPred tcpRows udpRows entries copyValid ipMtuEq sizeBound ipHeaderBound exactTx
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  obtain ⟨controlOut, final, obs, tr, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun r => with_addressed_config_api r false) receipts hMidInv returned
  exact ⟨controlOut, final, devEq, obs, tr, hOutInv.startLive.2.2.1, hOutInv.startLive.2.2.2.1,
    hOutInv.related, hOutInv.prior, hFinalLayers, hFinalLayers.unpacked⟩


end EmptySixFitSequences

#print axioms egressHistorySpec_with_udp_count_inv
#print axioms AdmittedPollStepReceipts.of_empty_six_fit_staged
#print axioms AdmittedPollStepReceipts.of_empty_six_fit_native
#print axioms admitted_empty_six_fit_poll_sequence_native_tx
#print axioms admitted_empty_six_fit_poll_sequence_exact_tx
#print axioms admitted_empty_six_fit_interleaved_sequence
#print axioms admitted_empty_six_fit_interleaved_then_poll_native_tx
#print axioms admitted_empty_six_fit_interleaved_then_poll_exact_tx

end StackGlue.Poll

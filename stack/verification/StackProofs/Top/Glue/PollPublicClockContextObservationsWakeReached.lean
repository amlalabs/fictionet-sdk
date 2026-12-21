import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpMtu

/-! # Both public wake reads at a reached state

`PublicWakeObserved` is the whole observation: the joined deadline, where it
comes from, and what `poll_at` and `poll_delay` answer at every timestamp, each
with the interface it was called on. `public_wake_observed_after_calls` proves it
after any recorded sequence of public calls, and the startup theorem before and
after the first poll of a builder that has not installed the device MTU yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp udp) in
/-- What the two public wake reads answer at a state: the deadline of the
joined layers, its four sources, and both answers at every timestamp. -/
structure PublicWakeObserved (s : iface.InterfaceOf R MB) (ss : Socks) : Prop where
  wake : ∃ wake,
    (∀ (control : Control) (joined : Layers), RelatedByRows TcpRows s ss control joined →
      ifaceWake TcpMem UdpMem R MB joined = ok wake) ∧
    PublicWakeSelected tcp udp s ss wake ∧
    ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake

/-- The observation from the two idle facts and the deadlines of the layers. -/
theorem public_wake_observed {s : iface.InterfaceOf R MB} {ss : Socks} (ready : PublicWakeReady tcp udp ss)
    (wakes : ∃ lower tcpWake udpWake, Stack.lower_wake s.stack = ok lower ∧ tcpHostWake tcp ss = ok tcpWake ∧
      udpLayerWake udp ss = ok udpWake) : PublicWakeObserved tcp udp s ss := by
  obtain ⟨lower, tcpWake, udpWake, lowerRead, tcpRead, udpRead⟩ := wakes
  have at_ {control : Control} {joined : Layers} (related : RelatedByRows TcpRows s ss control joined) :=
    public_wake_selected tcp udp related ready lowerRead tcpRead udpRead
  have self : RelatedByRows TcpRows s ss initControl (joinedView s ss initControl) := ⟨.refl _ _, rfl⟩
  obtain ⟨wake, joinedWake, selected⟩ := at_ self
  refine ⟨wake, fun control joined related => ?_, selected, fun timestamp =>
    public_wake_reads_of_joined tcp udp self ready joinedWake timestamp⟩
  obtain ⟨other, read, from_⟩ := at_ related
  obtain ⟨⟨_, _, _, _, l1, t1, u1, _, _, v1⟩⟩ := selected
  obtain ⟨⟨_, _, _, _, l2, t2, u2, _, _, v2⟩⟩ := from_
  obtain rfl := Library.ok_inj (l1.symm.trans l2)
  obtain rfl := Library.ok_inj (t1.symm.trans t2)
  obtain rfl := Library.ok_inj (u1.symm.trans u2)
  rw [read, UScalar.eq_of_val_eq (v2.trans v1.symm)]

section Reached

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

local notation "RoutedLive" bundle:max linkLaws:max deviceMtu:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
    (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk : Socks => UdpSocketTableInv udp (sockets.SocketSet.udp sk)))

/-- The observation at a live state whose TCP table is ready. -/
theorem public_wake_observed_of_live
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} (udpLaws : UdpStorageLaws UdpMem)
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (live : (RoutedLive bundle linkLaws deviceMtu) initial s ss control joined)
    (ready : TcpTableReady tcp ss.tcp) : PublicWakeObserved tcp udp s ss :=
  public_wake_observed ⟨ready.resting, udp_idle_of_table udpLaws.rows live.startLive.2.2.1⟩
    (live.startLive.2.2.2.layer_wakes live.related)

/-- A live state is one a poll may start from. -/
theorem tcp_poll_ready_of_live
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpSound : ∀ {t g₃ h₃}, Rel₃ t g₃ h₃ → TcpHostSound TcpMem t)
    {s : State} {control : Control} {joined : Layers}
    (live : (RoutedLive bundle linkLaws deviceMtu) initial s.ifaceState s.sockets control joined) :
    TcpPollReady tcp s := by
  obtain ⟨_, ⟨_, _, atTcp⟩, _⟩ := live.startLive.2.2.2.upper_relations
  have sound := tcpSound atTcp
  rw [live.related.2] at sound
  exact ⟨live.lastNowLeMax, live.clockMicros, .of_rowsAgree live.related.1 sound⟩

/-- After any recorded sequence of public calls from a live state, both wake
reads are observed, and the TCP table is ready for the next one. -/
theorem public_wake_observed_after_calls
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
    (tcpSound : ∀ {t g₃ h₃}, Rel₃ t g₃ h₃ → TcpHostSound TcpMem t)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState before.sockets ctrl j)
    (installed : InstalledRoutesFrom before.ifaceState applied) (ready : TcpTableReady tcp before.sockets.tcp)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) (tagged : calls.TcpHandlesTagged) :
    TcpTableReady tcp after.sockets.tcp ∧ PublicWakeObserved tcp udp after.ifaceState after.sockets := by
  let Live (s : State) : Prop := ∃ ctrl j applied, InstalledRoutesFrom s.ifaceState applied ∧
    (RoutedLive bundle laws.linkLaws deviceMtu) initial s.ifaceState s.sockets ctrl j
  have step {a b : State} (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu a b) (start : Live a) : Live b := by
    obtain ⟨_, _, _, installed, live⟩ := start
    obtain ⟨ctrl, j, applied, _, _, installed, live⟩ := admitted_recorded_mixed_deferred_calls_at_reached_clock
      tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf laws entries copyValid
      sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent live installed calls
    exact ⟨ctrl, j, applied, installed, live⟩
  have readyAfter := calls.keeps_tcp_table tcpRows tcpEntriesLaw Live step
    (fun ⟨_, _, _, _, live⟩ => tcp_poll_ready_of_live tcpSound live) tagged ⟨ctrl, j, applied, installed, live⟩ ready
  obtain ⟨_, _, _, _, liveAfter⟩ := step calls ⟨ctrl, j, applied, installed, live⟩
  exact ⟨readyAfter, public_wake_observed_of_live udpLaws liveAfter readyAfter⟩

/-- A builder that installs the device MTU at its first poll: both wake reads are
observed after the TCP setup that comes before it. -/
theorem public_wake_observed_after_startup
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
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    {before after : State} {ctrl : Control} {j : Layers}
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState
      (withTcpMtu before.sockets deviceMtu) ctrl j)
    (marked : StackConfigGenMarked before.ifaceState.stack.config_gen)
    (ready : TcpTableReady tcp before.sockets.tcp)
    (startup : NativeMixedDeferredCalls driver tcp udp deviceMtu before after)
    (shape : startup.IsTcpStartup) (tagged : startup.TcpHandlesTagged) :
    TcpTableReady tcp after.sockets.tcp ∧ PublicWakeObserved tcp udp after.ifaceState after.sockets := by
  have readyAfter := startup.startup_keeps_tcp_table tcpRows tcpEntriesLaw shape tagged ready
  obtain ⟨_, _, _, _, liveAfter⟩ :=
    native_tcp_startup_calls_replay_at_device_mtu tcpRows laws copyValid live marked startup shape
  refine ⟨readyAfter, public_wake_observed ⟨readyAfter.resting,
    udp_idle_of_table udpLaws.rows liveAfter.startLive.2.2.1⟩ ?_⟩
  obtain ⟨lower, tcpWake, udpWake, lowerRead, tcpRead, udpRead⟩ :=
    liveAfter.startLive.2.2.2.layer_wakes liveAfter.related
  exact ⟨lower, tcpWake, udpWake, lowerRead, (tcpHostWake_withTcpMtu _ _).symm.trans tcpRead, udpRead⟩

/-- The same builder after its first poll and any recorded sequence. -/
theorem public_wake_observed_after_first_poll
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
    (tcpSound : ∀ {t g₃ h₃}, Rel₃ t g₃ h₃ → TcpHostSound TcpMem t)
    {before ready firstOut after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    {firstTime : time.Instant} {firstAnswer : iface.PollResult}
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState
      (withTcpMtu before.sockets deviceMtu) ctrl j)
    (marked : StackConfigGenMarked before.ifaceState.stack.config_gen)
    (coldGen : before.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (installed : InstalledRoutesFrom before.ifaceState applied)
    (table : TcpTableReady tcp before.sockets.tcp)
    (startup : NativeMixedDeferredCalls driver tcp udp deviceMtu before ready)
    (shape : startup.IsTcpStartup) (startupTagged : startup.TcpHandlesTagged)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu firstOut after) (tagged : calls.TcpHandlesTagged) :
    TcpTableReady tcp after.sockets.tcp ∧ PublicWakeObserved tcp udp after.ifaceState after.sockets := by
  have readyTable := startup.startup_keeps_tcp_table tcpRows tcpEntriesLaw shape startupTagged table
  obtain ⟨_, sameGen, markedReady, startupObs, liveReady⟩ :=
    native_tcp_startup_calls_replay_at_device_mtu tcpRows laws copyValid live marked startup shape
  have atReady : TcpPollReady tcp ready := by
    have sized := tcp_poll_ready_of_live (s := ⟨ready.ifaceState, ready.dev, withTcpMtu ready.sockets deviceMtu⟩)
      tcpSound liveReady
    exact ⟨sized.bound, sized.clock, ⟨sized.sound.counted, sized.sound.clock, sized.sound.ring, sized.sound.order⟩⟩
  have firstTable := public_poll_keeps_tcp_table tcpRows tcpEntriesLaw atReady.bound atReady.clock atReady.sound
    readyTable first
  have adjusted := builder_cold_first_poll_reduces_to_device_mtu (sameGen.symm ▸ coldGen) markedReady first
  rw [show ready.ifaceState.cx.device_ip_mtu = deviceMtu from liveReady.startLive.2.1] at adjusted
  let sizedReady : State := ⟨ready.ifaceState, ready.dev, withTcpMtu ready.sockets deviceMtu⟩
  obtain ⟨applied', history⟩ := startupObs.toDeferred.appliedRoutesHistory applied
  obtain ⟨_, _, _, _, _, installedFirst, liveFirst⟩ := admitted_recorded_mixed_deferred_calls_at_reached_clock
    tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf laws entries copyValid
      sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent (before := sizedReady) (after := firstOut) liveReady
      (history.keeps_routes_from installed) (.mixed (.poll firstTime firstAnswer adjusted) (.nil firstOut))
  exact public_wake_observed_after_calls tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf laws entries copyValid
      sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
    tcpSound liveFirst installedFirst firstTable calls tagged

end Reached

#print axioms public_wake_observed
#print axioms public_wake_observed_after_calls
#print axioms public_wake_observed_after_startup
#print axioms public_wake_observed_after_first_poll

end StackGlue.Poll

import StackProofs.Top.Glue.PollBuilderFirstPoll
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks
import StackProofs.Top.Glue.PollAdmittedClockConstructor
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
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

/-- The TCP setup operations used before the first public socket poll. -/
def NativeRoutedMixedCall.IsTcpStartup {deviceMtu : U32} {before after : State}
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) : Prop :=
  match call with
  | .configure .. | .add_tcp .. | .listen .. | .connect .. => True
  | _ => False

/-- Before the first poll the TCP setup also permits addressing requests and
read-only TCP queries. -/
def NativeMixedDeferredCalls.IsTcpStartup {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) : Prop :=
  match calls with
  | .nil _ => True
  | .mixed call rest => call.IsTcpStartup ∧ rest.IsTcpStartup
  | .tcpRead _ rest | .setAddressing _ _ _ _ rest => rest.IsTcpStartup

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

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "RoutedLive" bundle:max linkLaws:max deviceMtu:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
    (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk : Socks => UdpSocketTableInv udp (sockets.SocketSet.udp sk)))

/-- Each TCP startup call preserves the native configuration generation and
replays against the same socket set with the device MTU installed. Active
connect results can install that MTU in the actual socket set before polling. -/
theorem native_tcp_startup_call_replays_at_device_mtu
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {before after : State} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState
      (withTcpMtu before.sockets deviceMtu) control joined)
    (marked : StackConfigGenMarked before.ifaceState.stack.config_gen)
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after)
    (startup : call.IsTcpStartup) :
    ∃ final,
      after.sockets.config_gen = before.sockets.config_gen ∧
      StackConfigGenMarked after.ifaceState.stack.config_gen ∧
      (RoutedLive bundle laws.linkLaws deviceMtu) initial after.ifaceState
        (withTcpMtu after.sockets deviceMtu) control final := by
  cases call <;> try exact False.elim startup
  case configure addressing applied ran devEq sockEq =>
    obtain ⟨final, liveOut⟩ := deferredRoute_iface_configure_step laws live copyValid ran
    exact ⟨final, by rw [sockEq], iface_configure_preserves_config_gen_marked marked ran, sockEq.symm ▸ liveOut⟩
  case add_tcp result ran ifaceEq devEq =>
    obtain ⟨hostEq, udpEq, generation⟩ := socketSet_add_tcp_keeps_hosts_and_generation ran
    have normalizedHost : (withTcpMtu after.sockets deviceMtu).tcp.host =
        (withTcpMtu before.sockets deviceMtu).tcp.host := by
      simp only [withTcpMtu, withTcpSocksMtu, hostEq]
    have table : UdpSocketTableInv udp (withTcpMtu after.sockets deviceMtu).udp := by
      change UdpSocketTableInv udp after.sockets.udp
      rw [udpEq]
      exact live.startLive.2.2.1
    have liveOut := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      (tcp_meta_update_preserves_live (routedMixed_live_to_empty_aid live) normalizedHost udpEq) table
    exact ⟨joined, generation, ifaceEq.symm ▸ marked, ifaceEq.symm ▸ liveOut⟩
  case listen h ep ans ts ran ifaceEq devEq sockEq =>
    have normalizedRun := (tcp_listen_ignores_device_mtu (m := deviceMtu) ran).2
    obtain ⟨final, liveOut⟩ :=
      public_tcp_listen_preserves_live tcpRows (routedMixed_live_to_empty_aid live) normalizedRun
    have liveRouted := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      liveOut live.startLive.2.2.1
    refine ⟨final, by rw [sockEq], ifaceEq.symm ▸ marked, ?_⟩
    rw [ifaceEq, sockEq]
    exact liveRouted
  case connect h remote ep ans ts cx v6 ran ifaceEq devEq sockEq =>
    rcases tcp_connect_cold_or_installs_mtu ran with ⟨tsEq, cxEq, _⟩ | ⟨mtuEq, _, _, normalizedRun⟩
    · refine ⟨joined, by rw [sockEq], ?_, ?_⟩
      · rw [ifaceEq, cxEq]
        exact marked
      · rw [ifaceEq, sockEq, tsEq, cxEq]
        change (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState
          (withTcpMtu before.sockets deviceMtu) control joined
        exact live
    · have currentMtu := live.startLive.2.1
      rw [currentMtu] at normalizedRun mtuEq
      obtain ⟨final, liveOut⟩ := public_routedMixed_tcp_connect_preserves_live
        (socketPred := fun sk => UdpSocketTableInv udp sk.udp) (ts' := ts) (cx' := cx)
        tcpRows (laws.fixedTcp rfl) v6 live live.startLive.2.2.1 normalizedRun
      refine ⟨final, by rw [sockEq], ?_, ?_⟩
      · rw [ifaceEq]
        exact marked
      · rw [ifaceEq, sockEq]
        change (RoutedLive bundle laws.linkLaws deviceMtu) initial { before.ifaceState with cx }
          { withTcpMtu before.sockets deviceMtu with tcp := withTcpSocksMtu ts deviceMtu } control final
        rw [withTcpSocksMtu_self mtuEq]
        exact liveOut

/-- Replay the actual startup calls on their original states, tracking the
same native generation and retaining observations indexed by those calls. -/
theorem native_tcp_startup_calls_replay_at_device_mtu
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {before after : State} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState
      (withTcpMtu before.sockets deviceMtu) control joined)
    (marked : StackConfigGenMarked before.ifaceState.stack.config_gen)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after)
    (startup : calls.IsTcpStartup) :
    ∃ final,
      after.sockets.config_gen = before.sockets.config_gen ∧
      StackConfigGenMarked after.ifaceState.stack.config_gen ∧
      calls.Observations ∧
      (RoutedLive bundle laws.linkLaws deviceMtu) initial after.ifaceState
        (withTcpMtu after.sockets deviceMtu) control final := by
  induction calls generalizing joined with
  | nil state => exact ⟨joined, rfl, marked, .nil state, live⟩
  | @mixed start mid _ call _ ih =>
    obtain ⟨joinedMid, generation, markedMid, liveMid⟩ :=
      native_tcp_startup_call_replays_at_device_mtu tcpRows laws copyValid live marked call startup.1
    have ipEq : joined.lower.upper = start.ifaceState.stack.ip := by rw [live.related.2]; rfl
    obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live live.startLive.2.2.2 ipEq
    obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
    obtain ⟨final, generationOut, markedOut, obs, liveOut⟩ := ih liveMid markedMid startup.2
    exact ⟨final, generationOut.trans generation, markedOut, .mixed (call.observe bounds owed) obs, liveOut⟩
  | tcpRead call _ ih =>
    obtain ⟨final, generation, markedOut, obs, liveOut⟩ := ih live marked startup
    exact ⟨final, generation, markedOut, .tcpRead obs, liveOut⟩
  | @setAddressing start mid _ addressing ran devEq sockEq _ ih =>
    have markedMid : StackConfigGenMarked mid.ifaceState.stack.config_gen := by
      rw [iface_set_addressing_fields ran]
      exact marked
    have liveMid := deferredRoute_iface_set_addressing_step live ran
    rw [← sockEq] at liveMid
    obtain ⟨ifaceEq, _, _, _, _, _, sameRoutes⟩ := iface_set_addressing_exact ran
    have obs : PublicDeferredRouteStepObservation driver tcp udp start (.setAddressing addressing) mid :=
      .setAddressing addressing ifaceEq devEq sockEq sameRoutes
    obtain ⟨final, generation, markedOut, tail, liveOut⟩ := ih liveMid markedMid startup
    exact ⟨final, generation.trans (congrArg (·.config_gen) sockEq), markedOut, .setAddressing obs tail, liveOut⟩

/-- A native startup, its first actual poll, the recorded mixed calls and a
real closing poll share one ordered action trace and a fully live final state. -/
theorem native_tcp_startup_then_recorded_calls_at_reached_clock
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
    {before ready firstOut tailOut out : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    {firstTime finalTime : time.Instant} {firstAnswer finalAnswer : iface.PollResult}
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before.ifaceState
      (withTcpMtu before.sockets deviceMtu) ctrl j)
    (marked : StackConfigGenMarked before.ifaceState.stack.config_gen)
    (coldGen : before.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (installed : InstalledRoutesFrom before.ifaceState applied)
    (startup : NativeMixedDeferredCalls driver tcp udp deviceMtu before ready)
    (startupShape : startup.IsTcpStartup)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu firstOut tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ ctrlOut final appliedAfter,
      (startup.append (.mixed (.poll firstTime firstAnswer first)
        (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      (RoutedLive bundle laws.linkLaws deviceMtu) initial out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨joinedReady, sameGen, markedReady, startupObs, liveReady⟩ :=
    native_tcp_startup_calls_replay_at_device_mtu tcpRows laws copyValid live marked startup startupShape
  have adjusted := builder_cold_first_poll_reduces_to_device_mtu (sameGen.symm ▸ coldGen) markedReady first
  have readyMtu := liveReady.startLive.2.1
  rw [readyMtu] at adjusted
  have trimmed := poll_trimmed_of_native
    (start := ⟨ready.ifaceState, ready.dev, withTcpMtu ready.sockets deviceMtu⟩) (out := firstOut) adjusted
  obtain ⟨ctrlFirst, joinedFirst, _, _, liveFirst, _⟩ :=
    admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
      (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent liveReady trimmed
  have ipEq : joinedReady.lower.upper = ready.ifaceState.stack.ip := by rw [liveReady.related.2]; rfl
  obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live liveReady.startLive.2.2.2 ipEq
  obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
  let firstCall : NativeRoutedMixedCall driver tcp udp deviceMtu ready firstOut := .poll firstTime firstAnswer first
  have firstObs := firstCall.observe bounds owed
  have startupFirstObs := startupObs.append (.mixed firstObs (.nil firstOut))
  obtain ⟨appliedFirst, historyFirst⟩ := startupFirstObs.toDeferred.appliedRoutesHistory applied
  obtain ⟨ctrlOut, final, _, suffix, closingObs, _, _, liveOut, states⟩ :=
    admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock tcpRows udpLaws tcpEntriesLaw
      tcpBufLw tcpBufInj tcpRingWf laws entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent liveFirst (historyFirst.keeps_routes_from installed) calls finalPoll
  have observations := startupObs.append (.mixed firstObs suffix)
  obtain ⟨appliedAfter, history⟩ := observations.toDeferred.appliedRoutesHistory applied
  have firstNative := (public_grant_poll_step_observation_iff (start := ready) (out := firstOut)).1 first
  exact ⟨ctrlOut, final, appliedAfter, observations, firstNative, closingObs, history,
    history.keeps_routes_from installed, liveOut, states⟩

/-- The native cold builder, pre-poll TCP startup, regular recorded calls and
closing poll keep their original runtime order and native observations. -/
theorem builder_cold_tcp_startup_then_recorded_calls_at_reached_clock
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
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
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄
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
    {ready firstOut tailOut out : State}
    {firstTime finalTime : time.Instant} {firstAnswer finalAnswer : iface.PollResult}
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (seed : AdmittedLayerStatesLive bundle (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl))
    (startup : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ ready)
    (startupShape : startup.IsTcpStartup)
    (first : iface.InterfaceOf.poll driver tcp udp ready.ifaceState firstTime ready.dev ready.sockets =
      ok (firstAnswer, firstOut.toTuple))
    (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu firstOut tailOut)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp tailOut.ifaceState finalTime tailOut.dev tailOut.sockets =
      ok (finalAnswer, out.toTuple)) :
    ∃ ctrlOut final appliedAfter,
      dev' = dev ∧
      (startup.append (.mixed (.poll firstTime firstAnswer first)
        (calls.append (.mixed (.poll finalTime finalAnswer finalPoll) (.nil out))))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp ready firstOut firstTime firstAnswer ∧
      PublicGrantPollStepObservation driver tcp udp tailOut out finalTime finalAnswer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      (RoutedLive bundle laws.linkLaws s.cx.device_ip_mtu)
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl)
        out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  have ctor := initial_sockets_of_builder_cold tcpRows udpLaws.rows entries cold
  have marked := ctor.2.2.2.2.2.1
  have actualColdGen := ctor.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have sockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have table := (udpSocketTableInv_of_new udpLaws.rows entries cold.startUdp sockSized).1
  obtain ⟨sameDev, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpRows udpLaws.rows cold.ifaceNew cold.startTcp cold.installed onDevice cold.startUdp sockSized
    ⟨admittedNativePollReady_of_new cold.ifaceNew (table.toSocketReady (_tcp := tcp)), rfl,
      table, Or.inl seed.outerInv⟩
  have installed : InstalledRoutesFrom s s.cx.addressing :=
    InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new cold.ifaceNew)
  obtain ⟨ctrlOut, final, appliedAfter, tail⟩ := native_tcp_startup_then_recorded_calls_at_reached_clock
    tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf laws entries copyValid sizeBound ipHeaderBound
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent live marked (by rw [actualColdGen]; decide)
    installed startup startupShape first calls finalPoll
  exact ⟨ctrlOut, final, appliedAfter, sameDev, tail⟩

/-- Build the guarded initial layer state using the actual cold constructors,
the native medium's Link pack, and the supplied native IP and UDP contracts. -/
theorem admitted_joined_seed_of_builder_cold
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {IpEvent UdpEvent : Type}
    {ipRfc : Rfc IpEvent Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    {ipRel : StackDriven.IpState R MB → List IpEvent → List PollIpEv → Prop}
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true none headerGuard)
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (udpPack : UdpBundlePack UdpMem udpState UdpEvent) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (linkPack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      ipRel (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s (withTcpMtu ss s.cx.device_ip_mtu) link) headerGuard,
      dev' = dev ∧ 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧ linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      AdmittedLayerStatesLive bundle (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl) := by
  obtain ⟨cfg, link, pack, linkMtu, linkEq, _, form, related, advanced⟩ :=
    configuredLinkBundlePack_of_iface_new cold.ifaceNew
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have sockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, sameDev, minMtu, maxMtu, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws cold.ifaceNew cold.startTcp cold.installed onDevice sockSized
      pack linkEq advanced ipSpec ipStart ipBoundary v6FromBelow udpPack
  exact ⟨cfg, link, pack, bundle, sameDev, minMtu, maxMtu, linkMtu, form, related, seed⟩

#print axioms native_tcp_startup_call_replays_at_device_mtu
#print axioms native_tcp_startup_calls_replay_at_device_mtu
#print axioms native_tcp_startup_then_recorded_calls_at_reached_clock
#print axioms builder_cold_tcp_startup_then_recorded_calls_at_reached_clock
#print axioms admitted_joined_seed_of_builder_cold

end StackGlue.Poll

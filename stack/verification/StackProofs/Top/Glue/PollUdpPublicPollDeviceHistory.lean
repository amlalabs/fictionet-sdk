import StackProofs.Top.Glue.PollUdpColdWildcardManyWarmPrefix
import StackProofs.Top.Glue.PollLinkDeviceFramesFreshEgress
import StackProofs.Top.Glue.PollLinkDeviceFramesLower
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollNativeTransportRouteHistory
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressExpire

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

/-- One actual native state carries all of the lower histories and its
current indexed sockets. The incoming histories stay fixed across the fold. -/
structure PublicPollEgressAt
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix) (ctor : Whole.State → Prop)
    (socketHistory : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop)
    (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (state : State) (linkHistory : List PollLinkEv) : Prop where
  lower : ∃ target le ie ihe, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor
    state.ifaceState.stack target (ll ++ le) linkHistory (il ++ ie) (ih ++ ihe)
  ready : LowerStackReady state.ifaceState.stack
  sources : StackUdpSourcesValid state.ifaceState.stack
  udpHistory : socketHistory state.sockets

/-- The ordinary or owing indexed socket history at the same native state. -/
abbrev IndexedPublicPollEgressAt
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix) (ctor : Whole.State → Prop)
    (c₀ : Cfg) (facts : Udp.Host.Facts) (n : Usize)
    (history : ColdWildcardEgressHistory)
    (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (state : State) (linkHistory : List PollLinkEv) : Prop :=
  PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (history.Reaches udp c₀ facts n)
    ll il ih state linkHistory

/-- A continued lower drain gives both the checked native route cache and
the aligned lower relation at the actual stack used by transport. -/
def IndexedPublicTransportReady
    (pack : LinkBundlePack linkBase mtu E)
    (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (stack : Stack R MB) (lh : List PollLinkEv) : Prop :=
  IpLast6FreshAtPollClock stack ∧
    ∃ le ie ihe, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor stack
      (ll ++ le) lh (il ++ ie) (ih ++ ihe)

theorem PublicPollEgressAt.transport_routes
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {socketHistory : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {state : State} {linkHistory : List PollLinkEv}
    (live : PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih
      state linkHistory) :
    ∃ target le ie ihe, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor
      state.ifaceState.stack target (ll ++ le) linkHistory (il ++ ie) (ih ++ ihe) ∧
      NativeTransportRouteHistory ipCfg e4 g4 g6 six ctor (il ++ ie) := by
  obtain ⟨target, le, ie, ihe, reached⟩ := live.lower
  exact ⟨target, le, ie, ihe, reached, reached.ip.transport_route_history⟩

theorem IndexedPublicPollEgressAt.transport_routes
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {state : State} {linkHistory : List PollLinkEv}
    (live : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      state linkHistory) :
    ∃ target le ie ihe, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor
      state.ifaceState.stack target (ll ++ le) linkHistory (il ++ ie) (ih ++ ihe) ∧
      NativeTransportRouteHistory ipCfg e4 g4 g6 six ctor (il ++ ie) :=
  PublicPollEgressAt.transport_routes live

private theorem FirstSyncToEgress.keeps_lower_ready
    {cfg : iface.InterfaceOf R MB} {tick : time.Instant} {dev : D}
    {synced : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {input : Input}
    (run : FirstSyncToEgress driver tcp udp cfg tick dev synced input)
    (ready : LowerStackReady cfg.stack) : LowerStackReady input.state.ifaceState.stack := by
  cases run with
  | regular firstPull rx pull =>
    have beforeRx := (pull_phase_keeps_ready tcp udp firstPull ready).1
    have next := (receive_frames_keeps_ready _ _ driver tcp udp rx beforeRx).1
    exact (pull_phase_keeps_ready tcp udp pull next).1
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    have beforeRx := (pull_phase_keeps_ready tcp udp firstPull ready).1
    have acquiring := (set_acquiring4_keeps_ready acquire beforeRx).1
    have received := (receive_frames_keeps_ready _ _ driver tcp udp rx acquiring).1
    have cleared := (set_acquiring4_keeps_ready clear received).1
    exact (pull_phase_keeps_ready tcp udp lastPull cleared).1

/-- The end of the overdue reassemblies adds to the IP log alone. -/
theorem PublicPollEgressAt.expire
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {socketHistory : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {state : State} {linkHistory : List PollLinkEv} {ip : StackEffect.StackIp R MB}
    (live : PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih state linkHistory)
    (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) state.ifaceState.stack.ip
      state.ifaceState.stack.last_now = ok ip) :
    PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih (state.withIp ip) linkHistory := by
  obtain ⟨target, le, ie, ihe, lower⟩ := live.lower
  obtain ⟨more, next, _⟩ := lower.expire ended
  exact ⟨⟨target, le, ie ++ more, ihe, by rw [← List.append_assoc]; exact next⟩, live.ready.expire ended,
    live.sources.of_cache_eq rfl rfl, live.udpHistory⟩

theorem IndexedPublicPollEgressAt.pull
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {start : State} {linkHistory : List PollLinkEv}
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    {after : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64}
    {handed : Bool} (native : sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after))
    (live : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      start linkHistory) :
    IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      {start with sockets := {start.sockets with udp := after}} linkHistory := by
  obtain ⟨before, added, atStart, earlyEq⟩ := live.udpHistory
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, reached⟩ :=
    coldWildcardMany_egress_pull_all storage factsRead.send_facts native atStart
  obtain ⟨nowHistory, added', atNext, nextEq⟩ := reached
  exact ⟨live.lower, live.ready, live.sources, nowHistory, added.append added', atNext, by
    rw [nextEq, earlyEq, ColdWildcardEgressEvents.append_assoc]⟩

theorem IndexedPublicPollEgressAt.sweep
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {start : State} {linkHistory : List PollLinkEv}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (native : sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set))
    (live : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      start linkHistory) :
    IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      {start with sockets := set} linkHistory := by
  obtain ⟨current, added, atStart, exactHistory⟩ := live.udpHistory
  have unchanged := coldWildcard_finish_egress_poll_udp native
  refine ⟨live.lower, live.ready, live.sources, current, added, ?_, exactHistory⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [unchanged]
  exact atStart

/-- Dispatch a literal lower write from either admitted Link clock state.
The same device receipt carries the same reached IP/Link histories. -/
theorem PublicPollEgressAt.lower_step
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {socketHistory : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant} :
    EgressLowerLinkDeviceStep (TM := TM) (TE := TE) (B := B) (G := G) (C := C) (O := O) driver now
      (PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih) := by
  intro base before after dev dev' set went linkHistory ran live
  obtain ⟨⟨target, le, ie, ihe, lower⟩, ready, valid, socketHistory⟩ := live
  have extract :
      ∃ le' lhe' ie' ihe' frames ops,
        ColdWildcardLowerCrossed driver now before after dev dev' went lhe' ihe' frames ∧
        ColdWildcardLowerReturn pack ipCfg e4 g4 g6 six ctor before after (ll ++ le) linkHistory
          (il ++ ie) (ih ++ ihe) le' lhe' ie' ihe' ∧
        LinkDeviceTransmitTrace driver now dev dev' lhe' ops ∧
        ops.map (fun op => op.operation.emitted.val) = frames := by
    rcases lower with staged | aligned
    · exact coldWildcardStaged_lower_step_device_transmit staged ready ran
    · exact coldWildcardMany_lower_step_device_transmit aligned ready ran
  obtain ⟨le', lhe', ie', ihe', _, ops, _, reached, device, _⟩ := extract
  obtain ⟨sourceFields, addressFields, _⟩ := lower_step_keeps_udp_source_fields ran
  refine ⟨lhe', ops, ⟨⟨target, le ++ le', ie ++ ie', ihe ++ ihe', Or.inr ?_⟩,
    reached.ready, valid.of_cache_eq sourceFields addressFields, socketHistory⟩, device⟩
  simpa only [List.append_assoc] using reached.lower

theorem IndexedPublicPollEgressAt.lower_step
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant} :
    EgressLowerLinkDeviceStep (TM := TM) (TE := TE) (B := B) (G := G) (C := C) (O := O) driver now
      (IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih) :=
  PublicPollEgressAt.lower_step

theorem PublicPollEgressAt.lower_drain_aligned
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {socketHistory : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant}
    {start : State} {stack : Stack R MB} {dev : D} {prior continues changed : Bool} {linkHistory : List PollLinkEv}
    (run : LowerDrain driver now start.ifaceState.stack start.dev prior stack dev continues changed)
    (live : PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih
      start linkHistory) :
    EgressLinkDeviceReached driver now
      (fun state lh => PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor socketHistory ll il ih
        state lh ∧ (continues = true → IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4)
          (g4 := g4) (g6 := g6) (six := six) (ctor := ctor) pack ll il ih state.ifaceState.stack lh))
      start {start with ifaceState := {start.ifaceState with stack}, dev} linkHistory := by
  obtain ⟨⟨target, le, ie, ihe, lower⟩, ready, valid, socketHistory⟩ := live
  have extract :
      ∃ le' lhe' ie' ihe' frames ops,
        ColdWildcardLowerSteps driver now start.ifaceState.stack start.dev stack dev continues lhe' ihe' frames ∧
        ColdWildcardLowerReturn pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack stack (ll ++ le) linkHistory
          (il ++ ie) (ih ++ ihe) le' lhe' ie' ihe' ∧ changed = (prior || !frames.isEmpty) ∧
        (continues = true → IpLast6FreshAtPollClock stack) ∧
        LinkDeviceTransmitTrace driver now start.dev dev lhe' ops ∧
        ops.map (fun op => op.operation.emitted.val) = frames := by
    rcases lower with staged | aligned
    · exact coldWildcardStaged_lower_drain_device_transmit staged ready run
    · exact coldWildcardMany_lower_drain_device_transmit aligned ready run
  obtain ⟨le', lhe', ie', ihe', _, ops, _, reached, _, fresh, device, _⟩ := extract
  obtain ⟨sourceFields, addressFields, _⟩ := lower_drain_keeps_udp_source_fields run
  have aligned : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor stack
      (ll ++ (le ++ le')) (linkHistory ++ lhe') (il ++ (ie ++ ie')) (ih ++ (ihe ++ ihe')) := by
    simpa only [List.append_assoc] using reached.lower
  exact ⟨lhe', ops, ⟨⟨⟨target, le ++ le', ie ++ ie', ihe ++ ihe', Or.inr aligned⟩,
    reached.ready, valid.of_cache_eq sourceFields addressFields, socketHistory⟩,
    fun continues => ⟨fresh continues, _, _, _, aligned⟩⟩, device⟩

private theorem IndexedPublicPollEgressAt.lower_drain_aligned
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant}
    {start : State} {stack : Stack R MB} {dev : D} {prior continues changed : Bool} {linkHistory : List PollLinkEv}
    (run : LowerDrain driver now start.ifaceState.stack start.dev prior stack dev continues changed)
    (live : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      start linkHistory) :
    EgressLinkDeviceReached driver now
      (fun state lh => IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
        state lh ∧ (continues = true → IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4)
          (g4 := g4) (g6 := g6) (six := six) (ctor := ctor) pack ll il ih state.ifaceState.stack lh))
      start {start with ifaceState := {start.ifaceState with stack}, dev} linkHistory :=
  PublicPollEgressAt.lower_drain_aligned run live

private theorem IndexedPublicPollEgressAt.lower_drain
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant}
    {start : State} {stack : Stack R MB} {dev : D} {prior continues changed : Bool} {linkHistory : List PollLinkEv}
    (run : LowerDrain driver now start.ifaceState.stack start.dev prior stack dev continues changed)
    (live : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      start linkHistory) :
    EgressLinkDeviceReached driver now
      (fun state lh => IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
        state lh ∧ (continues = true → IpLast6FreshAtPollClock state.ifaceState.stack))
      start {start with ifaceState := {start.ifaceState with stack}, dev} linkHistory := by
  obtain ⟨suffix, ops, final, device⟩ :=
    IndexedPublicPollEgressAt.lower_drain_aligned run live
  exact ⟨suffix, ops, ⟨final.1, fun continues => (final.2 continues).1⟩, device⟩

/-- All administrative egress operations use their native readbacks. Only
the transport turn's local correspondence remains a parameter. -/
theorem IndexedPublicPollEgressAt.native_calls_of_turn
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant} {isIp : Bool}
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    (turn : ∀ {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D}
      {setOut : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {tcpDue udpMay changed marked : Bool} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
        start.sockets (tcpDue, udpMay) changed = ok (went, ifaceOut, devOut, setOut, marked) →
      IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih start lh ∧ IpLast6FreshAtPollClock start.ifaceState.stack →
      EgressLinkDeviceReached driver now
        (fun state lh => IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
          state lh ∧ (went = .Sent → IpLast6FreshAtPollClock state.ifaceState.stack))
        start ⟨ifaceOut, devOut, setOut⟩ lh) :
    FreshEgressNativeLinkDeviceLaws driver now tcp udp isIp
      (IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih) where
  clock _ live := ⟨live.lower, live.ready, live.sources, live.udpHistory⟩
  lower := IndexedPublicPollEgressAt.lower_step
  drain := IndexedPublicPollEgressAt.lower_drain
  expire ended live := PublicPollEgressAt.expire live ended
  turn := turn
  pull _ actual live := live.pull storage factsRead actual
  textWaits _ live := ⟨live.lower, live.ready, live.sources, live.udpHistory⟩
  sweep actual live := live.sweep actual

/-- Use the exact continued-drain readiness in the same native fold that
reads the administrative call and exact whole transport turn. -/
theorem IndexedPublicPollEgressAt.native_aligned_calls_of_turn
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant} {isIp : Bool}
    (storage : UdpStorageLaws (udpMemOf udp)) (factsRead : LayerFactsOf c₀ facts)
    (turn : ∀ {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D}
      {setOut : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {tcpDue udpMay changed marked : Bool} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
        start.sockets (tcpDue, udpMay) changed = ok (went, ifaceOut, devOut, setOut, marked) →
      IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih start lh ∧ IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
        (six := six) (ctor := ctor) pack ll il ih start.ifaceState.stack lh →
      EgressLinkDeviceReached driver now
        (fun state lh => IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
          state lh ∧ (went = .Sent → IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
            (six := six) (ctor := ctor) pack ll il ih state.ifaceState.stack lh))
        start ⟨ifaceOut, devOut, setOut⟩ lh) :
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp
      (IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih)
      (IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
        (six := six) (ctor := ctor) pack ll il ih) where
  clock _ live := ⟨live.lower, live.ready, live.sources, live.udpHistory⟩
  lower := IndexedPublicPollEgressAt.lower_step
  drain := IndexedPublicPollEgressAt.lower_drain_aligned
  expire ended live := PublicPollEgressAt.expire live ended
  turn := turn
  pull _ actual live := live.pull storage factsRead actual
  textWaits _ live := ⟨live.lower, live.ready, live.sources, live.udpHistory⟩
  sweep actual live := live.sweep actual

/-- Compose the actual public prefix and the same poll's scheduler. Local
device laws describe only the native calls the scheduler actually makes. -/
theorem public_indexed_udp_poll_device_history_of_turn_calls
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start finish : State} {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardEgressHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts)
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (maxTime : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    {turnReady : Stack R MB → List PollLinkEv → Prop}
    (native : ∀ (input : Input), EgressNativeLinkDeviceTurnLaws driver input.now tcp udp input.isIp
      (IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih) turnReady)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, finish.toTuple)) :
    ∃ (input : Input), ∃ rxFrames txFrames rxLog txLog target' le ie ihe,
      RxDeviceTrace driver input.now start.dev rxFrames input.state.dev ∧
      input.received = !rxFrames.isEmpty ∧
      LinkDeviceTransmitTrace driver input.now input.state.dev finish.dev txLog txFrames ∧
      LinkDeviceHistory driver start.dev (rxLog ++ txLog)
        [.receive input.now rxFrames, .transmit input.now txFrames] finish.dev ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor finish.ifaceState.stack
        target' (ll ++ le) (lh ++ (rxLog ++ txLog)) (il ++ ie) (ih ++ ihe) ∧
      NativeTransportRouteHistory ipCfg e4 g4 g6 six ctor (il ++ ie) ∧
      StackUdpSourcesValid finish.ifaceState.stack ∧ history.Reaches udp c₀ facts n finish.sockets := by
  obtain ⟨frames, _, timed, cfg, _, input, mid, _, _, target', le, rxLog, ie, ihe, advance, routes, _, next,
    deviceRx, received, exactRx, lowerRx, sourcesRx, udpRx, run, sweep, _, sameIface, sameDev⟩ :=
    public_indexed_udp_poll_to_staged_egress storage entries addresses pack laws hands ipMtu
      live layerFacts lower valid maxTime timeRead poll
  have entry : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      input.state (lh ++ rxLog) := by
    have timedReady := (advance_time_keeps_ready advance ready).1
    have cfgReady : LowerStackReady cfg.stack := by
      split at routes
      · exact (routes_due_keeps_ready routes timedReady).1
      · cases Library.ok_inj routes
        exact timedReady
    exact ⟨⟨target', le, ie, ihe, lowerRx⟩, next.keeps_lower_ready cfgReady, sourcesRx, udpRx⟩
  obtain ⟨txLog, txFrames, midLive, deviceTx⟩ :=
    egress_loop_device_reached_at_turns (native input) run entry
  have finalLive := (native input).sweep sweep midLive
  have sameState : {mid with sockets := finish.sockets} = finish := by
    cases finish
    simp only [EgressState.mk.injEq]
    exact ⟨sameIface, sameDev, trivial⟩
  rw [sameState] at finalLive
  have deviceTx' : LinkDeviceTransmitTrace driver input.now input.state.dev finish.dev txLog txFrames :=
    sameDev ▸ deviceTx
  have historyDevice : LinkDeviceHistory driver start.dev (rxLog ++ txLog)
      [.receive input.now frames, .transmit input.now txFrames] finish.dev := by
    have tx : LinkDeviceHistory driver input.state.dev txLog [.transmit input.now txFrames] finish.dev :=
      by simpa only [List.append_nil] using LinkDeviceHistory.transmit deviceTx' (.nil finish.dev)
    exact .receive deviceRx exactRx tx
  obtain ⟨targetFinal, leFinal, ieFinal, iheFinal, lowerFinal, routes⟩ := finalLive.transport_routes
  exact ⟨input, frames, txFrames, rxLog, txLog, targetFinal, leFinal, ieFinal, iheFinal, deviceRx, received,
    deviceTx', historyDevice, by simpa only [List.append_assoc] using lowerFinal, routes,
    finalLive.sources, finalLive.udpHistory⟩

theorem public_indexed_udp_poll_device_history_of_native_calls
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start finish : State} {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardEgressHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts)
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (maxTime : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (native : ∀ (input : Input), FreshEgressNativeLinkDeviceLaws driver input.now tcp udp input.isIp
      (IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih))
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, finish.toTuple)) :
    ∃ (input : Input), ∃ rxFrames txFrames rxLog txLog target' le ie ihe,
      RxDeviceTrace driver input.now start.dev rxFrames input.state.dev ∧
      input.received = !rxFrames.isEmpty ∧
      LinkDeviceTransmitTrace driver input.now input.state.dev finish.dev txLog txFrames ∧
      LinkDeviceHistory driver start.dev (rxLog ++ txLog)
        [.receive input.now rxFrames, .transmit input.now txFrames] finish.dev ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor finish.ifaceState.stack
        target' (ll ++ le) (lh ++ (rxLog ++ txLog)) (il ++ ie) (ih ++ ihe) ∧
      NativeTransportRouteHistory ipCfg e4 g4 g6 six ctor (il ++ ie) ∧
      StackUdpSourcesValid finish.ifaceState.stack ∧ history.Reaches udp c₀ facts n finish.sockets :=
  public_indexed_udp_poll_device_history_of_turn_calls storage entries addresses pack laws hands ipMtu
    live layerFacts lower valid ready maxTime timeRead native poll

#print axioms IndexedPublicPollEgressAt.lower_step
#print axioms IndexedPublicPollEgressAt.native_calls_of_turn
#print axioms IndexedPublicPollEgressAt.native_aligned_calls_of_turn
#print axioms public_indexed_udp_poll_device_history_of_turn_calls
#print axioms IndexedPublicPollEgressAt.pull
#print axioms IndexedPublicPollEgressAt.sweep
#print axioms IndexedPublicPollEgressAt.transport_routes
#print axioms public_indexed_udp_poll_device_history_of_native_calls

end StackGlue.Poll

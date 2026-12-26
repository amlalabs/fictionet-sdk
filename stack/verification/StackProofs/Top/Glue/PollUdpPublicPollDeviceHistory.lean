import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedContinuation
import StackProofs.Top.Glue.PollBuilderFirstPoll
import StackProofs.Top.Glue.PollLinkDeviceFramesFreshEgress
import StackProofs.Top.Glue.PollLinkDeviceFramesLower
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollNativeTransportRouteHistory
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedSchedule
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

#print axioms IndexedPublicPollEgressAt.lower_step
#print axioms IndexedPublicPollEgressAt.sweep
end StackGlue.Poll

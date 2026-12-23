import StackProofs.Top.Glue.PollPublicStandaloneEgressEntry
import StackProofs.Top.Glue.PollPublicStandaloneEgressQuiet
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixLower
import StackProofs.Top.Glue.PollUdpPublicResolvingTurn
import StackProofs.Effect.Stack.IsIpMedium

/-! # The public `InterfaceOf.poll_egress`, from any reached lookups

One call between two polls, from the state the caller holds to the one it gets
back, with the answer. `configured` is asked only of the `routes_due` this call
entered. `turns` is asked only of the loop this call ran: a transport turn runs
only at a state a lower drain let it reach. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

/-- The calls up to the loop, the loop and the sweep, with the history at the
loop's start. No premise on the loop. -/
theorem public_resolving_poll_egress
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start out : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts₀ n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih →
      StackUdpSourcesValid timed.stack → LowerStackReady timed.stack →
      ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih)
    (called : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed cfg synced isIp, ∃ (entry mid : State), ∃ changed swept,
    ∃ reached reports added lookupAdded target' le lhe ie ihe,
      StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept answer out ∧
      StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history (clockedSockets start.sockets timed.stack.last_now)
        synced entry.ifaceState entry.sockets
        reached reports ∧
      reached.At udp c₀ facts₀ n entry.sockets ∧
      ColdWildcardResolvingFollows history reached added lookupAdded reports ∧
      entry.sockets.udp.udp.send_error = none ∧ reached.base.refusal = none ∧
      (∀ i hop, reached.lookups i ≠ .failed hop) ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor entry.ifaceState.stack target'
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe ∧
      StackUdpSourcesValid entry.ifaceState.stack ∧ LowerStackReady entry.ifaceState.stack ∧
      StandaloneEgressLoop driver eff tcp udp isIp entry mid changed ∧
      (changed = false → TxGrantTrace driver eff start.dev [] out.dev) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, run⟩ :=
    (standalone_egress_run_iff driver tcp udp).mp called
  have timedLower := lower.advance_time ready run.advance
  have timedValid := valid.of_cache_eq
    (show timed.stack.sources = _ by rw [iface_advance_time_stack run.advance])
    (show timed.stack.addresses = _ by rw [iface_advance_time_stack run.advance])
  have timedReady := (advance_time_keeps_ready run.advance ready).1
  obtain ⟨target₁, le₁, lhe₁, ie₁, ihe₁, lower₁, quiet₁, unit₁, valid₁, ready₁⟩ :
      ∃ target₁ le lhe ie ihe, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor cfg.stack target₁
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe ∧
        StackUdpSourcesValid cfg.stack ∧ LowerStackReady cfg.stack := by
    have routes := run.routes
    cases marked : timed.changed with
    | false =>
      rw [marked] at routes
      simp only [Bool.false_eq_true, ↓reduceIte] at routes
      obtain rfl := Library.ok_inj routes
      exact ⟨target, [], [], [], [], by simpa using timedLower, rfl, by simp [IpEvDeltaNoUnit], timedValid, timedReady⟩
    | true =>
      rw [marked] at routes
      simp only [↓reduceIte] at routes
      obtain ⟨⟨target₁, le, lhe, ie, ihe, lower', quiet, unit⟩, sources, ready', _⟩ :=
        configured run.advance marked routes timedLower timedValid timedReady
      exact ⟨target₁, le, lhe, ie, ihe, lower', quiet, unit, sources, ready'⟩
  obtain ⟨reached, reports, le₂, lhe₂, ie₂, ihe₂, calls, lower₂, quiet₂, unit₂, valid₂, ready₂⟩ :=
    coldWildcardResolving_standalone_egress_entry (before := clockedSockets start.sockets timed.stack.last_now)
      storage entries addresses layerFacts.send_facts hands ipMtu lower₁
      valid₁ ready₁ live run.entered
  obtain ⟨at_, ⟨added, lookupAdded, follows⟩, free, refusal, settled⟩ := calls.reached live
  have loop := standalone_egress_loop_of_run run.loop
  refine ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, reached, reports, added, lookupAdded, target₁,
    le₁ ++ le₂, lhe₁ ++ lhe₂, ie₁ ++ ie₂, ihe₁ ++ ihe₂, run, calls, at_, follows, free, refusal, settled,
    by simpa only [List.append_assoc] using lower₂, by rw [linkDeviceFrames_append, quiet₁, quiet₂]; rfl,
    unit₁.append unit₂, valid₂, ready₂, loop, fun clear => ?_⟩
  subst clear
  rw [run.final, ← run.device]
  exact loop.no_frame

/-- The whole call with its device writes. They are the frames the Link history
gained in the loop, in order, and nothing was received. The UDP history goes on
to the sockets the caller gets back. -/
theorem public_resolving_poll_egress_device_history
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start out : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts₀ n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih →
      StackUdpSourcesValid timed.stack → LowerStackReady timed.stack →
      ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih)
    {turnReady : Stack R MB → List PollLinkEv → Prop}
    (turns : ∀ {eff : time.Instant} {isIp : Bool} {entry : State} {links : List PollLinkEv},
      Stack.is_ip_medium entry.ifaceState.stack = ok isIp →
      PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (history.Reaches udp c₀ facts₀ n) ll il ih entry links →
      EgressNativeLinkDeviceTurnLaws driver eff tcp udp isIp
        (PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor
          (fun set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr => history.Reaches udp c₀ facts₀ n set)
          ll il ih) turnReady)
    (called : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed frames quietLog txLog target' le ie ihe,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      linkDeviceFrames quietLog = [] ∧
      LinkDeviceTransmitTrace driver eff start.dev out.dev txLog frames ∧
      LinkDeviceHistory driver start.dev (quietLog ++ txLog) [.transmit eff frames] out.dev ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor out.ifaceState.stack target'
        (ll ++ le) (lh ++ (quietLog ++ txLog)) (il ++ ie) (ih ++ ihe) ∧
      NativeTransportRouteHistory ipCfg e4 g4 g6 six ctor (il ++ ie) ∧
      StackUdpSourcesValid out.ifaceState.stack ∧ LowerStackReady out.ifaceState.stack ∧
      history.Reaches udp c₀ facts₀ n out.sockets := by
  obtain ⟨eff, timed, _, _, _, entry, mid, _, _, reached, _, _, _, target₁, le₁, lhe₁, ie₁, ihe₁, run, _, at_,
    follows, _, _, _, lower₁, quiet, _, valid₁, ready₁, _, _⟩ :=
    public_resolving_poll_egress storage entries addresses pack laws hands ipMtu live layerFacts lower valid ready
      configured called
  have atEntry : PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (history.Reaches udp c₀ facts₀ n) ll il ih
      entry (lh ++ lhe₁) :=
    ⟨⟨target₁, le₁, ie₁, ihe₁, lower₁⟩, ready₁, valid₁, ⟨reached, _, _, at_, follows.events, follows.log⟩⟩
  have native := turns (eff := eff) run.medium atEntry
  obtain ⟨txLog, frames, atMid, device⟩ := egress_loop_device_reached_at_turns native run.loop atEntry
  have atOut := native.sweep run.sweep atMid
  rw [← run.final] at atOut
  have devEq : mid.dev = out.dev := (congrArg EgressState.dev run.final).symm
  rw [run.device, devEq] at device
  obtain ⟨target', le, ie, ihe, lower', routes⟩ := atOut.transport_routes
  refine ⟨eff, timed, frames, lhe₁, txLog, target', le, ie, ihe, run.advance, quiet, device, ?_,
    by simpa only [List.append_assoc] using lower', routes, atOut.sources, atOut.ready, atOut.udpHistory⟩
  exact .quiet quiet (by simpa only [List.append_nil] using LinkDeviceHistory.transmit device (.nil out.dev))

/-- The same with no premise on the loop, when Link is in the relation its
constructor selected for the medium. -/
theorem public_resolving_poll_egress_of_configured_link
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {linkCfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (pack : LinkBundlePack linkBase mtu LinkConfigEv) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (rel : pack.Rel₁ = configuredLinkRelForMedium linkCfg mtu medium)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start out : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory}
    {target : U64} {ll : List LinkConfigEv} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts₀ n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih →
      StackUdpSourcesValid timed.stack → LowerStackReady timed.stack →
      ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih)
    (called : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed frames quietLog txLog target' le ie ihe,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      linkDeviceFrames quietLog = [] ∧
      LinkDeviceTransmitTrace driver eff start.dev out.dev txLog frames ∧
      LinkDeviceHistory driver start.dev (quietLog ++ txLog) [.transmit eff frames] out.dev ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor out.ifaceState.stack target'
        (ll ++ le) (lh ++ (quietLog ++ txLog)) (il ++ ie) (ih ++ ihe) ∧
      NativeTransportRouteHistory ipCfg e4 g4 g6 six ctor (il ++ ie) ∧
      StackUdpSourcesValid out.ifaceState.stack ∧ LowerStackReady out.ifaceState.stack ∧
      history.Reaches udp c₀ facts₀ n out.sockets := by
  refine public_resolving_poll_egress_device_history (turnReady := IndexedPublicTransportReady (ipCfg := ipCfg)
      (e4 := e4) (g4 := g4) (g6 := g6) (six := six) (ctor := ctor) pack ll il ih)
    storage entries addresses pack laws hands ipMtu live layerFacts lower valid ready configured
    (fun {_ isIp entry _} read at_ => ?_) called
  have fixed : entry.ifaceState.stack.link.medium = medium := by
    have media : ∀ {link log links}, pack.Rel₁ link log links → link.medium = medium := fun related =>
      (configuredLinkRelForMedium_media (congrFun (congrFun (congrFun rel _) _) _ ▸ related)).1
    obtain ⟨_, _, _, _, staged | aligned⟩ := at_.lower
    · exact (laws.atTarget_fields staged.link).1.symm.trans (media (laws.at_target staged.link))
    · exact media aligned.link
  have selected : isIp = isIpMediumBool medium := by
    rw [← fixed]
    simp only [StackEffect.is_ip_medium_eq] at read
    cases is : entry.ifaceState.stack.link.medium <;> rw [is] at read <;> exact (Library.ok_inj read).symm
  exact public_resolving_native_link_device_calls_of_configured_link pack laws rel selected storage layerFacts

#print axioms public_resolving_poll_egress
#print axioms public_resolving_poll_egress_device_history
#print axioms public_resolving_poll_egress_of_configured_link

end StackGlue.Poll

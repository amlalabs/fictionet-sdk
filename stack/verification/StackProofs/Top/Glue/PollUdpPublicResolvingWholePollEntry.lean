import StackProofs.Top.Glue.PollUdpPublicResolvingWholePollTrace

/-! # The literal `pollBeforeEgress` from a reached stage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Trace" => PublicResolvingPollTrace R MB D TM UM TE UE B G C O U P Rows Addr E
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

/-- `pollBeforeEgress` as it ran, with the medium it selected. The trace names
only what the calls before egress left; its egress fields are free. -/
theorem public_resolving_poll_entered
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {input : Input}
    (layerFacts : LayerFactsOf c₀ facts₀)
    (stage : PublicResolvingStage udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n history target ll lh il ih start)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih →
      StackUdpSourcesValid timed.stack → LowerStackReady timed.stack →
      ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ t : Trace, t.input = input ∧
      PublicResolvingPollEntered driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n start timestamp history
        ll lh il ih t := by
  obtain ⟨mediumKept, selected, _⟩ := pollBeforeEgress_medium_and_isIp run
  obtain ⟨eff, timed, cfg, synced, advance, routes, sync, next⟩ :=
    pollBeforeEgress_first_socket_phase driver tcp udp run
  have stack := iface_advance_time_stack advance
  have timedLower := stage.lower.advance_time stage.ready advance
  have timedValid : StackUdpSourcesValid timed.stack := stage.sources.of_cache_eq (by rw [stack]) (by rw [stack])
  have timedReady := (advance_time_keeps_ready advance stage.ready).1
  have reached : ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih := by
    cases marked : timed.changed with
    | false =>
      simp only [marked, Bool.false_eq_true, ↓reduceIte] at routes
      obtain rfl := Library.ok_inj routes
      exact ⟨⟨target, [], [], [], [], by simpa using timedLower, rfl, by simp [IpEvDeltaNoUnit]⟩, timedValid,
        timedReady, rfl⟩
    | true =>
      simp only [marked, ↓reduceIte] at routes
      exact configured advance marked routes timedLower timedValid timedReady
  obtain ⟨cfgTarget, le, lhe, ie, ihe, cfgLower, noFrame, noUnit⟩ := reached.lower
  obtain ⟨first, firstReports, call⟩ :=
    FirstSocketSync.resolving (before := clockedSockets start.sockets timed.stack.last_now)
      storage addresses layerFacts.send_facts reached.sources stage.sockets sync
  obtain ⟨firstFollows, atFirst⟩ := call.followedBy stage.sockets
  have medium : input.isIp = isIpMediumBool cfg.stack.link.medium := by rw [reached.medium, stack]; exact selected
  obtain ⟨entry, reports, frames, le', lhe', ie', ihe', path, trace, flag, device, quiet, lower', valid', ready'⟩ :=
    coldWildcardResolving_first_sync_to_egress storage entries addresses layerFacts hands ipMtu medium cfgLower
      reached.sources reached.ready atFirst next
  obtain ⟨at_, follows, free, refusal, noneFailed⟩ := path.reached
  obtain ⟨added, lookupAdded, follows⟩ := firstFollows.trans follows
  have now : input.now = eff := by cases next <;> rfl
  refine ⟨{
    eff, timed, cfg, synced, input, mid := input.state, first, entry, last := entry, firstReports
    entryReports := reports, added, lookupAdded, received := frames, target := cfgTarget
    linkLog := le ++ le', linkEvents := lhe ++ lhe', ipLog := ie ++ ie', ipEvents := ihe ++ ihe', tcpIdle := false
    calls := [], changed := false, swept := false, sent := [], endTarget := target, sentLinkLog := []
    sentLinkEvents := [], sentIpLog := [], sentIpEvents := [] }, rfl, ?_⟩
  exact {
    native := run, medium := by rw [mediumKept]; exact selected, mediumKept, advance, routes, sync, syncCall := call
    next, path, follows, nothingOwed := free, noRefusal := refusal, noneFailed, now, device := now ▸ trace
    receivedAny := flag
    linkFrames := by rw [linkDeviceFrames_append, noFrame, List.nil_append, device]
    noIpUnit := noUnit.append quiet
    stage := ⟨at_, by simpa only [List.append_assoc] using lower', valid', ready'⟩ }

#print axioms public_resolving_poll_entered

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixContinue

/-! # The public poll to the literal input of egress, from any reached lookups -/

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

/-- One native public `poll` whose sockets have a history with any lookups: the
clock, the configure if the interface was marked, the first sync, the received
frames, the pulls, and the literal input, loop and sweep of egress.

`configured` is asked only of the `routes_due` this poll entered. -/
theorem public_resolving_udp_poll_to_egress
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
    {start finish : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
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
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, finish.toTuple)) :
    ∃ eff timed cfg synced, ∃ (input : Input) (mid : State) (first final : ColdWildcardResolvingHistory),
    ∃ firstReports reports added lookupAdded frames changed swept target' le lhe ie ihe,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      FirstSocketSync tcp udp cfg (clockedSockets start.sockets timed.stack.last_now) synced ∧
      ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n cfg history (clockedSockets start.sockets timed.stack.last_now) first synced
        firstReports ∧
      FirstSyncToEgress driver tcp udp cfg eff start.dev synced input ∧
      ColdWildcardResolvingToEgress driver tcp udp c₀ facts₀ n cfg eff start.dev first synced input final reports ∧
      final.At udp c₀ facts₀ n input.state.sockets ∧
      ColdWildcardResolvingFollows history final added lookupAdded (firstReports ++ reports) ∧
      input.state.sockets.udp.udp.send_error = none ∧ final.base.refusal = none ∧
      (∀ i hop, final.lookups i ≠ .failed hop) ∧
      input.now = eff ∧ RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧ IpEvDeltaNoUnit ihe ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor input.state.ifaceState.stack
        target' (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      StackUdpSourcesValid input.state.ifaceState.stack ∧ LowerStackReady input.state.ifaceState.stack ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, finish.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = finish.ifaceState ∧ mid.dev = finish.dev := by
  obtain ⟨input, mid, changed, swept, beforeEgress, egress, sweep, read, sameIface, sameDev⟩ :=
    (public_poll_run_iff driver tcp udp start finish timestamp answer).mp poll
  obtain ⟨eff, timed, cfg, synced, advance, routes, sync, next⟩ :=
    pollBeforeEgress_first_socket_phase driver tcp udp beforeEgress
  have stack := iface_advance_time_stack advance
  have timedLower := lower.advance_time ready advance
  have timedValid : StackUdpSourcesValid timed.stack := valid.of_cache_eq (by rw [stack]) (by rw [stack])
  have timedReady := (advance_time_keeps_ready advance ready).1
  -- The configure, when the interface was marked.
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
  obtain ⟨target', le, lhe, ie, ihe, cfgLower, noFrame, noUnit⟩ := reached.lower
  have liveClocked : history.At udp c₀ facts₀ n (clockedSockets start.sockets timed.stack.last_now) := by
    unfold ColdWildcardResolvingHistory.At at live ⊢; exact live
  obtain ⟨first, firstReports, call⟩ :=
    sync.resolving storage addresses layerFacts.send_facts reached.sources liveClocked
  obtain ⟨firstFollows, atFirst⟩ := call.followedBy liveClocked
  have medium : input.isIp = isIpMediumBool cfg.stack.link.medium := by
    rw [reached.medium, stack]; exact (pollBeforeEgress_medium_and_isIp beforeEgress).2.1
  obtain ⟨final, reports, frames, le', lhe', ie', ihe', path, trace, flag, device, quiet, lower', valid', ready'⟩ :=
    coldWildcardResolving_first_sync_to_egress storage entries addresses layerFacts hands ipMtu medium cfgLower
      reached.sources reached.ready atFirst next
  obtain ⟨at_, follows, free, refusal, noneFailed⟩ := path.reached
  obtain ⟨added, lookupAdded, follows⟩ := firstFollows.trans follows
  have now : input.now = eff := by cases next <;> rfl
  refine ⟨eff, timed, cfg, synced, input, mid, first, final, firstReports, reports, added, lookupAdded, frames, changed,
    swept, target', le ++ le', lhe ++ lhe', ie ++ ie', ihe ++ ihe', advance, routes, sync, call, next, path, at_,
    follows, free, refusal, noneFailed, now, now ▸ trace, flag, ?_, noUnit.append quiet, ?_, valid', ready', egress,
    sweep, read, sameIface, sameDev⟩
  · rw [linkDeviceFrames_append, noFrame, List.nil_append, device]
  · simpa only [List.append_assoc] using lower'

#print axioms public_resolving_udp_poll_to_egress

end StackGlue.Poll

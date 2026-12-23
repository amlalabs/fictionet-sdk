import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPrefix

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

theorem FirstSocketSync.reaches_indexed_udp
    (storage : UdpStorageLaws (udpMemOf udp))
    (addresses : UdpAddressesLawful udp)
    {cfg : iface.InterfaceOf R MB} {before synced : Socks}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    (layerFacts : LayerFactsOf c₀ facts)
    (valid : StackUdpSourcesValid cfg.stack)
    (live : history.At udp c₀ facts n before)
    (sync : FirstSocketSync tcp udp cfg before synced) :
    history.Reaches udp c₀ facts n synced := by
  cases sync with
  | matched _ => exact history.reaches_self live
  | regular _ _ native =>
    exact coldWildcardMany_sync_sockets_of_run storage addresses layerFacts.send_facts valid live native
  | @bootstrap _ needs _ _ _ native =>
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at native
      subst synced
      exact history.reaches_self live
    | true =>
      simp only [↓reduceIte] at native
      exact coldWildcardMany_sync_sockets_of_run storage addresses layerFacts.send_facts valid live native

/-- Carry reached indexed UDP through the actual public poll prefix without
a cold generation premise. The same Link history records the device frames. -/
theorem public_indexed_udp_poll_to_staged_egress
    (storage : UdpStorageLaws (udpMemOf udp))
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
    {start finish : State} {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardEgressHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpLayerTop.IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts)
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (maxTime : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, finish.toTuple)) :
    ∃ frames eff timed cfg synced,
    ∃ (input : Input) (mid : State),
    ∃ changed swept target' le lhe ie ihe,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      FirstSocketSync tcp udp cfg (clockedSockets start.sockets timed.stack.last_now) synced ∧
      FirstSyncToEgress driver tcp udp cfg eff start.dev synced input ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor input.state.ifaceState.stack
        target' (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      StackUdpSourcesValid input.state.ifaceState.stack ∧
      history.Reaches udp c₀ facts n input.state.sockets ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, finish.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = finish.ifaceState ∧ mid.dev = finish.dev := by
  obtain ⟨input, mid, changed, swept, beforeEgress, egress, rest⟩ :=
    (public_poll_run_iff driver tcp udp start finish timestamp answer).mp poll
  obtain ⟨eff, timed, cfg, synced, advance, routes, sync, next⟩ :=
    pollBeforeEgress_first_socket_phase driver tcp udp beforeEgress
  obtain ⟨target', cfgLink, cfgIp, staged, valid', cfgMedium⟩ :=
    coldWildcardStagedLower.first_poll (sockets := start.sockets) laws lower valid maxTime timeRead advance routes
  have readMedium : input.isIp = isIpMediumBool cfg.stack.link.medium := by
    rw [cfgMedium]
    exact (pollBeforeEgress_medium_and_isIp beforeEgress).2.1
  obtain ⟨hSync, esSync, reached, syncEq⟩ :=
    FirstSocketSync.reaches_indexed_udp (before := clockedSockets start.sockets timed.stack.last_now)
      storage addresses layerFacts valid' live sync
  obtain ⟨frames, le, lhe, ie, ihe, trace, flag, frameReads, last, validEgress, after⟩ :=
    coldWildcardMany_staged_first_sync_to_egress_device_frames storage entries addresses layerFacts hands ipMtu
      readMedium (Or.inl staged) valid' reached next
  obtain ⟨hFinal, esFinal, atFinal, finalEq⟩ := after
  have now : input.now = eff := by cases next <;> rfl
  refine ⟨frames, eff, timed, cfg, synced, input, mid, changed, swept, target', cfgLink ++ le, lhe,
    cfgIp ++ ie, ihe, advance, routes, sync, next, ?_, flag, frameReads, ?_, validEgress, ?_, egress, rest⟩
  · simpa only [now] using trace
  · simpa only [List.append_assoc] using last
  · exact ⟨hFinal, esSync.append esFinal, atFinal,
      by rw [finalEq, syncEq, ColdWildcardEgressEvents.append_assoc]⟩

#print axioms FirstSocketSync.reaches_indexed_udp
#print axioms public_indexed_udp_poll_to_staged_egress

end StackGlue.Poll

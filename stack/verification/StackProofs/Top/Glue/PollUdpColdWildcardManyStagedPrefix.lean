import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPrefix
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedContinuation

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

private theorem observed_cold_sends_keep_count {before after : UdpSocks} {calls observed}
    (run : PublicColdUdpSendObservations udp before calls after observed) :
    after.count = before.count := by
  induction run with
  | done => rfl
  | send _ reached _ _ _ ih =>
    have frame := congrArg sockets.udp.UdpSockets.count reached.socketsFrame
    exact ih.trans frame

/-- The chronological events and the indexed trackers after both native sync drains. -/
def ColdWildcardManySynced.history
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (_run : ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
      pre post esPre esPost oldAddrs) :
    ColdWildcardEgressHistory :=
  let addOrdinary := esPre ++ [.configured (.configure
        { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := oldAddrs
          z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
      esPost ++ [.refresh (udpSyncLive s.stack)]
  let addPulls := pullHistoryOfReports (coldWildcardOrdinaryReports
      (coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports (pre ++ post)))
  let addWildcards := coldWildcardSyncEvents (udpSyncLive s.stack) ss.udp.udp refusal (pre ++ post) tracked
  ⟨⟨l ++ addOrdinary, h ++ addPulls, wcLog ++ addWildcards⟩,
    coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) tracked, none⟩

private theorem ColdWildcardManySynced.reached_history
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (run : ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
      pre post esPre esPost oldAddrs)
    (count : ss.udp.count = n) : run.history.At udp c₀ facts₀ n ss' := by
  have frame := congrArg (fun s : Socks => s.udp.count) run.ret.fields
  exact ⟨frame.trans count, Or.inl run.rel⟩

/-- Same-call reach from a real sequence of cold wildcard sends through the
clock update, slow sync, receive and pulls to the public poll's egress loop. -/
theorem public_cold_udp_sends_to_staged_egress_device_frames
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
    {start finish : State} {queued : UdpSocks}
    {calls : List (sockets.UdpHandle × Slice U8 × sockets.udp.UdpTo)}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpLayerTop.IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (native : PublicColdUdpSendRun udp start.sockets.udp calls queued)
    (udpLive : RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n start.sockets.udp.udp l h)
    (count : start.sockets.udp.count = n)
    (facts : LayerFactsOf c₀ facts₀)
    (cold : start.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (marked : StackConfigGenMarked start.ifaceState.stack.config_gen)
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (maxTime : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      { start.sockets with udp := queued } = ok (answer, finish.toTuple)) :
    ∃ observed frames eff timed cfg synced pre post esPre esPost oldAddrs,
    ∃ (input : Input) (mid : State),
    ∃ changed swept target' le lhe ie ihe,
    ∃ (history : ColdWildcardEgressHistory) (added : ColdWildcardEgressEvents),
      PublicColdUdpSendObservations udp start.sockets.udp calls queued observed ∧ observed.length = calls.length ∧
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp cfg
        (clockedSockets {start.sockets with udp := queued} timed.stack.last_now) = ok synced ∧
      FirstSyncToEgress driver tcp udp cfg eff start.dev synced input ∧
      (∃ syncRel : ColdWildcardManySynced tcp udp cfg
          (clockedSockets {start.sockets with udp := queued} timed.stack.last_now) synced
          c₀ facts₀ n l h (observed.map fun item => ⟨item.1, item.2, .unchecked⟩) none
          (observed.map fun item => .enqueueUnchecked item.1 item.2) pre post esPre esPost oldAddrs,
        history.events = syncRel.history.events.append added) ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor input.state.ifaceState.stack
        target' (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      StackUdpSourcesValid input.state.ifaceState.stack ∧
      history.At udp c₀ facts₀ n input.state.sockets ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, finish.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = finish.ifaceState ∧ mid.dev = finish.dev := by
  obtain ⟨observed, eff, timed, cfg, synced, _, pre, post, esPre, esPost, oldAddrs, input, mid, changed, swept,
    sendObs, sendLength, advance, routes, _, sync, syncRel, beforeEgress, next, egress, finish⟩ :=
    public_cold_udp_sends_first_poll storage entries addresses native udpLive facts cold marked lower.ip valid poll
  obtain ⟨target', cfgLink, cfgIp, staged, valid', cfgMedium⟩ :=
    coldWildcardStagedLower.first_poll (sockets := {start.sockets with udp := queued})
      laws lower valid maxTime timeRead advance routes
  have startMedium := (pollBeforeEgress_medium_and_isIp beforeEgress).2.1
  have readMedium : input.isIp = isIpMediumBool cfg.stack.link.medium := by
    rw [cfgMedium]
    exact startMedium
  have count' : queued.count = n := (observed_cold_sends_keep_count sendObs).trans count
  have initial := syncRel.reached_history count'
  obtain ⟨frames, le, lhe, ie, ihe, trace, flag, frameReads, last, validEgress, after⟩ :=
    coldWildcardMany_staged_first_sync_to_egress_device_frames storage entries addresses facts hands ipMtu readMedium
      (Or.inl staged) valid' initial next
  obtain ⟨history, added, hist, eq⟩ := after
  have now : input.now = eff := by cases next <;> rfl
  refine ⟨observed, frames, eff, timed, cfg, synced, pre, post, esPre, esPost, oldAddrs, input, mid,
    changed, swept, target', cfgLink ++ le, lhe, cfgIp ++ ie, ihe, history, added, sendObs, sendLength,
    advance, routes, sync, next, ⟨syncRel, eq⟩, ?_, flag, frameReads, ?_, validEgress, hist, egress, finish⟩
  · simpa only [now] using trace
  · simpa only [List.append_assoc] using last

theorem public_cold_udp_sends_to_staged_egress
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
    {start finish : State} {queued : UdpSocks}
    {calls : List (sockets.UdpHandle × Slice U8 × sockets.udp.UdpTo)}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpLayerTop.IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (native : PublicColdUdpSendRun udp start.sockets.udp calls queued)
    (udpLive : RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n start.sockets.udp.udp l h)
    (count : start.sockets.udp.count = n)
    (facts : LayerFactsOf c₀ facts₀)
    (cold : start.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (marked : StackConfigGenMarked start.ifaceState.stack.config_gen)
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (maxTime : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      { start.sockets with udp := queued } = ok (answer, finish.toTuple)) :
    ∃ observed frames eff timed cfg synced pre post esPre esPost oldAddrs,
    ∃ (input : Input) (mid : State),
    ∃ changed swept target' le lhe ie ihe,
    ∃ (history : ColdWildcardEgressHistory) (added : ColdWildcardEgressEvents),
      PublicColdUdpSendObservations udp start.sockets.udp calls queued observed ∧ observed.length = calls.length ∧
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp cfg
        (clockedSockets {start.sockets with udp := queued} timed.stack.last_now) = ok synced ∧
      FirstSyncToEgress driver tcp udp cfg eff start.dev synced input ∧
      (∃ syncRel : ColdWildcardManySynced tcp udp cfg
          (clockedSockets {start.sockets with udp := queued} timed.stack.last_now) synced
          c₀ facts₀ n l h (observed.map fun item => ⟨item.1, item.2, .unchecked⟩) none
          (observed.map fun item => .enqueueUnchecked item.1 item.2) pre post esPre esPost oldAddrs,
        history.events = syncRel.history.events.append added) ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor input.state.ifaceState.stack
        target' (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      StackUdpSourcesValid input.state.ifaceState.stack ∧
      history.At udp c₀ facts₀ n input.state.sockets ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, finish.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = finish.ifaceState ∧ mid.dev = finish.dev := by
  obtain ⟨observed, frames, eff, timed, cfg, synced, pre, post, esPre, esPost, oldAddrs, input, mid,
    changed, swept, target', le, lhe, ie, ihe, history, added, sendObs, sendLength, advance, routes,
    sync, next, histories, trace, flag, _, reached, validEgress, live, egress, finish⟩ :=
    public_cold_udp_sends_to_staged_egress_device_frames
      storage entries addresses pack laws hands ipMtu native udpLive count facts cold marked lower
      valid maxTime timeRead poll
  exact ⟨observed, frames, eff, timed, cfg, synced, pre, post, esPre, esPost, oldAddrs, input, mid,
    changed, swept, target', le, lhe, ie, ihe, history, added, sendObs, sendLength, advance, routes,
    sync, next, histories, trace, flag, reached, validEgress, live, egress, finish⟩

#print axioms public_cold_udp_sends_to_staged_egress_device_frames
#print axioms public_cold_udp_sends_to_staged_egress

end StackGlue.Poll

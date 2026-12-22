import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicAcquisition
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPullLower
import StackProofs.Top.Glue.PollConfiguredNativeHooks

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerRfc UdpLayerTop Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}

/-- From the exact first native sync to the same egress input, on the normal
or acquisition path. Every received frame, lower event, socket pull and
source-cache update comes from one of that input's actual native calls. -/
theorem coldWildcardMany_first_sync_to_egress
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (layerFacts : LayerFactsOf cfg facts)
    {pack : LinkBundlePack linkBase mtu E}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start : iface.InterfaceOf R MB} {tick : time.Instant} {dev : D} {synced : Socks}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {history : ColdWildcardEgressHistory}
    (medium : input.isIp = isIpMediumBool start.stack.link.medium)
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.stack ll lh il ih)
    (valid : StackUdpSourcesValid start.stack)
    (initial : history.At udp cfg facts n synced)
    (run : FirstSyncToEgress driver tcp udp start tick dev synced input) :
    ∃ frames le lhe ie ihe, RxDeviceTrace driver tick dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor input.state.ifaceState.stack
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      StackUdpSourcesValid input.state.ifaceState.stack ∧
      history.Reaches udp cfg facts n input.state.sockets := by
  cases run with
  | @regular _ _ _ _ beforeRxIface rxIface _ _ _ _ _ firstPull rx pull =>
    obtain ⟨firstReach, beforeRxValid, le0, lhe0, ie0, ihe0, beforeRxLower⟩ :=
      coldWildcardMany_public_pull_with_lower_of_run storage addresses layerFacts.send_facts
        hands ipMtu lower valid initial firstPull
    obtain ⟨hFirst, esFirst, hFirstLive, hFirstEq⟩ := firstReach
    have firstMed : beforeRxIface.stack.link.medium = start.stack.link.medium :=
      pull_phase_keeps_medium tcp udp firstPull
    obtain ⟨isIp, isEth, _⟩ := medium_of_isIpMediumBool (medium.trans (congrArg isIpMediumBool firstMed.symm))
    obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, afterRx, udpRx⟩ :=
      coldWildcardMany_public_receive_of_run storage entries layerFacts pack hands ipMtu
        (fun _ => ⟨isIp, isEth⟩) beforeRxLower hFirstLive rx
    have validRx : StackUdpSourcesValid rxIface.stack := by
      obtain ⟨primary, addresses⟩ := receive_frames_keeps_udp_source_fields _ false driver tcp udp rx
      exact beforeRxValid.of_cache_eq primary addresses
    obtain ⟨afterPull, validPull, le', lhe', ie', ihe', lowerPull⟩ :=
      coldWildcardMany_public_pull_with_lower_of_run storage addresses layerFacts.send_facts
        hands ipMtu afterRx validRx udpRx pull
    obtain ⟨last, added, lastLive, eq⟩ := afterPull
    refine ⟨frames, (le0 ++ le) ++ le', (lhe0 ++ lhe) ++ lhe', (ie0 ++ ie) ++ ie', (ihe0 ++ ihe) ++ ihe',
      trace, flag, ?_, validPull, last, (esFirst.append ⟨es, hs, []⟩).append added, lastLive, ?_⟩
    · simpa only [List.append_assoc] using lowerPull
    · rw [eq, hFirstEq]; simp only [ColdWildcardEgressEvents.append_assoc]
  | @bootstrap _ _ active _ _ _ firstSockets beforeRxSockets waiting _ _
      beforeRxIface rxIface _ _ _ _ refresh firstPull prepare acquire rx clear lastPull _ =>
    have firstLive : history.At udp cfg facts n firstSockets := by
      have udpEq := refresh_ipv4_bootstrap_udp_frame refresh
      unfold ColdWildcardEgressHistory.At at *
      rw [udpEq]
      exact initial
    obtain ⟨firstReach, beforeRxValid, le, lhe, ie, ihe, beforeRxLower⟩ :=
      coldWildcardMany_public_pull_with_lower_of_run storage addresses layerFacts.send_facts
        hands ipMtu lower valid firstLive firstPull
    obtain ⟨hFirst, esFirst, hFirstLive, hFirstEq⟩ := firstReach
    obtain ⟨hPrepared, esPrep, hPrepLive, hPrepEq⟩ :=
      coldWildcardMany_prepare_sockets_bootstrap_of_run storage addresses layerFacts.send_facts
        beforeRxValid hFirstLive prepare
    obtain ⟨acqValid, _, _, acqLower⟩ := coldWildcardIngress_set_acquiring4 beforeRxLower beforeRxValid acquire
    obtain ⟨frames, le', lhe', ie', ihe', es, hs, trace, flag, afterRx, udpRx⟩ :=
      coldWildcardMany_public_receive_of_run storage entries layerFacts pack hands ipMtu
        (fun inactive => by cases inactive) acqLower hPrepLive rx
    have validRx : StackUdpSourcesValid rxIface.stack := by
      obtain ⟨primary, addr⟩ := receive_frames_keeps_udp_source_fields false true driver tcp udp rx
      exact acqValid.of_cache_eq primary addr
    obtain ⟨clearValid, _, _, clearLower⟩ := coldWildcardIngress_set_acquiring4 afterRx validRx clear
    obtain ⟨finalReach, finalValid, le'', lhe'', ie'', ihe'', finalLower⟩ :=
      coldWildcardMany_public_pull_with_lower_of_run storage addresses layerFacts.send_facts
        hands ipMtu clearLower clearValid udpRx lastPull
    obtain ⟨last, esLast, lastLive, lastEq⟩ := finalReach
    let enable := match beforeRxIface.stack.link.medium with | .Ethernet => active | .Ip => false
    let clearEnabled := match rxIface.stack.link.medium with | .Ethernet => false | .Ip => false
    let acquireEvents : List IpNativeRoutedEv := [.evolved (.normal (.setAcquiring4 enable))]
    let clearEvents : List IpNativeRoutedEv := [.evolved (.normal (.setAcquiring4 clearEnabled))]
    let acquireHistory : List IpEv := [.above (.call (.acquiring enable))]
    let clearHistory : List IpEv := [.above (.call (.acquiring clearEnabled))]
    refine ⟨frames, (le ++ le') ++ le'', (lhe ++ lhe') ++ lhe'',
      (((ie ++ acquireEvents) ++ ie') ++ clearEvents) ++ ie'',
      (((ihe ++ acquireHistory) ++ ihe') ++ clearHistory) ++ ihe'', trace, flag, ?_, finalValid,
      last, ((esFirst.append esPrep).append ⟨es, hs, []⟩).append esLast, lastLive, ?_⟩
    · simp only [List.append_assoc, acquireEvents, clearEvents, acquireHistory, clearHistory, enable,
        clearEnabled] at finalLower ⊢
      exact finalLower
    · rw [lastEq, hPrepEq, hFirstEq]
      simp only [ColdWildcardEgressEvents.append_assoc]

#print axioms coldWildcardMany_first_sync_to_egress

end StackGlue.Poll

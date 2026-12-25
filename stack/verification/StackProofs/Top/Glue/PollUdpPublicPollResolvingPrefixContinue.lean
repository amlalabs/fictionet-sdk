import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixPull
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixReceive
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixLower
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixTokens
import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! # From the first socket sync to egress while cold wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the receipt of the whole path says at egress: the history there, what it
added, and that no SEND error is owed and no lookup is left that had failed. -/
theorem ColdWildcardResolvingToEgress.reached {cfg : iface.InterfaceOf R MB} {eff : time.Instant} {dev : D}
    {history final : ColdWildcardResolvingHistory} {synced : Socks} {input : Input} {reports : List TransportReport}
    (path : ColdWildcardResolvingToEgress driver tcp udp c₀ facts₀ n cfg eff dev history synced input final reports) :
    final.At udp c₀ facts₀ n input.state.sockets ∧ history.FollowedBy final reports ∧
      input.state.sockets.udp.udp.send_error = none ∧ final.base.refusal = none ∧
      ∀ i hop, final.lookups i ≠ .failed hop := by
  obtain ⟨at_, follows, free⟩ : final.At udp c₀ facts₀ n input.state.sockets ∧ history.FollowedBy final reports ∧
      input.state.sockets.udp.udp.send_error = none := by
    cases path with
    | regular _ firstPhase _ _ _ phase =>
      obtain ⟨firstFollows, _, _⟩ := firstPhase.followedBy
      obtain ⟨follows, at_, free⟩ := phase.followedBy
      exact ⟨at_, firstFollows.trans ((ColdWildcardResolvingHistory.followedBy_arrived _ _ _).trans follows), free⟩
    | acquiring _ _ firstPhase _ ready _ _ _ _ _ lastPhase _ =>
      obtain ⟨_, _, sync, _, _⟩ := ready
      obtain ⟨first, _, _⟩ := firstPhase.followedBy
      obtain ⟨last, at_, free⟩ := lastPhase.followedBy
      have whole := (first.trans sync.followedBy.1).trans
        ((ColdWildcardResolvingHistory.followedBy_arrived _ _ _).trans last)
      exact ⟨at_, by simpa only [List.append_nil, List.nil_append] using whole, free⟩
  exact ⟨at_, follows, free, at_.settled free⟩

/-- The regular and the acquiring path, from any reached lookups. -/
theorem coldWildcardResolving_first_sync_to_egress
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (layerFacts : LayerFactsOf c₀ facts₀)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {cfg : iface.InterfaceOf R MB} {eff : time.Instant} {dev : D} {synced : Socks} {input : Input}
    {history : ColdWildcardResolvingHistory} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (medium : input.isIp = isIpMediumBool cfg.stack.link.medium)
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor cfg.stack target ll lh il ih)
    (valid : StackUdpSourcesValid cfg.stack) (ready : LowerStackReady cfg.stack)
    (initial : history.At udp c₀ facts₀ n synced)
    (run : FirstSyncToEgress driver tcp udp cfg eff dev synced input) :
    ∃ final reports frames le lhe ie ihe,
      ColdWildcardResolvingToEgress driver tcp udp c₀ facts₀ n cfg eff dev history synced input final reports ∧
      RxDeviceTrace driver eff dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧ IpEvDeltaNoUnit ihe ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor input.state.ifaceState.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      StackUdpSourcesValid input.state.ifaceState.stack ∧ LowerStackReady input.state.ifaceState.stack := by
  have sendFacts := layerFacts.send_facts
  cases run with
  | @regular _ _ _ _ beforeRxIface rxIface _ _ _ _ _ firstPull rx pull =>
    obtain ⟨_, firstQueued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp initial
    obtain ⟨pulled, firstReports, le0, lhe0, ie0, ihe0, firstPhase, firstValid, firstLower, noFirst, noFirstUnit⟩ :=
      coldWildcardResolving_pull_phase storage entries addresses sendFacts hands ipMtu lower valid firstQueued firstPull
    have firstMed : beforeRxIface.stack.link.medium = cfg.stack.link.medium :=
      pull_phase_keeps_medium tcp udp firstPull
    obtain ⟨isIp, isEth, _⟩ := medium_of_isIpMediumBool (medium.trans (congrArg isIpMediumBool firstMed.symm))
    have readyPre := (pull_phase_keeps_ready tcp udp firstPull ready).1
    obtain ⟨_, atPulled, _⟩ := firstPhase.followedBy
    obtain ⟨tagged, queued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp atPulled
    obtain ⟨frames, le, lhe, ie, ihe, events, pulls, trace, flag, afterRx, arrived, device, quiet⟩ :=
      coldWildcardResolving_receive_device_frames tcp udp storage entries layerFacts pack laws hands ipMtu
        (fun _ => ⟨isIp, isEth⟩) firstLower queued rx
    obtain ⟨primary, cached, _⟩ := receive_frames_keeps_udp_source_fields _ false driver tcp udp rx
    have readyRx := (receive_frames_keeps_ready _ _ driver tcp udp rx readyPre).1
    obtain ⟨final, reports, le', lhe', ie', ihe', phase, validPull, lowerPull, noFrame, noUnit⟩ :=
      coldWildcardResolving_pull_phase storage entries addresses sendFacts hands ipMtu afterRx
        (firstValid.of_cache_eq primary cached) arrived.at_ pull
    refine ⟨final, firstReports ++ reports, frames, (le0 ++ le) ++ le', (lhe0 ++ lhe) ++ lhe',
      (ie0 ++ ie) ++ ie', (ihe0 ++ ihe) ++ ihe', .regular firstPull firstPhase rx arrived pull phase,
      trace, flag, ?_, (noFirstUnit.append quiet).append noUnit, ?_, validPull, (pull_phase_keeps_ready tcp udp pull readyRx).1⟩
    · simp only [linkDeviceFrames_append, noFirst, device, noFrame, List.nil_append, List.append_nil]
    · simpa only [List.append_assoc] using lowerPull
  | @bootstrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ refresh firstPull prepare acquire rx clear lastPull isIp =>
    obtain ⟨_, firstQueued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp (initial.refreshed refresh)
    obtain ⟨pulled, first, le, lhe, ie, ihe, firstPhase, firstValid, firstLower, noFirst, noFirstUnit⟩ :=
      coldWildcardResolving_pull_phase storage entries addresses sendFacts hands ipMtu lower valid firstQueued firstPull
    have firstReady := (pull_phase_keeps_ready tcp udp firstPull ready).1
    obtain ⟨prepared, readied⟩ := coldWildcardResolving_prepare_sockets_bootstrap storage addresses
      firstValid firstPhase.followedBy.2.1 prepare
    have atPrepared := by cases readied with | mk _ _ _ _ at_ => exact at_
    obtain ⟨_, queued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp atPrepared
    obtain ⟨acqValid, ie₁, ihe₁, acqLower, acqUnit⟩ := firstLower.acquiring firstValid acquire
    obtain ⟨frames, le₂, lhe₂, ie₂, ihe₂, events, pulls, trace, flag, afterRx, arrived, device, rxUnit⟩ :=
      coldWildcardResolving_receive_device_frames tcp udp storage entries layerFacts pack laws hands ipMtu
        (fun inactive => by cases inactive) acqLower queued rx
    obtain ⟨primary, cached, _⟩ := receive_frames_keeps_udp_source_fields false true driver tcp udp rx
    obtain ⟨clearValid, ie₃, ihe₃, clearLower, clearUnit⟩ :=
      afterRx.acquiring (acqValid.of_cache_eq primary cached) clear
    obtain ⟨final, last, le₄, lhe₄, ie₄, ihe₄, lastPhase, lastValid, lastLower, noLast, noLastUnit⟩ :=
      coldWildcardResolving_pull_phase storage entries addresses sendFacts hands ipMtu clearLower clearValid
        arrived.at_ lastPull
    have readyRx := (receive_frames_keeps_ready _ _ driver tcp udp rx
      (set_acquiring4_keeps_ready acquire firstReady).1).1
    refine ⟨final, _, frames, le ++ (le₂ ++ le₄), lhe ++ (lhe₂ ++ lhe₄), ie ++ (ie₁ ++ (ie₂ ++ (ie₃ ++ ie₄))),
      ihe ++ (ihe₁ ++ (ihe₂ ++ (ihe₃ ++ ihe₄))),
      .acquiring refresh firstPull firstPhase prepare readied acquire rx arrived clear lastPull lastPhase isIp,
      trace, flag, ?_, noFirstUnit.append (acqUnit.append (rxUnit.append (clearUnit.append noLastUnit))), ?_, lastValid,
      (pull_phase_keeps_ready tcp udp lastPull (set_acquiring4_keeps_ready clear readyRx).1).1⟩
    · rw [linkDeviceFrames_append, linkDeviceFrames_append, noFirst, noLast, device, List.append_nil, List.nil_append]
    · simpa only [List.append_assoc] using lastLower

#print axioms ColdWildcardResolvingToEgress.reached
#print axioms coldWildcardResolving_first_sync_to_egress

end StackGlue.Poll

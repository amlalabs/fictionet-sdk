import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixSync
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressNotice
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull

/-! # The native pull phase while cold wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Native `pull_phase` from any reached lookups: every call in it, and the Link
and IP it left. No frame crosses the device. -/
theorem coldWildcardResolving_pull_phase
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    {history : ColdWildcardResolvingHistory} {tagged : List (Usize × Udp.Host.PendingSend)} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.stack)
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after)) :
    ∃ last reports le lhe ie ihe,
      ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n start history tagged before quiet final last after reports ∧
      StackUdpSourcesValid final.stack ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
  have valid' := pull_phase_preserves_udp_sources tcp udp valid (fun path copy => by
    rcases path with rfl | ⟨_, native⟩
    · exact live.ip.stack_copied_udpSourcesValid copy
    · obtain ⟨_, _, _, _, reached⟩ := live.drain_link_up hands ipMtu native
      exact reached.ip.stack_copied_udpSourcesValid copy) run
  obtain ⟨lower, notified, changed, pulled, link, transport, refreshed, fields, rfl, native⟩ :=
    pull_phase_transport_steps tcp udp run
  -- The link notices, for the sockets and for Link and IP.
  obtain ⟨noticed, tagged', notices, le, lhe, ie, ihe, phase, noted, atNoticed, reached, noFrame, noUnit⟩ :
      ∃ noticed tagged' notices le lhe ie ihe,
        ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n start.stack history tagged before
          lower noticed tagged' notified notices ∧
        UdpEntriesNoted udp before.udp notified.udp (udpFailureNotes notices) ∧
        noticed.AtQueued udp c₀ facts₀ n notified tagged' ∧
        ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor lower target
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe := by
    split at link
    · obtain ⟨_, _, noticed, tagged', notices, steps, settled⟩ :=
        coldWildcardResolving_drain_link_up_steps tcp udp storage entries initial link
      obtain ⟨le, lhe, ie, ihe, reached, noFrame, noUnit⟩ := live.drain_link_up_device_frames_ip_delta hands ipMtu link
      exact ⟨noticed, tagged', notices, le, lhe, ie, ihe, .drained steps settled, steps.entries entries, steps.at_,
        reached, noFrame, noUnit⟩
    · rename_i idle
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj link
      exact ⟨history, tagged, [], [], [], [], [], .quiet (Bool.eq_false_iff.mpr idle) initial, .of_udp entries rfl,
        initial, by simpa using live, rfl, by simp [IpEvDeltaNoUnit]⟩
  -- Both transports, at that stack's clock.
  obtain ⟨tcpReads, middle, taken, reports, reads, owed, calls, atTaken, free, how⟩ :=
    coldWildcardResolving_pull_transports_of_run storage sendFacts transport
      (ColdWildcardResolvingHistory.at_iff_queued.mpr ⟨_, atNoticed⟩)
  -- The second sync.
  obtain ⟨last, synced, call⟩ : ∃ last synced,
      ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n final taken pulled last after synced := by
    cases native with
    | unchanged | current _ => exact ⟨_, _, .kept atTaken⟩
    | changed _ sync =>
      exact coldWildcardResolving_sync_call (needs := true) storage addresses sendFacts valid' atTaken sync
  exact ⟨last, _, le, lhe, ie, ihe,
    .mk phase noted ⟨transport, ⟨tcpReads, middle, reads, owed, calls, how⟩, atTaken, free⟩ refreshed fields native
      call, valid', reached.sync6 refreshed, noFrame, noUnit⟩

#print axioms coldWildcardResolving_pull_phase

end StackGlue.Poll

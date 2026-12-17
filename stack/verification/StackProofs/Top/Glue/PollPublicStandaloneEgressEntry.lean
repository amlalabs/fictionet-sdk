import StackProofs.Top.Glue.PollPublicStandaloneEgressState
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixPull
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixTokens

/-! # From the configured interface to the loop of `poll_egress` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the receipt says where the loop starts. No SEND error is owed there, so
no refusal is left to hand up and no lookup is left that had failed. -/
theorem StandaloneEgressResolving.reached {cfg final : iface.InterfaceOf R MB}
    {history reached : ColdWildcardResolvingHistory} {before synced last : Socks} {reports : List TransportReport}
    (calls : StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history before synced final last reached reports)
    (initial : history.At udp c₀ facts₀ n before) :
    reached.At udp c₀ facts₀ n last ∧ history.FollowedBy reached reports ∧
      last.udp.udp.send_error = none ∧ reached.base.refusal = none ∧ ∀ i hop, reached.lookups i ≠ .failed hop := by
  suffices h : reached.At udp c₀ facts₀ n last ∧ history.FollowedBy reached reports ∧
      last.udp.udp.send_error = none from ⟨h.1, h.2.1, h.2.2, h.1.settled h.2.2⟩
  cases calls with
  | pulled sync _ phase =>
    obtain ⟨follows, at_, free⟩ := phase.followedBy
    exact ⟨at_, (sync.followedBy initial).1.trans follows, free⟩
  | acquiring sync _ _ phase _ prepared =>
    obtain ⟨follows, atPulled, free⟩ := phase.followedBy
    obtain ⟨_, _, again, refresh, at_⟩ := prepared
    refine ⟨at_, ((sync.followedBy initial).1.trans follows).trans (again.followedBy atPulled).1, ?_⟩
    rw [refresh_ipv4_bootstrap_udp_frame refresh]
    cases again with
    | kept _ => exact free
    | synced _ receipt => rw [receipt.table.fields]

/-- Every call before the loop, from any reached lookups. No frame crosses the
device, which none of them takes. -/
theorem coldWildcardResolving_standalone_egress_entry
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {cfg final : iface.InterfaceOf R MB} {before synced last : Socks} {history : ColdWildcardResolvingHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor cfg.stack target ll lh il ih)
    (valid : StackUdpSourcesValid cfg.stack) (ready : LowerStackReady cfg.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (run : StandaloneEgressEntry tcp udp cfg before synced final last) :
    ∃ reached reports le lhe ie ihe,
      StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history before synced final last reached reports ∧
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe ∧
      StackUdpSourcesValid final.stack ∧ LowerStackReady final.stack := by
  -- One sync, or none.
  have synced_ : ∀ {needs : Bool},
      (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp cfg before else ok before) = ok synced →
      ∃ first r, ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n cfg history before first synced r ∧
        first.At udp c₀ facts₀ n synced := fun sync => by
    obtain ⟨first, r, call⟩ := coldWildcardResolving_sync_call storage addresses sendFacts valid initial sync
    exact ⟨first, r, call, (call.followedBy initial).2⟩
  have pulled_ : ∀ {set after : Socks} {quiet : Bool} {first : ColdWildcardResolvingHistory},
      iface.InterfaceOf.pull_phase tcp udp cfg set = ok (quiet, final, after) → first.At udp c₀ facts₀ n set →
      ∃ tagged middle r le lhe ie ihe,
        ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n cfg first tagged set quiet final middle after r ∧
        ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor final.stack target
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe ∧
        StackUdpSourcesValid final.stack ∧ LowerStackReady final.stack := fun pull at_ => by
    obtain ⟨tagged, queued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp at_
    obtain ⟨middle, r, le, lhe, ie, ihe, phase, valid', lower', quiet_, unit⟩ :=
      coldWildcardResolving_pull_phase storage entries addresses sendFacts hands ipMtu lower valid queued pull
    exact ⟨tagged, middle, r, le, lhe, ie, ihe, phase, lower', quiet_, unit, valid',
      (pull_phase_keeps_ready tcp udp pull ready).1⟩
  have usual : ∀ {needs quiet : Bool},
      (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp cfg before else ok before) = ok synced →
      iface.InterfaceOf.pull_phase tcp udp cfg synced = ok (quiet, final, last) →
      ∃ reached reports le lhe ie ihe,
        StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history before synced final last reached reports ∧
        ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor final.stack target
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe ∧
        StackUdpSourcesValid final.stack ∧ LowerStackReady final.stack := fun sync pull => by
    obtain ⟨_, _, call, atSynced⟩ := synced_ sync
    obtain ⟨_, reached, _, le, lhe, ie, ihe, phase, rest⟩ := pulled_ pull atSynced
    exact ⟨reached, _, le, lhe, ie, ihe, .pulled call pull phase, rest⟩
  cases run with
  | matched _ pull => exact usual (needs := false) rfl pull
  | regular _ _ sync pull => exact usual (needs := true) sync pull
  | acquiring _ _ _ sync refresh pull prepare =>
    obtain ⟨_, _, call, atSynced⟩ := synced_ sync
    obtain ⟨_, middle, _, le, lhe, ie, ihe, phase, lower', quiet_, unit, valid', ready'⟩ :=
      pulled_ pull (atSynced.refreshed refresh)
    obtain ⟨reached, _, prepared⟩ := coldWildcardResolving_prepare_sockets_bootstrap storage addresses sendFacts
      valid' phase.followedBy.2.1 prepare
    exact ⟨reached, _, le, lhe, ie, ihe, .acquiring call refresh pull phase prepare prepared, lower', quiet_, unit,
      valid', ready'⟩

#print axioms StandaloneEgressResolving.reached
#print axioms coldWildcardResolving_standalone_egress_entry

end StackGlue.Poll

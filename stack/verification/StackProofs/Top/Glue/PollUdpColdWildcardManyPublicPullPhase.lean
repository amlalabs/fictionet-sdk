import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPullTransport
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwing
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullPhase
import StackProofs.Top.Glue.PollUdpSourceCacheIngress

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Exact slow sync from either indexed stage, including a previously owed report. -/
theorem coldWildcardMany_sync_sockets_of_run
    (storage : UdpStorageLaws Memory)
    (addresses : UdpAddressesLawful udp) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {final : iface.InterfaceOf R MB} {before after : Socks} {history : ColdWildcardEgressHistory}
    (valid : StackUdpSourcesValid final.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (native : iface.InterfaceOf.sync_sockets_slow tcp udp final before = ok after) :
    history.Reaches udp c₀ facts₀ n after := by
  obtain ⟨count, rel⟩ := initial
  obtain ⟨q, tagged, st⟩ := rel.elim (fun ⟨q, tagged, st⟩ => ⟨q, tagged, st.toOwing⟩) id
  have phases : before.udp.udp.send_error = none → ∀ t ∈ history.tracked.map ColdWildcardTracked.settled, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
    intro _ t member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    have permitted := st.body.queuedPhase old oldMember
    cases ph : old.phase with
    | unchecked => exact .inl (by simp [ColdWildcardTracked.settled, ph])
    | syncedHeld | prepared => exact .inr (by simp [ColdWildcardTracked.settled, ph])
    | pendingUnsentRefusal => simp [ColdWildcardTracked.QueuedPhase, ph] at permitted
  have settled : ColdWildcardManyOwingState Memory c₀ facts₀ n before.udp.udp history.events.ordinary
      history.events.pulls q tagged (history.tracked.map ColdWildcardTracked.settled) history.refusal :=
    { st with body := st.body.settled }
  obtain ⟨pre, post, esPre, esPost, oldAddrs, sync, _⟩ :=
    coldWildcardManyOwing_sync_sockets_slow (wcLog := history.events.wildcards)
      storage addresses hSendFacts valid phases settled native
  have named : after.udp.count = n := by rw [sync.ret.fields]; exact count
  let added : ColdWildcardEgressEvents :=
    ⟨esPre ++ [.configured (.configure
      {s4 := before.udp.udp.source4, s6 := before.udp.udp.source6, addrs := oldAddrs
       z4 := final.stack.sizes.1, z6 := final.stack.sizes.2})] ++
      esPost ++ [.refresh (udpSyncLive final.stack)],
     pullHistoryOfReports (coldWildcardOrdinaryReports
       (coldWildcardOwed before.udp.udp history.refusal ++ coldWildcardDropReports (pre ++ post))),
     coldWildcardSyncEvents (udpSyncLive final.stack) before.udp.udp history.refusal (pre ++ post)
       (history.tracked.map ColdWildcardTracked.settled)⟩
  refine ⟨⟨history.events.append added,
    coldWildcardSynced (udpSyncLive final.stack) (pre ++ post) (history.tracked.map ColdWildcardTracked.settled), none⟩,
    added, ⟨named, Or.inl ?_⟩, rfl⟩
  simpa only [added, ColdWildcardEgressEvents.append] using sync.rel

/-- Native pre-egress pull, including the optional lower notice drain and
the possible second socket sync. The quiet bit is exactly the one read
after pulling transports and before any socket sync. -/
theorem coldWildcardMany_public_pull_phase_of_run
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    {history : ColdWildcardEgressHistory}
    (valid : StackUdpSourcesValid start.stack)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = start.stack ∨ ∃ drained, Stack.drain_link_up (socketUpper tcp udp) start.stack before =
        ok (lower, drained)) →
      Stack.copied lower = ok cached → StackUdpSourcesValid cached)
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after))
    (initial : history.At udp c₀ facts₀ n before) :
    StackUdpSourcesValid final.stack ∧ history.Reaches udp c₀ facts₀ n after ∧
    ∃ lower afterLink changed pulled,
      (if start.stack.link.owed_up_len > 0#usize || start.stack.last_now ≥ start.stack.link_due
        then Stack.drain_link_up (socketUpper tcp udp) start.stack before
        else ok (start.stack, before)) = ok (lower, afterLink) ∧
      sockets.upper.SocketSet.pull_transports tcp udp afterLink lower.last_now = ok pulled ∧
      Stack.sync6 lower = ok (changed, final.stack) ∧
      quiet = pulled.udp_quiet ∧ PullPhaseSocketSync tcp udp final pulled changed after := by
  obtain ⟨lower, afterLink, changed, pulled, link, transport, refreshed, _, flag, sync⟩ :=
    pull_phase_transport_steps tcp udp run
  have valid' := pull_phase_preserves_udp_sources tcp udp valid copies run
  have afterNotice : history.Reaches udp c₀ facts₀ n afterLink := by
    split at link
    · exact coldWildcardMany_drain_link_up_of_run storage entries link initial
    · cases (Library.ok_pair_inj link).2
      exact ColdWildcardEgressHistory.reaches_self initial
  obtain ⟨hLink, esLink, stateLink, linkEq⟩ := afterNotice
  obtain ⟨⟨hPull, esPull, pullEq, count, none_, statePull⟩, _, _⟩ :=
    coldWildcardMany_public_pull_transports_of_run storage hSendFacts transport stateLink
  refine ⟨valid', ?_, lower, afterLink, changed, pulled, link, transport, refreshed, flag, sync⟩
  have pulledLive : hPull.At udp c₀ facts₀ n pulled := by
    refine ⟨count, Or.inl ?_⟩
    rw [none_]
    exact statePull
  have afterSync : hPull.Reaches udp c₀ facts₀ n after := by
    cases sync with
    | unchanged | current _ => exact ColdWildcardEgressHistory.reaches_self pulledLive
    | changed _ step => exact coldWildcardMany_sync_sockets_of_run storage addresses hSendFacts valid' pulledLive step
  obtain ⟨last, esSync, live, lastEq⟩ := afterSync
  exact ⟨last, (esLink.append esPull).append esSync, live, by rw [lastEq, pullEq, linkEq]; simp only [ColdWildcardEgressEvents.append_assoc]⟩

#print axioms coldWildcardMany_sync_sockets_of_run
#print axioms coldWildcardMany_public_pull_phase_of_run

end StackGlue.Poll

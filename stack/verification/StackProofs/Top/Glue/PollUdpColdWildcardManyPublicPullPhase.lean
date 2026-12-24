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

/-- Native slow sync from either indexed stage. A report owed before it is owed after it. -/
theorem coldWildcardMany_sync_sockets_of_run
    (storage : UdpStorageLaws Memory) (addresses : UdpAddressesLawful udp)
    {final : iface.InterfaceOf R MB} {before after : Socks} {history : ColdWildcardEgressHistory}
    (valid : StackUdpSourcesValid final.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (native : iface.InterfaceOf.sync_sockets_slow tcp udp final before = ok after) :
    history.Reaches udp c₀ facts₀ n after := by
  obtain ⟨count, rel⟩ := initial
  rcases rel with rel | ⟨q, tagged, st⟩
  · obtain ⟨oldAddrs, sync⟩ := coldWildcardMany_sync_sockets_slow storage addresses valid rel native
    exact ⟨⟨history.events.append ⟨udpSyncEvents final.stack before.udp.udp oldAddrs, [], _⟩, _, _⟩, _,
      ⟨(congrArg (·.udp.count) sync.ret.fields).trans count,
        Or.inl (by simpa only [ColdWildcardEgressEvents.append, List.append_nil] using sync.rel)⟩, rfl⟩
  · obtain ⟨oldAddrs, read, owing⟩ := coldWildcardManyOwing_sync_sockets_slow storage addresses valid st native
    exact ⟨⟨history.events.append ⟨udpSyncEvents final.stack before.udp.udp oldAddrs, [],
        coldWildcardSyncEvents (udpSyncLive final.stack) history.tracked⟩, _, _⟩, _,
      ⟨(congrArg (·.udp.count) read.ret.fields).trans count,
        Or.inr ⟨_, _, by simpa only [ColdWildcardEgressEvents.append, List.append_nil] using owing⟩⟩, rfl⟩

/-- Native pre-egress pull, including the optional lower notice drain and
the possible second socket sync. The quiet bit is exactly the one read
after pulling transports and before any socket sync. -/
theorem coldWildcardMany_public_pull_phase_of_run
    (storage : UdpStorageLaws Memory)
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
    · exact coldWildcardMany_drain_link_up_of_run storage link initial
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
    | changed _ step => exact coldWildcardMany_sync_sockets_of_run storage addresses valid' pulledLive step
  obtain ⟨last, esSync, live, lastEq⟩ := afterSync
  exact ⟨last, (esLink.append esPull).append esSync, live, by rw [lastEq, pullEq, linkEq]; simp only [ColdWildcardEgressEvents.append_assoc]⟩

#print axioms coldWildcardMany_sync_sockets_of_run
#print axioms coldWildcardMany_public_pull_phase_of_run

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngress
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullPhase

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst

variable {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {occ : ColdWildcardOccurrence}
variable {wcLog : List ColdWildcardEvent} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
variable {marked : Bool}

/-- On a later native configuration change, the exact wildcard state either
stays queued with a newly read source phase or contributes its precise size
refusal. A previously removed wildcard stays removed. -/
theorem ColdWildcardPulledState.follow_sync
    {before after : Socks} {current : iface.InterfaceOf R MB}
    (storage : UdpStorageLaws Memory) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts.sendFacts = sendFactsOf cfg)
    (sources : StackUdpSourcesValid current.stack)
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (native : iface.InterfaceOf.sync_sockets_slow tcp udp current before = ok after) :
    ∃ es hs ws marked' reports,
      ColdWildcardPulledState Memory cfg facts n occ (wcLog ++ ws)
        after.udp.udp (l ++ es) (h ++ pullHistoryOfReports hs) marked' ∧
      ((marked = marked' ∧ reports = hs) ∨
        (marked = false ∧ marked' = true ∧ ∃ pre post,
          reports = pre ++ .Sent (.Refused .DoesNotFit) :: post ∧ hs = pre ++ post)) := by
  cases state with
  | queued state phaseReady _ =>
    obtain ⟨pre, post, _, _, _, _, _, _, _, outcome, idle⟩ :=
      coldWildcardAdmission_sync_sockets_slow storage addresses sendFacts sources phaseReady
        ⟨_, _, state⟩ native
    obtain ⟨es, hs, event, marked', next, classification⟩ := outcome.pulled_state idle
    refine ⟨es, hs, [event], marked', pre ++ post, next, ?_⟩
    rcases classification with ⟨kept, hsEq⟩ | ⟨dropped, _, before, after, split, kept⟩
    · exact Or.inl ⟨kept.symm, hsEq.symm⟩
    · exact Or.inr ⟨rfl, dropped, before, after, split, kept⟩
  | refused state =>
    obtain ⟨es, pre, post, retained, _⟩ :=
      retainedUdpBundleRel_sync_sockets_slow storage addresses sendFacts sources ⟨_, _, state⟩ native
    obtain ⟨_, _, next⟩ := retained
    exact ⟨es, pre ++ post, [], true, pre ++ post,
      by simpa only [List.append_nil] using
        ColdWildcardPulledState.refused (occ := occ) (wcLog := wcLog) next,
      Or.inl ⟨rfl, rfl⟩⟩

/-- Follow the transport pull and the optional configuration sync on their
actual returning socket sets. The two native report sequences remain in
their execution order. -/
theorem ColdWildcardPulledState.follow_pull_and_sync
    {before pulled after : Socks} {now : U64} {current : iface.InterfaceOf R MB} {changed : Bool}
    (storage : UdpStorageLaws Memory) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts.sendFacts = sendFactsOf cfg)
    (sources : ∀ {final : Socks}, iface.InterfaceOf.sync_sockets_slow tcp udp current pulled = ok final →
      StackUdpSourcesValid current.stack)
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (pull : sockets.upper.SocketSet.pull_transports tcp udp before now = ok pulled)
    (sync : PullPhaseSocketSync tcp udp current pulled changed after) :
    ∃ es hs ws midMarked marked' observations, ∃ reports : List Ab,
      ColdWildcardPullObservations Memory now before.udp.udp marked pulled.udp.udp midMarked observations ∧
      ColdWildcardPulledState Memory cfg facts n occ (wcLog ++ ws)
        after.udp.udp (l ++ es) (h ++ hs) marked' ∧
      ((midMarked = marked' ∧ reports = []) ∨
        ∃ _ : iface.InterfaceOf.sync_sockets_slow tcp udp current pulled = ok after,
          (midMarked = marked' ∨
            midMarked = false ∧ marked' = true ∧ .Sent (.Refused .DoesNotFit) ∈ reports)) := by
  obtain ⟨es, hs, midMarked, observations, pulledState, seen⟩ :=
    state.follow_transports tcp udp storage sendFacts pull
  cases sync with
  | unchanged =>
    exact ⟨es, hs, [], midMarked, midMarked, observations, [], seen,
      by simpa only [List.append_nil] using pulledState, .inl ⟨rfl, rfl⟩⟩
  | current _ =>
    exact ⟨es, hs, [], midMarked, midMarked, observations, [], seen,
      by simpa only [List.append_nil] using pulledState, .inl ⟨rfl, rfl⟩⟩
  | changed _ native =>
    obtain ⟨more, extra, ws, marked', reports, finalState, observed⟩ :=
      pulledState.follow_sync tcp udp storage addresses sendFacts (sources native) native
    have witnessed : midMarked = marked' ∨
        midMarked = false ∧ marked' = true ∧ .Sent (.Refused .DoesNotFit) ∈ reports := by
      rcases observed with ⟨kept, _⟩ | ⟨removed, marked', pre, post, split, _⟩
      · exact Or.inl kept
      · exact Or.inr ⟨removed, marked', by rw [split]; simp⟩
    exact ⟨es ++ more, hs ++ pullHistoryOfReports extra, ws, midMarked, marked', observations, reports,
      seen, by simpa only [List.append_assoc] using finalState, .inr ⟨native, witnessed⟩⟩

#print axioms ColdWildcardPulledState.follow_sync
#print axioms ColdWildcardPulledState.follow_pull_and_sync

end StackGlue.Poll

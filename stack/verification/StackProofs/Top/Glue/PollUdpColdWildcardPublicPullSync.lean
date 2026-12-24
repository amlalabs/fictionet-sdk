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

/-- On a later native configuration change a queued wildcard stays queued with its
source checked again, and one already refused stays refused. The pull history is the
old one. -/
theorem ColdWildcardPulledState.follow_sync
    {before after : Socks} {current : iface.InterfaceOf R MB}
    (storage : UdpStorageLaws Memory) (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid current.stack)
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (native : iface.InterfaceOf.sync_sockets_slow tcp udp current before = ok after) :
    ∃ es ws, ColdWildcardPulledState Memory cfg facts n occ (wcLog ++ ws)
      after.udp.udp (l ++ es) h marked := by
  cases state with
  | queued state phaseReady idle =>
    obtain ⟨_, _, _, _, outcome, owed⟩ :=
      coldWildcardAdmission_sync_sockets_slow storage addresses sources phaseReady ⟨_, _, state⟩ native
    obtain ⟨es, event, next⟩ := outcome.pulled_state (owed.trans idle)
    exact ⟨es, [event], next⟩
  | refused state =>
    obtain ⟨es, ⟨_, _, next⟩, _⟩ :=
      retainedUdpBundleRel_sync_sockets_slow storage addresses sources ⟨_, _, state⟩ native
    exact ⟨es, [], by simpa only [List.append_nil] using
      ColdWildcardPulledState.refused (occ := occ) (wcLog := wcLog) next⟩

/-- Follow the transport pull and the optional configuration sync on their
actual returning socket sets. The wildcard is refused in the pull or not at all. -/
theorem ColdWildcardPulledState.follow_pull_and_sync
    {before pulled after : Socks} {now : U64} {current : iface.InterfaceOf R MB} {changed : Bool}
    (storage : UdpStorageLaws Memory) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts.sendFacts = sendFactsOf cfg)
    (sources : ∀ {final : Socks}, iface.InterfaceOf.sync_sockets_slow tcp udp current pulled = ok final →
      StackUdpSourcesValid current.stack)
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (pull : sockets.upper.SocketSet.pull_transports tcp udp before now = ok pulled)
    (sync : PullPhaseSocketSync tcp udp current pulled changed after) :
    ∃ es hs ws marked' observations,
      ColdWildcardPullObservations Memory occ now before.udp.udp marked pulled.udp.udp marked'
        observations ∧
      ColdWildcardPulledState Memory cfg facts n occ (wcLog ++ ws)
        after.udp.udp (l ++ es) (h ++ hs) marked' := by
  obtain ⟨es, hs, marked', observations, pulledState, seen⟩ :=
    state.follow_transports tcp udp storage sendFacts pull
  cases sync with
  | unchanged =>
    exact ⟨es, hs, [], marked', observations, seen, by simpa only [List.append_nil] using pulledState⟩
  | current _ =>
    exact ⟨es, hs, [], marked', observations, seen, by simpa only [List.append_nil] using pulledState⟩
  | changed _ native =>
    obtain ⟨more, ws, finalState⟩ :=
      pulledState.follow_sync tcp udp storage addresses (sources native) native
    exact ⟨es ++ more, hs, ws, marked', observations, seen,
      by simpa only [List.append_assoc] using finalState⟩

#print axioms ColdWildcardPulledState.follow_sync
#print axioms ColdWildcardPulledState.follow_pull_and_sync

end StackGlue.Poll

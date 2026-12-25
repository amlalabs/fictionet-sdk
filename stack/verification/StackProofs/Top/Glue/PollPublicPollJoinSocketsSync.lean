import StackProofs.Top.Glue.PollPublicPollJoinUdpSilent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookup
import StackProofs.Top.Glue.PollPublicSlowSyncLogged

/-! # The slow sync, with the number of each accepted datagram

The sync writes the settings and checks each source queued. No datagram ends, so each keeps its
number and its place, and nothing passes between UDP and its neighbors. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The source checks the sync logs pass nothing. -/
private theorem rechecks_pass_nothing {old : List PublicUdpSend} {log : PublicUdpLog}
    {h : List PublicUdpHistoryItem} (live : UdpLiveCfg)
    (entries : List PublicSourceEntry) (before : PublicUdpCrossing old log h) :
    PublicUdpCrossing old (log ++ publicSourceSyncRechecks live entries) h ∧
      (publicSourceSyncRechecks live entries).lookups = [] := by
  have wildcard : ∀ {log : PublicUdpLog} (t : ColdWildcardTracked), PublicUdpCrossing old log h →
      PublicUdpCrossing old (log ++ [.source (.wildcard (coldWildcardRecheckEvent live t))]) h := fun t before => by
    refine before.inside ?_
    change PublicSourceEvent.wrote (.wildcard (coldWildcardRecheckEvent live t)) = none ∧
      PublicSourceEvent.refusedBelow (.wildcard (coldWildcardRecheckEvent live t)) = none ∧
      PublicSourceEvent.passedUp (.wildcard (coldWildcardRecheckEvent live t)) = none
    unfold coldWildcardRecheckEvent
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  induction entries generalizing log with
  | nil => exact ⟨by simpa [publicSourceSyncRechecks] using before, rfl⟩
  | cons e rest ih =>
    have more : ∀ {event : PublicUdpEvent}, PublicUdpCrossing old (log ++ [event]) h →
        PublicUdpCrossing old (log ++ event :: publicSourceSyncRechecks live rest) h := fun one => by
      have := (ih one).1
      rwa [List.append_assoc] at this
    rcases e with t | _ | _
    · exact ⟨more (wildcard t before), (ih before).2⟩
    · exact ⟨more (before.inside ⟨rfl, rfl, rfl⟩), (ih before).2⟩
    · exact ih before

variable {p : PublicProfile} {m : PublicModel p}

/-- UDP after the slow sync, and what it logged. -/
theorem PublicUdpAt.synced {s : p.Iface} {ss ss' : p.Sockets} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m ss.udp.udp h next log accepted ends owing q tagged) (sources : StackUdpSourcesValid s.stack)
    (sizes : PayloadsAt m.base.mtu.val s.stack.sizes)
    (run : iface.InterfaceOf.sync_sockets_slow p.tcp p.udp s ss = ok ss') :
    ∃ run last log' accepted' ends' owing' q' tagged',
      PublicUdpAt m ss'.udp.udp h last log' accepted' ends' owing' q' tagged' ∧ last.ordinary = next.ordinary ++ run ∧
      SlowSyncRun s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max run ∧
      (∃ added, log' = log ++ added ∧ UdpSilentLog added) ∧ udpSizes ss'.udp.udp = s.stack.sizes := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, table, cleared⟩, state⟩ :=
    at_.state.sync_sockets_slow p.storage.udpLayer p.storage.setAddresses sources run
  obtain ⟨crossing, looks⟩ := rechecks_pass_nothing (udpSyncLive s.stack) next.entries at_.crossing
  exact ⟨_, _, _, _, _, _, _, _, at_.silent _ (fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩)
    (.rechecked _ _ _) crossing
    ⟨publicSourceSyncRechecks_model .., publicSourceSyncRechecks_sends .., looks⟩
    ⟨by rw [cleared.fields, table.fields], by rw [cleared.fields, table.fields]⟩ state
    fun _ last => by cases Option.some.inj last; exact sizes, rfl, rfl, ⟨_, rfl,
    publicSourceSyncRechecks_sends .., publicSourceSyncRechecks_model ..,
      fun _ => (rechecks_pass_nothing _ next.entries .nil).1⟩, state.sizes.trans (by
        rw [List.filterMap_append, List.getLast?_append]; rfl)⟩

#print axioms PublicUdpAt.synced

end StackGlue.Poll

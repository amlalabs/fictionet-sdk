import StackProofs.Top.Glue.PollPublicPollJoinUdpSilent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookup
import StackProofs.Top.Glue.PollPublicSlowSyncLogged

/-! # The interface's settings, with the number of each accepted datagram

The slow sync, and the copy to UDP that a bind does, write the settings and checks each source queued. No datagram ends, so each keeps its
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

/-- UDP went from `u` to `u'` by taking the settings of `stack`, with nothing past its sides. -/
def PublicUdpTook (m : PublicModel p) (stack : stackOn! p.link p.ip) (u u' : Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) (next : PublicSourceHistory) (log : PublicUdpLog) : Prop :=
  ∃ run last log' accepted' ends' owing' q' tagged',
    PublicUdpAt m u' h last log' accepted' ends' owing' q' tagged' ∧ last.ordinary = next.ordinary ++ run ∧
    SlowSyncRun stack u.size4_max u.size6_max run ∧
    (∃ added, log' = log ++ added ∧ UdpSilentLog added) ∧ udpSizes u' = stack.sizes

variable {s : p.Iface} {h : List PublicUdpHistoryItem} {next : PublicSourceHistory} {log : PublicUdpLog}
  {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
  {tagged : List (Usize × Udp.Host.PendingSend)}

private theorem PublicUdpAt.took {u u' : Udp p.UM p.U p.P p.Rows p.Addr}
    {slots : Nat} (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (sizes : PayloadsAt m.base.mtu.val s.stack.sizes)
    (slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at)
    (state : PublicSourceState (udpMemOf p.udp) m.base.udpCfg m.base.udpFacts m.udpRows u'
      (next.ordinary ++ [.refresh (udpSyncTold s.stack u.size4_max u.size6_max slots),
        .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2 slots)),
        .refresh (udpSyncLive s.stack slots)])
      next.log.model { q with live := some (udpSyncLive s.stack slots) } tagged
      (next.entries.map
        (·.rechecked (udpSyncLive s.stack slots).s4 (udpSyncLive s.stack slots).s6 (udpSyncLive s.stack slots).addrs)) next.refusal) :
    PublicUdpTook m s.stack u u' h next log := by
  obtain ⟨crossing, looks⟩ := rechecks_pass_nothing (udpSyncLive s.stack slots) next.entries at_.crossing
  exact ⟨_, _, _, _, _, _, _, _, at_.silent _ (fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_wait _ _ _⟩)
    (.rechecked _ _ _) crossing
    ⟨publicSourceSyncRechecks_model .., publicSourceSyncRechecks_sends .., looks⟩
    slot state
    fun _ last => by cases Option.some.inj last; exact sizes, rfl, ⟨_, rfl⟩, ⟨_, rfl,
    publicSourceSyncRechecks_sends .., publicSourceSyncRechecks_model ..,
      fun _ => (rechecks_pass_nothing _ next.entries .nil).1⟩, state.sizes.trans (by
        rw [List.filterMap_append, List.getLast?_append]; rfl)⟩

/-- UDP after the slow sync, and what it logged. -/
theorem PublicUdpAt.synced {ss ss' : p.Sockets} (at_ : PublicUdpAt m ss.udp.udp h next log accepted ends owing q tagged)
    (sources : StackUdpSourcesValid s.stack) (sizes : PayloadsAt m.base.mtu.val s.stack.sizes)
    (run : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s ss = ok ss') :
    PublicUdpTook m s.stack ss.udp.udp ss'.udp.udp h next log := by
  obtain ⟨⟨_, _, _, _, _, _, table, cleared⟩, state⟩ :=
    at_.state.sync_sockets_slow rfl p.storage.udpLayer p.storage.setAddresses sources run
  exact at_.took sizes ⟨by rw [cleared, table.fields], by rw [cleared, table.fields]⟩ state

/-- UDP after the copy, and what it logged. -/
theorem PublicUdpAt.copied {t t' : p.UdpTable} (at_ : PublicUdpAt m t.udp h next log accepted ends owing q tagged)
    (sources : StackUdpSourcesValid s.stack) (sizes : PayloadsAt m.base.mtu.val s.stack.sizes)
    (run : iface.InterfaceOf.copy_to_udp p.link.mem p.ip.mem p.udp s t s.stack.sources s.stack.addresses = ok t') :
    PublicUdpTook m s.stack t.udp t'.udp h next log := by
  obtain ⟨_, _, stored, checks, rfl⟩ := copy_to_udp_iff.1 run
  obtain ⟨_, table, state⟩ := at_.state.copied rfl p.storage.udpLayer p.storage.setAddresses sources stored checks
  exact at_.took sizes ⟨by rw [table.fields], by rw [table.fields]⟩ state

#print axioms PublicUdpAt.synced
#print axioms PublicUdpAt.copied

end StackGlue.Poll

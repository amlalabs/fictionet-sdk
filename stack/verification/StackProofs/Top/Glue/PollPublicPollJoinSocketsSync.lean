import StackProofs.Top.Glue.PollPublicPollJoinSocketsSyncStart
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookup
import StackProofs.Top.Glue.PollPublicSlowSyncLogged

/-! # The slow sync, with the number of each accepted datagram

The native stages are lane 173's. Here the numbers go with them: each datagram the sync
takes off a row ends as reported, the one owed on entry first, and every other keeps its
number, at its new place and with its new source check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same place after a native source check. -/
def PublicUdpOrdinalEntry.checked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (entry : PublicUdpOrdinalEntry) :
    PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map fun | .source e => .source (e.rechecked s4 s6 a) | other => other }

private theorem checked_stays (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (entry : PublicUdpOrdinalEntry) :
    entry.Stays (entry.checked s4 s6 a) := by
  refine ⟨rfl, by simp [PublicUdpOrdinalEntry.checked], rfl, fun held place now => ?_⟩
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp now
  have := held old was
  cases old with
  | source e =>
    change (e.rechecked s4 s6 a).occ.Sends _
    rw [e.rechecked_occ]; exact this
  | ordinary => exact this

private theorem checked_reads (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (accepted : List PublicUdpOrdinalEntry) :
    (accepted.map (·.checked s4 s6 a)).filterMap PublicUdpOrdinalEntry.sourceEntry =
      (accepted.filterMap PublicUdpOrdinalEntry.sourceEntry).map (·.rechecked s4 s6 a) ∧
    (accepted.map (·.checked s4 s6 a)).filterMap PublicUdpOrdinalEntry.ordinaryEntry =
      accepted.filterMap PublicUdpOrdinalEntry.ordinaryEntry := by
  constructor
  · rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    change PublicUdpOrdinalEntry.sourceEntry (x.checked s4 s6 a) = _
    unfold PublicUdpOrdinalEntry.checked PublicUdpOrdinalEntry.sourceEntry
    cases x.queued with
    | none => rfl
    | some place => cases place <;> rfl
  · rw [List.filterMap_map]
    refine List.filterMap_congr fun x _ => ?_
    change PublicUdpOrdinalEntry.ordinaryEntry (x.checked s4 s6 a) = _
    unfold PublicUdpOrdinalEntry.checked PublicUdpOrdinalEntry.ordinaryEntry
    cases x.queued with
    | none => rfl
    | some place => cases place <;> rfl

/-- The source checks the sync logs pass nothing. -/
private theorem rechecks_shown {sends : List PublicUdpSend} (live : UdpLiveCfg) (gone : Usize → Nat) (entries : List PublicSourceEntry) :
    UdpSyncShown sends (publicSourceSyncRechecks live gone entries) [] [] := by
  induction entries with
  | nil => exact .nil
  | cons e rest ih =>
    unfold publicSourceSyncRechecks at ih ⊢
    rw [List.filterMap_cons]
    split
    · exact ih
    · rename_i event eq
      have one : UdpSyncShown sends [event] [] [] := by
        have wildcard : ∀ (t : ColdWildcardTracked) (pos : Nat),
            UdpSyncShown sends [.source (.wildcard (coldWildcardRecheckEvent live t pos))] [] [] := fun t pos => by
          refine ⟨.inside (log := []) ?_ .nil, (fun _ no => nomatch no), rfl, fun _ _ => .nil⟩
          change PublicSourceEvent.wrote (.wildcard (coldWildcardRecheckEvent live t _)) = none ∧
            PublicSourceEvent.refusedBelow (.wildcard (coldWildcardRecheckEvent live t _)) = none ∧
            PublicSourceEvent.passedUp (.wildcard (coldWildcardRecheckEvent live t _)) = none
          unfold coldWildcardRecheckEvent
          repeat' split
          all_goals exact ⟨rfl, rfl, rfl⟩
        split at eq
        · cases eq
        · rcases e with t | t | t | ⟨occ | occ | occ, pos⟩
          all_goals first
            | cases eq; done
            | (obtain rfl := Option.some.inj eq; exact wildcard _ _)
            | (obtain rfl := Option.some.inj eq
               exact ⟨.inside (log := []) ⟨rfl, rfl, rfl⟩ .nil, (fun _ no => nomatch no), rfl, fun _ _ => .nil⟩)
      exact one.append ih

variable {p : PublicProfile} {m : PublicModel p}

/-- With no refusal owed a drain takes nothing off a row. -/
private theorem idle_drain {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {now : U64} {n : Usize}
    {u last : Udp UM U P Rows Addr} {gone : Usize → Nat} {entries left : List PublicSourceEntry}
    {lookups after : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last left after) (free : u.send_error = none) :
    drops = [] := by
  cases drain with
  | done _ => rfl
  | pull owed _ _ _ => rw [free] at owed; cases owed

/-- UDP after the slow sync, and what it logged. -/
theorem PublicUdpAt.synced {s : p.Iface} {ss ss' : p.Sockets} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m ss.udp.udp h next log accepted ends owing q tagged) (sources : StackUdpSourcesValid s.stack)
    (run : iface.InterfaceOf.sync_sockets_slow p.tcp p.udp s ss = ok ss') :
    ∃ items run added last accepted' ends' owing' q' tagged', (∀ e ∈ items, EvAboveOnly e) ∧
      PublicUdpAt m ss'.udp.udp (h ++ items) last (log ++ added) accepted' ends' owing' q' tagged' ∧
      last.ordinary = next.ordinary ++ run ∧
      SlowSyncRun s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max run ∧
      (ss.udp.udp.send_error = none → UdpUnfitLog added) := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have sendFacts : m.base.udpFacts.sendFacts = sendFactsOf m.base.udpCfg := m.base.udpLayer.send_facts
  have rows : next.OnRows p.udp m.base.udpCfg m.base.udpFacts m.base.udpRows ss := ⟨at_.lookups, q, tagged, at_.state⟩
  obtain ⟨pre, post, _, _, native⟩ := publicSource_sync_sockets_slow_on_rows storage p.storage.setAddresses sendFacts
    sources rows run
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, first, later, entries₁, entries₂, entries₃, lookups₂,
    receipt, drain₁, _, _, clean₁, scan, drain₃, rfl, _, table, cleared⟩ := native.stages
  have steps := receipt.steps
  let live := udpSyncLive s.stack
  let told := udpSyncTold s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max
  -- The four stages, with the numbers.
  obtain ⟨es₀, q₀, accepted₀, ends₀, items₀, point₀, live₀, shown₀, reports₀⟩ :=
    at_.sync_start s.stack.sources.1 s.stack.sources.2 addrs' told rfl rfl
  obtain ⟨es₁, q₁, tagged₁, accepted₁, ends₁, items₁, point₁, live₁, shown₁, reports₁⟩ := point₀.drained sendFacts drain₁
  have sized : UdpSyncPoint p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg
      { cfgWithLive m.base.udpCfg q.live with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } m.base.udpFacts m.base.udpRows
      ss.udp.udp.source4 ss.udp.udp.source6 ss.udp.udp.addresses (accepted.map (·.accepted))
      { uPre with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 } _ _ _ tagged₁ entries₁ _ accepted₁ _ :=
    { point₁ with state := point₁.state.with_sizes s.stack.sizes.1 s.stack.sizes.2 }
  obtain ⟨es₂, q₂, tagged₂, accepted₂, ends₂, items₂, point₂, live₂, shown₂, reports₂⟩ := sized.scanned sendFacts scan
  obtain ⟨es₃, q₃, tagged₃, accepted₃, ends₃, items₃, point₃, live₃, shown₃, reports₃⟩ := point₂.drained sendFacts drain₃
  have clean₃ := drain₃.noneFailed fun _ => scan.noneFailed (k := m.base.udpRows.val) clean₁
  -- What the drains left, and the configuration the check installs.
  have frame₁ := drain₁.frame
  have frame₂ := scan.frame
  have frame₃ := drain₃.frame
  have source4 : uDrained.source4 = s.stack.sources.1 := by rw [frame₃, frame₂]; rw [frame₁]
  have addrs : uDrained.addresses = addrs' := by rw [frame₃, frame₂]; rw [frame₁]
  have checkedLive : udpCheckedLive uDrained live.addrs = live := by
    unfold udpCheckedLive
    rw [source4, show uDrained.source6 = live.s6 by rw [frame₃, frame₂]; rw [frame₁]; rfl,
      show uDrained.size4_max = live.z4 by rw [frame₃, frame₂]; rfl,
      show uDrained.size6_max = live.z6 by rw [frame₃, frame₂]; rfl]
    rfl
  have drainedReads : UdpEffect.ReadsAs p.udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst uDrained.addresses
      live.addrs := by rw [addrs]; exact receipt.readsAddresses
  have installedOk : CfgOk (cfgWithLive m.base.udpCfg (some (udpCheckedLive uDrained live.addrs))) := by
    rw [checkedLive]
    have target := sources.targetCfgOk at_.state.body.config.cfg_ok.min_receive_buffer
    unfold nativeUdpSourceTarget at target
    cases eq : q.live <;> rw [eq] at target <;> exact { target with }
  have checked := point₃.state.check_sources storage steps.postDrainEmpty clean₃ drainedReads installedOk steps.checkSources
  rw [checkedLive] at checked
  have done := (checked.framed laws (u' := ss'.udp.udp) ⟨by rw [cleared.fields], cleared.count, fun i _ =>
    ⟨fun none => by rw [cleared.row i, none, Std.bind_ok]; rfl, fun sock some_ =>
      ⟨_, by rw [cleared.row i, some_, Std.bind_ok]; rfl⟩⟩⟩).2 (by rw [cleared.fields])
  have entriesEq : entries₃ = publicSourceAfterDrops (publicSourceGone (pre ++ (first ++ later))) next.entries := by
    rw [drain₃.left.1, scan.left.1, drain₁.left.1, publicSourceAfterDrops_add, publicSourceAfterDrops_add]
    refine congrArg (publicSourceAfterDrops · _) (funext fun i => ?_)
    rw [publicSourceGone_append, publicSourceGone_append]
  let added : PublicUdpLog := publicSourceSyncLog live ss.udp.udp next.refusal pre (first ++ later) next.entries
  have addedEq : added = publicSourceOwedLog ss.udp.udp next.refusal ++ pre.flatMap (·.log) ++ first.flatMap (·.log) ++
      later.flatMap (·.log) ++ publicSourceSyncRechecks live (publicSourceGone (pre ++ (first ++ later))) next.entries := by
    change publicSourceSyncLog _ _ _ _ _ _ = _
    unfold publicSourceSyncLog publicSourceOwedLog
    rw [List.flatMap_append]; simp only [List.append_assoc]
    cases ss.udp.udp.send_error <;> rfl
  have shown : UdpSyncShown (accepted.map (·.accepted)) added (ends₀ ++ ends₁ ++ ends₂ ++ ends₃ ++ [])
      (items₀ ++ items₁ ++ items₂ ++ items₃ ++ []) := by
    rw [addedEq]
    exact (((shown₀.append shown₁).append shown₂).append shown₃).append (rechecks_shown _ _ _)
  have model : added.model = (publicSourceOwedLog ss.udp.udp next.refusal).model ++
      PublicUdpLog.model (pre.flatMap (·.log)) ++ PublicUdpLog.model (first.flatMap (·.log)) ++
        PublicUdpLog.model (later.flatMap (·.log)) := by
    rw [addedEq]
    simp only [PublicUdpLog.model_append, publicSourceSyncRechecks_model, List.append_nil]
  obtain ⟨named, plain⟩ := checked_reads live.s4 live.s6 live.addrs accepted₃
  refine ⟨_, _, added, next.next (.refresh told :: es₀ ++ es₁ ++
        [.configured (.configure (publicSourceSized (cfgWithLive m.base.udpCfg q₁.live) s.stack.sizes.1 s.stack.sizes.2))] ++
          es₂ ++ es₃ ++ [.refresh live]) added
      (entries₃.map (·.rechecked live.s4 live.s6 live.addrs)) none
      (next.lookups.left (publicSourceGone (pre ++ (first ++ later)))),
    accepted₃.map (·.checked live.s4 live.s6 live.addrs), ends ++ (ends₀ ++ ends₁ ++ ends₂ ++ ends₃ ++ []), none,
    { q₃ with live := some live }, tagged₃, shown.above, ?_, rfl,
    ⟨es₀ ++ es₁, es₂ ++ es₃, List.forall_mem_append.mpr ⟨reports₀, reports₁⟩,
      List.forall_mem_append.mpr ⟨reports₂, reports₃⟩, ?_⟩, fun free => ?_⟩
  rotate_left
  · rw [live₁, live₀]; simp only [List.append_assoc, List.cons_append]; rfl
  · obtain rfl := idle_drain drain₁ free
    obtain ⟨sizes₁, sizes₂⟩ := List.forall_mem_append.mp native.postSize
    have recheck := rechecks_shown (sends := []) live (publicSourceGone ([] ++ (first ++ later))) next.entries
    have owed : publicSourceOwedLog ss.udp.udp next.refusal = [] := by unfold publicSourceOwedLog; rw [free]
    rw [addedEq, owed]
    exact ((UdpUnfitLog.nil.append (.of_drops fun d here => ⟨_, _, sizes₁ d here⟩)).append
      (.of_drops fun d here => ⟨_, _, sizes₂ d here⟩)).append ⟨recheck.quiet, [], recheck.crossing, List.forall_mem_nil _⟩
  constructor
  · obtain ⟨ordinary, ran⟩ := at_.run
    exact ⟨ordinary ++ _, by change next.ordinary ++ _ = _; rw [ran, List.append_assoc]⟩
  · change next.log ++ added = _; rw [at_.logged, List.append_assoc]
  · rw [PublicUdpLog.sends_append, at_.quiet, shown.quiet]; rfl
  · exact at_.crossing.append shown.crossing
  · have ledger := point₃.ledger.map _ (checked_stays live.s4 live.s6 live.addrs)
    simpa only [List.append_assoc, List.append_nil] using ledger
  · refine ⟨?_, fun _ no => nomatch no⟩
    rw [show ss'.udp.udp.send_error = none by
      rw [cleared.fields]; change uChecked.send_error = none; rw [table.fields]; exact steps.postDrainEmpty]
    rfl
  · refine (at_.read.append (shown.read accepted rfl)).kept (more := []) ?_
    rw [List.append_nil, List.map_map]; exact point₃.sent
  · have logged := native.at_.1
    rw [entriesEq]; exact logged
  · change PublicSourceState _ _ _ _ _ (next.ordinary ++ _) (PublicUdpLog.model (next.log ++ added)) _ _
      (entries₃.map (·.rechecked live.s4 live.s6 live.addrs))
      (next.lookups.left (publicSourceGone (pre ++ (first ++ later)))) none
    rw [PublicUdpLog.model_append, model]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using done
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [named, point₃.named]; rfl
    · rw [plain]; exact point₃.plain
    · rw [List.filterMap_map]; exact point₃.owed
    · change _ = PublicUdpLog.sends (next.log ++ added)
      rw [PublicUdpLog.sends_append, shown.quiet, List.append_nil, List.map_map, ← at_.aligned.sends]
      exact point₃.sent

#print axioms PublicUdpAt.synced

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncSecond
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncTable

/-! # Native `sync_sockets_slow` while cold wildcards wait for lookups -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {s : iface.InterfaceOf R MB}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}

private theorem settled_occAt (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) :
    coldWildcardOccAt tracked i k = coldWildcardOccAt (tracked.map (·.settled)) i k := by
  unfold coldWildcardOccAt
  rw [List.find?_map, Option.map_map]; rfl

/-- The check writes the same phase whether or not the old one was settled. -/
private theorem settled_rechecked (live : UdpLiveCfg) (gone : Usize → Nat) (tracked : List ColdWildcardTracked) :
    (coldWildcardAfterDrops gone (tracked.map (·.settled))).map (·.rechecked live.s4 live.s6) =
      (coldWildcardAfterDrops gone tracked).map (·.rechecked live.s4 live.s6) := by
  unfold coldWildcardAfterDrops
  rw [List.filterMap_map, List.map_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  simp only [Function.comp]
  by_cases h : t.pos < gone t.occ.slot
  · rw [ite_eq_left h, ite_eq_left (show t.settled.pos < gone t.settled.occ.slot from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ t.settled.pos < gone t.settled.occ.slot from h)]; rfl

/-- The first wildcard of a row that kept its lookup is still first on it. -/
private theorem left_heads {live : UdpLiveCfg} {drops : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups} {i : Usize}
    (some_ : lookups.left (coldWildcardGone drops) i ≠ .none) {t : ColdWildcardTracked} (ht : t ∈ tracked)
    (slot : t.occ.slot = i) :
    t.rechecked live.s4 live.s6 ∈ coldWildcardSynced live drops tracked := by
  have none_ := (ColdWildcardLookups.left_some some_).1
  refine List.mem_map.mpr ⟨t, mem_coldWildcardAfterDrops.mpr ?_, rfl⟩
  rw [slot, none_]; exact ht

/-- The resolving state with every phase settled. -/
private theorem ColdWildcardManyResolvingState.settled {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal) :
    (∀ t ∈ tracked.map (·.settled), t.phase = .unchecked ∨ t.phase = .syncedHeld) ∧
    ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged (tracked.map (·.settled)) lookups refusal := by
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  refine ⟨fun t ht => ?_, ColdWildcardManyOwingState.of_ready rows
    ⟨stP.run, stP.kept, stP.notUnfit, stP.body.settled, stP.slotSound⟩ cleared
    ((ColdWildcardHeadsKept.settled tracked lookups).lookupHead st.body.lookupHead) st.lookupSound⟩
  obtain ⟨old, here, rfl⟩ := List.mem_map.mp ht
  have phase := st.body.queuedPhase old here
  unfold ColdWildcardTracked.QueuedPhase at phase
  unfold ColdWildcardTracked.settled
  cases at_ : old.phase with
  | unchecked => exact .inl rfl
  | syncedHeld | prepared _ => exact .inr rfl
  | pendingUnsentRefusal _ => rw [at_] at phase; exact phase.elim

/-- Native `sync_sockets_slow` from a reached history, whatever its lookups,
phases and owed refusal are. -/
theorem coldWildcardResolving_sync_sockets_slow {ss ss' : Sockets}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (initial : history.At udp c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨named, logged, q, tagged, st₀⟩ := initial
  obtain ⟨phases, st⟩ := st₀.settled rows
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have reads := addresses ss.udp.udp.addresses s.stack.addresses addrs' steps.setAddresses
  have pair := steps.unblocked s.stack.turn initControl.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨released, unblocked, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : released = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  -- The first drain, on the real rows.
  obtain ⟨esPre, q₁, tagged₁, tracked₁, lookups₁, pre, preTrace, preGone, preFrame, st₁, live₁, quiet₁⟩ :=
    st.drain_failed rows steps.preDrain rfl phases
  have noneFailed : NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst uPre.rows n.val :=
    (st₁.no_failed steps.preDrainEmpty).2
  have sound₁ : ∀ i hop, lookups₁ i ≠ .failed hop := st₁.lookupSound steps.preDrainEmpty
  have phases₁ : ∀ t ∈ tracked₁, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
    rw [preGone.left_eq.1]; exact coldWildcardAfterDrops_phases phases
  -- The same table without its lookups, at the new sources.
  obtain ⟨p, cleared, stP⟩ := st₁.ready rows
  have targetOk := sources.targetCfgOk stP.body.config.cfg_ok.min_receive_buffer
  have ps := ColdWildcardManyTableState.set_sources_pending (wcLog := []) (v4 := s.stack.sources.1)
    (v6 := s.stack.sources.2) ⟨stP.run, stP.kept, stP.notUnfit, stP.body,
      stP.slotSound (cleared.choice.2.trans steps.preDrainEmpty)⟩ reads targetOk
  have preSources : uPre.source4 = s.stack.sources.1 ∧ uPre.source6 = s.stack.sources.2 ∧
      uPre.addresses = addrs' := by rw [preFrame]; exact ⟨rfl, rfl, rfl⟩
  have clearedPre : UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst lookups₁ uPre
      { p with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } :=
    ⟨by rw [← preSources.1, ← preSources.2.1, ← preSources.2.2]; conv_lhs => rw [cleared.frame],
      cleared.count, cleared.row, cleared.waits⟩
  have freeP := clearedPre.choice.2.trans steps.preDrainEmpty
  -- The new limits and the second drain.
  obtain ⟨pSized, setP, scan⟩ := udp_set_sizes_cleared rows clearedPre sound₁ steps.preDrainEmpty steps.setSizes
  obtain ⟨first, tracked₂, refusal₂, outcome, ps₂⟩ :=
    ps.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 storage.rows (.inl freeP) setP
  obtain ⟨sizeGoneP, owedP, sizeFrameP⟩ := outcome.drops_of_free freeP
  obtain ⟨clearedSized, sizeGone, owed₂, sizeFrame⟩ := scan.drops rows steps.preDrainEmpty
    ⟨by conv_lhs => rw [clearedPre.frame], clearedPre.count, clearedPre.row, clearedPre.waits⟩ sound₁ sizeGoneP owedP
    sizeFrameP
  obtain ⟨esPost, q₃, tagged₃, tracked₃, later, last, postTrace, postGone, postFrame, clearedDrained, ps₃, sound₃, _,
    quiet₃⟩ :=
    coldWildcardResolving_drain_unfit storage.rows hSendFacts steps.postDrain clearedSized
      (ColdWildcardLookups.left_sound sound₁ _) (sizeGone.phases phases₁) ps₂
      fun _ => stP.slotSound (cleared.choice.2.trans steps.preDrainEmpty)
  have z4Eq : uSized.size4_max = s.stack.sizes.1 := by rw [sizeFrame]
  have z6Eq : uSized.size6_max = s.stack.sizes.2 := by rw [sizeFrame]
  have reports : coldWildcardOwed uSized refusal₂ ++ coldWildcardDropReports later =
      coldWildcardDropReports (first ++ later) := by rw [owed₂, coldWildcardDropReports_append]
  rw [reports] at postTrace ps₃ quiet₃
  rw [z4Eq, z6Eq] at postGone
  have secondGone := sizeGone.append postGone
  -- What the drains left, and the configuration the check installs.
  have installed : uDrained = { ss.udp.udp with
      rows := uDrained.rows, source4 := uDrained.source4, source6 := (udpSyncLive s.stack).s6
      addresses := uDrained.addresses, size4_max := (udpSyncLive s.stack).z4
      size6_max := (udpSyncLive s.stack).z6
      send_error := none, send_error_at := uDrained.send_error_at } := by
    rw [preFrame] at sizeFrame
    rw [sizeFrame] at postFrame
    rw [postFrame]; rfl
  have source4 : uDrained.source4 = s.stack.sources.1 := by rw [postFrame, sizeFrame, preFrame]
  have lastFrame : last = { uDrained with rows := last.rows } := clearedDrained.frame
  have checkedLive : udpCheckedLive last (addressListsOf s.stack.addresses) = udpSyncLive s.stack := by
    rw [lastFrame]
    unfold udpCheckedLive
    dsimp only
    rw [source4, installed]; rfl
  let events := coldWildcardResolvingSyncEvents (udpSyncLive s.stack) ss.udp.udp history.base.refusal pre
    (first ++ later) history.base.tracked
  obtain ⟨⟨old4, old6, oldAddrs, _, _, ready⟩, lastReads, installedOk⟩ :=
    ps₃.check_ready (by rw [lastFrame]; exact steps.postDrainEmpty) sound₃ (history.base.events.wildcards ++ events)
  have drainedReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst uDrained.addresses
      (addressListsOf s.stack.addresses) := by rw [lastFrame] at lastReads; exact lastReads
  -- The check and `unblocked`.
  have checkedTable := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows drainedReads steps.checkSources
  have drainedCount := clearedDrained.count.symm.trans ready.body.count
  obtain ⟨pChecked, checkedTableP, clearedChecked⟩ := clearedDrained.checked storage.rows drainedCount checkedTable
  have checkedState := ready.checked storage.rows lastReads installedOk checkedTableP
  obtain ⟨unblockedRead, pNext, unblockedP, clearedNext⟩ :=
    clearedChecked.unblocked rows (checkedTable.count.trans drainedCount) unblocked
  obtain ⟨_, _, _, _, finalRel⟩ := coldWildcardMany_unblocked_of_run storage.rows ⟨_, _, checkedState⟩ unblockedP
  -- The trackers and lookups left.
  have lookupsEq : lookups₁ = history.lookups.left (coldWildcardGone pre) := preGone.left_eq.2
  have lookupsLeft : (lookups₁.left (coldWildcardGone first)).left (coldWildcardGone later) =
      history.lookups.left (coldWildcardGone (pre ++ (first ++ later))) := by
    rw [lookupsEq, ColdWildcardLookups.left_left, ColdWildcardLookups.left_left]
    congr 1; funext i; rw [coldWildcardGone_append, coldWildcardGone_append]
  have trackedEq : tracked₃ = coldWildcardAfterDrops (coldWildcardGone (pre ++ (first ++ later)))
      (history.base.tracked.map (·.settled)) := by
    rw [secondGone.tracked_eq, preGone.left_eq.1, coldWildcardAfterDrops_add]
    exact congrArg (coldWildcardAfterDrops · _)
      (funext fun i => (coldWildcardGone_append pre (first ++ later) i).symm)
  have configured : (UdpLiveCfg.ofCfg (cfgWithLive c₀ q₁.live)).withSizes s.stack.sizes.1 s.stack.sizes.2 =
      { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := (cfgWithLive c₀ q.live).addrs
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } := by
    rw [live₁, st.body.config.source4, st.body.config.source6]; rfl
  have firstReal := preGone.retrack (settled_occAt history.base.tracked)
  rw [lookupsEq] at firstReal
  obtain ⟨tracked₂', secondReal⟩ := secondGone.retrack
    (other := coldWildcardAfterDrops (coldWildcardGone pre) history.base.tracked) fun i k => by
      rw [preGone.left_eq.1, coldWildcardOccAt_afterDrops, coldWildcardOccAt_afterDrops]
      exact settled_occAt history.base.tracked _ _
  rw [checkedLive, trackedEq, settled_rechecked, configured] at finalRel
  rw [lookupsLeft] at clearedNext
  refine ⟨pre, first ++ later, esPre, esPost, (cfgWithLive c₀ q.live).addrs,
    { ret := sync_sockets_slow_return run
      stages := ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, _, _,
        ⟨run, steps, reads, preTrace, postTrace, unblocked⟩, by rw [preFrame], by rw [preFrame], firstReal,
        noneFailed, secondReal, checkedTable, unblockedRead⟩
      postUnfit := secondGone.all_unfit rows (preGone.count.trans st.body.count) noneFailed
      table := udpSyncedTable_of_failed preGone secondGone installed (by rw [source4]; rfl)
        drainedReads checkedTable unblockedRead
      waits := coldWildcardResolving_sync_waits preGone secondGone checkedTable unblockedRead
      oldReads := st.body.config.addresses
      preQuiet := quiet₁
      postQuiet := quiet₃
      at_ := ?_ }⟩
  refine ColdWildcardResolvingHistory.At.of_ready rows
    ((congrArg (·.udp.count) (sync_sockets_slow_return run).fields).trans named) ?_ clearedNext
    (fun i some_ => ?_) (lookupsLeft ▸ ColdWildcardLookups.left_sound (ColdWildcardLookups.left_sound sound₁ _) _)
    fun i hop waits => ?_
  · simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append]
    rw [coldWildcardDropReports_append, ← List.append_assoc (coldWildcardOwed _ _), pullHistory_ordinary_append]
    simp only [List.append_assoc] at finalRel ⊢
    exact finalRel
  · obtain ⟨t, ht, slot, pos, family⟩ := st₀.body.lookupHead i (by
      rw [← (ColdWildcardLookups.left_some some_).2]; exact some_)
    exact ⟨_, left_heads some_ ht slot, slot, pos, family⟩
  · have some_ : history.lookups.left (coldWildcardGone (pre ++ (first ++ later))) i ≠ .none := fun h => by
      change (history.lookups.left _ i).hop? = _ at waits
      rw [h] at waits; cases waits
    change (history.lookups.left _ i).hop? = _ at waits
    rw [(ColdWildcardLookups.left_some some_).2] at waits
    obtain ⟨t, ht, slot, pos, source, event⟩ := logged i hop waits
    exact ⟨_, left_heads some_ ht slot, slot, pos, source, List.mem_append_left _ event⟩

/-- Every wildcard queued before the sync, at its own index. Its lookup had
failed, and the first drain refused it with `AddressUnreachable6`. Or it did not
fit, and the second drain refused it with `DoesNotFit`. Or it is still queued,
moved down by the entries gone from its row. At the front of a row nothing left,
it waits for the same lookup. -/
theorem ColdWildcardResolvingSynced.accounted {ss ss' : Sockets}
    {pre post : List ColdWildcardManyDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.At udp c₀ facts₀ n ss) {t : ColdWildcardTracked} (ht : t ∈ history.base.tracked) :
    (∃ hop d, t.pos = 0 ∧ history.lookups t.occ.slot = .failed hop ∧
      coldWildcardDropsAt pre t.occ.slot = [d] ∧ d.occ = some t.occ ∧
      d.report = .IpResult (some t.occ.slot) (.Refused .AddressUnreachable6) ∧
      .refused t.occ hop ∈ coldWildcardFailedLog history.lookups pre ∧
      .unsentRefusal t.occ .AddressUnreachable6 ∈ coldWildcardFailedEvents pre ∧
      .drainUnsentRefusal t.occ .AddressUnreachable6
        (.IpResult (some t.occ.slot) (.Refused .AddressUnreachable6)) ∈ coldWildcardFailedEvents pre) ∨
    (∃ d k, t.pos = coldWildcardGone pre t.occ.slot + k ∧
      (coldWildcardDropsAt post t.occ.slot)[k]? = some d ∧ d.occ = some t.occ ∧
      d.report = .Sent (.Refused .DoesNotFit) ∧
      .syncDropUnfit t.occ t.pos (udpSyncLive s.stack) ∈
        coldWildcardDropEvents (udpSyncLive s.stack) pre post) ∨
    (∃ pos, t.pos = pos + coldWildcardGone (pre ++ post) t.occ.slot ∧
      ({ t with pos := pos } : ColdWildcardTracked).rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 ∈
        coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) history.base.tracked ∧
      coldWildcardRecheckEvent (udpSyncLive s.stack) t pos ∈
        coldWildcardRecheckEvents (udpSyncLive s.stack) (coldWildcardGone (pre ++ post)) history.base.tracked ∧
      (t.pos = 0 → history.lookups.left (coldWildcardGone (pre ++ post)) t.occ.slot =
        history.lookups t.occ.slot)) := by
  obtain ⟨_, _, _, _, st⟩ := initial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, first, _, second, _⟩ := synced.stages
  have at_ := coldWildcardOccAt_of_mem st.body.ordered ht
  have count := coldWildcardGone_append pre post t.occ.slot
  by_cases early : t.pos < coldWildcardGone pre t.occ.slot
  · -- Its lookup had failed.
    rcases first.row_drops t.occ.slot with ⟨none_, _⟩ | ⟨d, _, _, _, _, _, one, slot, _, _, _, _, _, report, lookup⟩
    · unfold coldWildcardGone at early; rw [none_] at early; exact (Nat.not_lt_zero _ early).elim
    have single : coldWildcardGone pre t.occ.slot = 1 := by unfold coldWildcardGone; rw [one]; rfl
    have pos : t.pos = 0 := by omega
    have own : d.occ = some t.occ := by
      have occs := first.occs t.occ.slot
      rw [one, single] at occs
      rw [pos] at at_
      have := (List.cons.inj occs).1
      exact this.trans at_
    obtain ⟨hop, lost⟩ := lookup _ own
    have member : d ∈ pre := List.mem_of_mem_filter (by rw [← coldWildcardDropsAt, one]; exact List.mem_singleton.mpr rfl)
    refine .inl ⟨hop, d, pos, lost, one, own, report, List.mem_filterMap.mpr ⟨d, member, ?_⟩,
      List.mem_flatMap.mpr ⟨d, member, ?_⟩, List.mem_flatMap.mpr ⟨d, member, ?_⟩⟩
    · rw [own, slot, lost]
    · rw [own]; exact List.mem_cons_self
    · rw [own, report]; exact List.mem_cons_of_mem _ List.mem_cons_self
  by_cases gone : t.pos < coldWildcardGone (pre ++ post) t.occ.slot
  · -- It did not fit.
    have lt : t.pos - coldWildcardGone pre t.occ.slot < (coldWildcardDropsAt post t.occ.slot).length := by
      change _ < coldWildcardGone post t.occ.slot; omega
    have back : coldWildcardGone pre t.occ.slot + (t.pos - coldWildcardGone pre t.occ.slot) = t.pos := by omega
    have own : ((coldWildcardDropsAt post t.occ.slot)[t.pos - coldWildcardGone pre t.occ.slot]).occ = some t.occ := by
      have occs := congrArg (·[t.pos - coldWildcardGone pre t.occ.slot]?) (second.occs t.occ.slot)
      rw [first.left_eq.1, funext (coldWildcardOccAt_afterDrops _ _ t.occ.slot)] at occs
      simpa [lt, back, at_] using occs
    refine .inr (.inl ⟨_, _, back.symm, List.getElem?_eq_getElem lt, own,
      synced.postUnfit _ (List.mem_of_mem_filter (List.getElem_mem lt)), ?_⟩)
    have event := mem_coldWildcardDropEvents (live := udpSyncLive s.stack) pre (List.getElem?_eq_getElem lt) own
    rwa [back] at event
  · have kept := Nat.le_of_not_lt gone
    refine .inr (.inr ⟨t.pos - coldWildcardGone (pre ++ post) t.occ.slot, (Nat.sub_add_cancel kept).symm, ?_, ?_,
      fun pos => ?_⟩)
    · exact List.mem_map.mpr ⟨_, mem_coldWildcardAfterDrops.mpr (by simpa [Nat.sub_add_cancel kept] using ht), rfl⟩
    · exact List.mem_filterMap.mpr ⟨t, ht, by simp [gone]⟩
    · unfold ColdWildcardLookups.left; rw [ite_eq_left (by omega)]

#print axioms coldWildcardResolving_sync_sockets_slow
#print axioms ColdWildcardResolvingSynced.accounted

end StackGlue.Poll

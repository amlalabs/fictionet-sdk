import StackProofs.Top.Glue.PollUdpColdWildcardManySyncReturn
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncTable
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheck
import StackProofs.Top.Glue.PollUdpRetainedBundleSync

/-! # Native `InterfaceOf.sync_sockets_slow` with any number of queued cold UDP wildcards

The whole native call: the sources and addresses are written, the owed reports
are drained at the old limits, the new limits are written, the entries that no
longer fit are dropped and reported, every queued source is checked again, and
the deferral marks are cleared. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The UDP configuration a sync from this stack leaves current. -/
def udpSyncLive {R MB : Usize} (st : Stack R MB) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of st.sources.1 (addressListsOf st.addresses), s6 := st.sources.2
    addrs := addressListsOf st.addresses, z4 := st.sizes.1, z6 := st.sizes.2 }

/-- The reports of `drops`, each with the wildcard it is for. -/
def coldWildcardDropReports (drops : List ColdWildcardManyDrop) :
    List (Ab × Option ColdWildcardOccurrence) :=
  drops.map fun d => (d.report, d.occ)

section ColdWildcardManySync

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

theorem coldWildcardDropReports_append (drops later : List ColdWildcardManyDrop) :
    coldWildcardDropReports (drops ++ later) =
      coldWildcardDropReports drops ++ coldWildcardDropReports later := List.map_append

/-- The history of two report lists, one after the other. -/
theorem pullHistory_ordinary_append (first later : List (Ab × Option ColdWildcardOccurrence)) :
    pullHistoryOfReports (coldWildcardOrdinaryReports (first ++ later)) =
      pullHistoryOfReports (coldWildcardOrdinaryReports first) ++
        pullHistoryOfReports (coldWildcardOrdinaryReports later) := by
  simp [pullHistoryOfReports, coldWildcardOrdinaryReports]

/-- `set_sizes` with the report slot empty: the entries it dropped, their reports
in the slot, and the fields it wrote. -/
theorem ColdWildcardManySizeOutcome.drops_of_free
    {mem : memory.Memory UM U P Rows Addr} {u u' : Udp UM U P Rows Addr} {z4 z6 n : Usize}
    {tracked tracked' : List ColdWildcardTracked}
    {refusal refusal' : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {drops : List ColdWildcardManyDrop}
    (out : ColdWildcardManySizeOutcome mem u u' z4 z6 n tracked refusal drops tracked' refusal')
    (free : u.send_error = none) :
    ColdWildcardDrops mem z4 z6 u.rows tracked drops u'.rows tracked' ∧
    coldWildcardOwed u' refusal' = coldWildcardDropReports drops ∧
    u' = { u with
      size4_max := z4, size6_max := z6, rows := u'.rows
      send_error := u'.send_error, send_error_at := u'.send_error_at } := by
  cases out with
  | occupied taken _ => exact (taken free).elim
  | allFit _ _ frame =>
    subst frame
    exact ⟨.nil _ _, by simp [coldWildcardOwed, coldWildcardDropReports, free], rfl⟩
  | dropped d _ lim _ _ _ one report frame =>
    have err : u'.send_error = some (.TooLarge lim) := by rw [frame]
    have at_ : u'.send_error_at = UNFIT := by rw [frame]
    refine ⟨.cons one (.nil _ _), ?_, by rw [err, at_]; exact frame⟩
    simp only [coldWildcardOwed, coldWildcardDropReports, err, at_, ↓reduceIte, List.map_cons,
      List.map_nil, report]
    cases d.occ <;> rfl

/-- The result of one `sync_sockets_slow`. `pre` are the entries the first drain
dropped at the old limits, `post` those dropped at the new ones. `esPre` and
`esPost` are the ordinary run's events for the two drains, and `oldAddrs` is what
the UDP host's addresses read as before the call. -/
structure ColdWildcardManySynced
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB)
    (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (wcLog : List ColdWildcardEvent) (pre post : List ColdWildcardManyDrop)
    (esPre esPost : List RetainedUdpEvent) (oldAddrs : UdpEffect.AddressLists) : Prop where
  ret : SyncSocketsSlowReturn tcp udp s ss ss'
  /-- The native stages of this run, with both report lists in native order, and
  every entry that went, at the limits it was dropped at. -/
  stages : ∃ addrs' uPre uSized uDrained uChecked tMtu tracked₁ tracked₂,
    RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
      ((coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre).map Prod.fst)
      ((coldWildcardDropReports post).map Prod.fst) ∧
    ColdWildcardDrops udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.size4_max
      ss.udp.udp.size6_max ss.udp.udp.rows tracked pre uPre.rows tracked₁ ∧
    ColdWildcardDrops udp.fictionet_layer_udpmemoryMemoryInst s.stack.sizes.1 s.stack.sizes.2
      uPre.rows tracked₁ post uDrained.rows tracked₂
  table : UdpSyncedTable udp.fictionet_layer_udpmemoryMemoryInst (udpSyncLive s.stack) (pre ++ post)
    ss.udp.udp ss'.udp.udp
  oldReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst
    ss.udp.udp.addresses oldAddrs
  /-- A drain that reported only wildcards is no event of the ordinary run. -/
  preQuiet : (∀ r ∈ coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre, r.2.isSome) →
    esPre = []
  postQuiet : (∀ r ∈ coldWildcardDropReports post, r.2.isSome) → esPost = []
  rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
    (l ++ (esPre ++ [.configured (.configure
        { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := oldAddrs
          z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
      esPost ++ [.refresh (udpSyncLive s.stack)]))
    (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports
      (coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports (pre ++ post))))
    (coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) tracked) none
    (wcLog ++ coldWildcardSyncEvents (udpSyncLive s.stack) ss.udp.udp refusal (pre ++ post) tracked)

/-- Native `sync_sockets_slow` from the many-wildcard relation to itself, with
every queued wildcard unchecked or held. A local refusal may be owed. -/
theorem coldWildcardMany_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h
      tracked refusal wcLog)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
        pre post esPre esPost oldAddrs := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have reads := addresses ss.udp.udp.addresses s.stack.addresses addrs' steps.setAddresses
  have targetOk := sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer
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
  obtain ⟨esPre, q₁, tagged₁, tracked₁, pre, preTrace, preGone, preFrame, ps₁, sound₁, live₁, quiet₁⟩ :=
    (st.set_sources_pending reads targetOk).drain_send_errors_ordered storage.rows hSendFacts phases
      (fun _ => st.slotSound) steps.preDrain
  obtain ⟨first, tracked₂, refusal₂, outcome, ps₂⟩ :=
    ps₁.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 storage.rows (.inl steps.preDrainEmpty) steps.setSizes
  obtain ⟨sizeGone, owed₂, sizeFrame⟩ := outcome.drops_of_free steps.preDrainEmpty
  obtain ⟨esPost, q₃, tagged₃, tracked₃, later, postTrace, postGone, postFrame, ps₃, sound₃, _, quiet₃⟩ :=
    ps₂.drain_send_errors_ordered storage.rows hSendFacts
      (sizeGone.phases (preGone.phases phases)) (fun _ => sound₁) steps.postDrain
  have z4Eq : uSized.size4_max = s.stack.sizes.1 := by rw [sizeFrame]
  have z6Eq : uSized.size6_max = s.stack.sizes.2 := by rw [sizeFrame]
  have reports : coldWildcardOwed uSized refusal₂ ++ later.map (fun d => (d.report, d.occ)) =
      coldWildcardDropReports (first ++ later) := by
    rw [owed₂, coldWildcardDropReports_append]; rfl
  rw [reports] at postTrace ps₃ quiet₃
  rw [z4Eq, z6Eq] at postGone
  have secondGone := sizeGone.append postGone
  have installed : uDrained = { ss.udp.udp with
      rows := uDrained.rows, source4 := uDrained.source4, source6 := (udpSyncLive s.stack).s6
      addresses := uDrained.addresses, size4_max := (udpSyncLive s.stack).z4
      size6_max := (udpSyncLive s.stack).z6
      send_error := none, send_error_at := uDrained.send_error_at } := by
    rw [preFrame] at sizeFrame
    rw [sizeFrame] at postFrame
    rw [postFrame]; rfl
  have source4 : uDrained.source4 = s.stack.sources.1 := by
    rw [postFrame, sizeFrame, preFrame]
  have checkedLive : udpCheckedLive uDrained (addressListsOf s.stack.addresses) = udpSyncLive s.stack := by
    unfold udpCheckedLive
    rw [source4, installed]; rfl
  obtain ⟨⟨old4, old6, oldAddrs, ready⟩, drainedReads, installedOk⟩ :=
    ps₃.check_ready steps.postDrainEmpty sound₃
      (wcLog ++ coldWildcardSyncEvents (udpSyncLive s.stack) ss.udp.udp refusal (pre ++ (first ++ later)) tracked)
  obtain ⟨checkedRel, checkedTable, _⟩ :=
    coldWildcardMany_check_sources storage ready drainedReads installedOk steps.checkSources
  obtain ⟨unblockedRead, _, _, _, finalRel⟩ :=
    coldWildcardMany_unblocked_of_run storage.rows checkedRel unblocked
  have trackedEq : tracked₃ = coldWildcardAfterDrops (coldWildcardGone (pre ++ (first ++ later))) tracked := by
    rw [secondGone.tracked_eq, preGone.tracked_eq, coldWildcardAfterDrops_add]
    exact congrArg (coldWildcardAfterDrops · tracked)
      (funext fun i => (coldWildcardGone_append pre (first ++ later) i).symm)
  have configured : (UdpLiveCfg.ofCfg (cfgWithLive c₀ q₁.live)).withSizes s.stack.sizes.1 s.stack.sizes.2 =
      { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := (cfgWithLive c₀ q.live).addrs
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } := by
    rw [live₁, st.body.config.source4, st.body.config.source6]; rfl
  refine ⟨pre, first ++ later, esPre, esPost, (cfgWithLive c₀ q.live).addrs,
    { ret := sync_sockets_slow_return run
      stages := ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, tracked₁, tracked₃,
        ⟨run, steps, reads, preTrace, postTrace, unblocked⟩, preGone, secondGone⟩
      table := udpSyncedTable_of_steps preGone secondGone installed (by rw [source4]; rfl)
        drainedReads checkedTable unblockedRead
      oldReads := st.body.config.addresses
      preQuiet := fun all => (quiet₁ all).1
      postQuiet := fun all => (quiet₃ all).1
      rel := ?_ }⟩
  rw [checkedLive, trackedEq, configured] at finalRel
  rw [coldWildcardDropReports_append, ← List.append_assoc (coldWildcardOwed _ _),
    pullHistory_ordinary_append]
  simp only [List.append_assoc] at finalRel ⊢
  exact finalRel

/-- With nothing tracked it is the ordinary retained relation, before and after,
and the history gains both report lists whole. -/
theorem coldWildcardMany_sync_sockets_slow_none
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h [] none []
        pre post esPre esPost oldAddrs ∧
      (∀ d ∈ pre ++ post, d.occ = none) ∧
      RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ (esPre ++ [.configured (.configure
            { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := oldAddrs
              z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
          esPost ++ [.refresh (udpSyncLive s.stack)]))
        (h ++ pullHistoryOfReports
          ((coldWildcardOwed ss.udp.udp none ++ coldWildcardDropReports (pre ++ post)).map Prod.fst)) := by
  obtain ⟨pre, post, esPre, esPost, oldAddrs, synced⟩ :=
    coldWildcardMany_sync_sockets_slow storage addresses hSendFacts sources (by simp)
      (coldWildcardMany_nil_iff (wcLog := []).mpr rel) run
  obtain ⟨_, _, _, _, _, _, _, _, _, first, second⟩ := synced.stages
  obtain ⟨rfl, ordinaryPre⟩ := first.none_tracked
  obtain ⟨_, ordinaryPost⟩ := second.none_tracked
  have ordinary : ∀ d ∈ pre ++ post, d.occ = none := fun d hd =>
    (List.mem_append.mp hd).elim (ordinaryPre d) (ordinaryPost d)
  refine ⟨pre, post, esPre, esPost, oldAddrs, synced, ordinary, ?_⟩
  have all_ : ∀ r ∈ coldWildcardOwed ss.udp.udp none ++ coldWildcardDropReports (pre ++ post),
      r.2.isNone := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · unfold coldWildcardOwed at hr
      split at hr
      · cases hr
      · rw [List.mem_singleton.mp hr]; rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      simp [ordinary d hd]
  have after := synced.rel
  unfold coldWildcardOrdinaryReports at after
  rw [List.filter_eq_self.mpr all_] at after
  exact coldWildcardMany_nil_iff.mp after

/-- The same wildcard queued twice in one row, at `p` and at `p'`. `gone` entries
left the front of the row, so the result holds the copies at `gone` or later,
each at its own index: both, the second alone, or neither. -/
theorem coldWildcardMany_sync_sockets_slow_repeated
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {p p' : Nat} {phase phase' : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (hPhase' : phase' = .unchecked ∨ phase' = .syncedHeld)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h
      [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal wcLog)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h
        [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal wcLog pre post esPre esPost oldAddrs ∧
      let gone := coldWildcardGone (pre ++ post) occ.slot
      let after : ColdWildcardPhase :=
        if coldWildcardFallbackOk occ.family (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6
        then .syncedHeld else .unchecked
      p < p' ∧ coldWildcardSynced (udpSyncLive s.stack) (pre ++ post)
          [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] =
        if gone ≤ p then [⟨occ, p - gone, after⟩, ⟨occ, p' - gone, after⟩]
        else if gone ≤ p' then [⟨occ, p' - gone, after⟩] else [] := by
  have lt : p < p' := by
    obtain ⟨_, _, st⟩ := rel
    exact (List.pairwise_cons.mp st.body.ordered).1 _ (List.mem_singleton.mpr rfl) rfl
  obtain ⟨pre, post, esPre, esPost, oldAddrs, synced⟩ :=
    coldWildcardMany_sync_sockets_slow storage addresses hSendFacts sources
      (by simp [hPhase, hPhase']) rel run
  refine ⟨pre, post, esPre, esPost, oldAddrs, synced, lt, ?_⟩
  unfold coldWildcardSynced coldWildcardAfterDrops
  by_cases first : coldWildcardGone (pre ++ post) occ.slot ≤ p
  · have second := Nat.le_trans first (Nat.le_of_lt lt)
    simp [ColdWildcardTracked.rechecked, first, Nat.not_lt.mpr first, Nat.not_lt.mpr second]
  · by_cases second : coldWildcardGone (pre ++ post) occ.slot ≤ p' <;>
      simp [ColdWildcardTracked.rechecked, first, second, Nat.not_le.mp first]

end ColdWildcardManySync

#print axioms coldWildcardMany_sync_sockets_slow
#print axioms coldWildcardMany_sync_sockets_slow_none
#print axioms coldWildcardMany_sync_sockets_slow_repeated

end StackGlue.Poll

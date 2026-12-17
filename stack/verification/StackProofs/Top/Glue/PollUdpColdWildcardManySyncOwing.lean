import StackProofs.Top.Glue.PollUdpColdWildcardManySync
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwingState
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwingFailed

/-! # Native `InterfaceOf.sync_sockets_slow` entered while a SEND error is owed

The call from `ColdWildcardManyOwingState`, in which failed ordinary heads may be
queued behind a taken `send_error` slot. The first drain reports the owed error
and then each failed head. The result is `ColdWildcardManySynced`, as from the
full relation: the same stages, table, reports and histories. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySyncOwing

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Native `sync_sockets_slow` from the owing state to the many-wildcard relation.
The entries of `pre` left in the first drain, at the old limits; a head that had
failed on entry is the first of them on its row. A tracked wildcard is unchecked
or held whenever an error is owed, so `phases` is asked for only when none is. -/
theorem coldWildcardManyOwing_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (phases : ss.udp.udp.send_error = none →
      ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged tracked refusal)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
        pre post esPre esPost oldAddrs ∧
      (∀ i sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          ss.udp.udp.rows i = ok (some sock) → sock.wait_v6 = .Failed →
        FailedHeadReported udp.fictionet_layer_udpmemoryMemoryInst pre i sock) := by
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
  obtain ⟨afterUdp, unblocked, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : afterUdp = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  obtain ⟨esPre, q₁, tagged₁, tracked₁, pre, preTrace, preGone, preFrame, ps₁, sound₁, live₁, quiet₁, vacant⟩ :=
    st.sources_drain storage.rows hSendFacts phases reads targetOk steps.preDrain
  have held : ∀ t ∈ tracked₁, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
    by_cases free : ss.udp.udp.send_error = none
    · exact preGone.phases (phases free)
    · exact preGone.phases (st.phases_of_owed free)
  obtain ⟨first, tracked₂, refusal₂, outcome, ps₂⟩ :=
    ps₁.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 storage.rows (.inl steps.preDrainEmpty) steps.setSizes
  obtain ⟨sizeGone, owed₂, sizeFrame⟩ := outcome.drops_of_free steps.preDrainEmpty
  obtain ⟨esPost, q₃, tagged₃, tracked₃, later, postTrace, postGone, postFrame, ps₃, sound₃, _, quiet₃⟩ :=
    ps₂.drain_send_errors_ordered storage.rows hSendFacts
      (sizeGone.phases held) (fun _ => sound₁) steps.postDrain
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
      rel := ?_ }, fun i sock read failed => ?_⟩
  swap
  · refine (preGone.failed_head read failed).resolve_left fun still => ?_
    obtain ⟨_, _, _, _, _, after⟩ := vacant []
    have free := after.body.report
    rw [ColdWildcardManyReport, show uPre.send_error = none from steps.preDrainEmpty] at free
    refine after.body.not_failed free after.slotSound ?_ still failed
    by_contra outside
    rw [(udpRowsOkOfLawful storage.rows).past uPre.rows n i after.body.count
      (Nat.le_of_not_gt outside)] at still
    cases Library.ok_inj still
  rw [checkedLive, trackedEq, configured] at finalRel
  rw [coldWildcardDropReports_append, ← List.append_assoc (coldWildcardOwed _ _),
    pullHistory_ordinary_append]
  simp only [List.append_assoc] at finalRel ⊢
  exact finalRel

/-- With nothing tracked the result is the ordinary retained relation. A wildcard
that left its queue earlier may still own the owed report, which is then in the
raw list and not in the ordinary history. -/
theorem coldWildcardManyOwing_sync_sockets_slow_none
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged [] refusal)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h [] refusal []
        pre post esPre esPost oldAddrs ∧
      (∀ i sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          ss.udp.udp.rows i = ok (some sock) → sock.wait_v6 = .Failed →
        FailedHeadReported udp.fictionet_layer_udpmemoryMemoryInst pre i sock) ∧
      (∀ d ∈ pre ++ post, d.occ = none) ∧
      RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ (esPre ++ [.configured (.configure
            { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := oldAddrs
              z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
          esPost ++ [.refresh (udpSyncLive s.stack)]))
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed ss.udp.udp refusal) ++
          (pre ++ post).map (·.report))) := by
  obtain ⟨pre, post, esPre, esPost, oldAddrs, synced, failed⟩ :=
    coldWildcardManyOwing_sync_sockets_slow (wcLog := []) storage addresses hSendFacts sources
      (by simp) st run
  obtain ⟨_, _, _, _, _, _, _, _, _, first, second⟩ := synced.stages
  obtain ⟨rfl, ordinaryPre⟩ := first.none_tracked
  obtain ⟨_, ordinaryPost⟩ := second.none_tracked
  have ordinary : ∀ d ∈ pre ++ post, d.occ = none := fun d hd =>
    (List.mem_append.mp hd).elim (ordinaryPre d) (ordinaryPost d)
  refine ⟨pre, post, esPre, esPost, oldAddrs, synced, failed, ordinary, ?_⟩
  have drops : coldWildcardOrdinaryReports (coldWildcardDropReports (pre ++ post)) =
      (pre ++ post).map (·.report) := by
    unfold coldWildcardOrdinaryReports coldWildcardDropReports
    rw [List.filter_eq_self.mpr fun r hr => ?_, List.map_map]
    · rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      simp [ordinary d hd]
  have after := synced.rel
  rw [show ∀ a b, coldWildcardOrdinaryReports (a ++ b) =
      coldWildcardOrdinaryReports a ++ coldWildcardOrdinaryReports b from
    fun a b => by simp [coldWildcardOrdinaryReports], drops] at after
  exact coldWildcardMany_nil_iff.mp after

/-- The same wildcard queued twice in one row, at `p` and at `p'`. `gone` entries
left the front of the row, failed heads among them, and the result holds the
copies at `gone` or later, each at its own index. -/
theorem coldWildcardManyOwing_sync_sockets_slow_repeated
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {p p' : Nat} {phase phase' : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (phases : ss.udp.udp.send_error = none → (phase = .unchecked ∨ phase = .syncedHeld) ∧
      (phase' = .unchecked ∨ phase' = .syncedHeld))
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h
        [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal wcLog pre post esPre esPost oldAddrs ∧
      (∀ i sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          ss.udp.udp.rows i = ok (some sock) → sock.wait_v6 = .Failed →
        FailedHeadReported udp.fictionet_layer_udpmemoryMemoryInst pre i sock) ∧
      let gone := coldWildcardGone (pre ++ post) occ.slot
      let after : ColdWildcardPhase :=
        if coldWildcardFallbackOk occ.family (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6
        then .syncedHeld else .unchecked
      p < p' ∧ coldWildcardSynced (udpSyncLive s.stack) (pre ++ post)
          [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] =
        if gone ≤ p then [⟨occ, p - gone, after⟩, ⟨occ, p' - gone, after⟩]
        else if gone ≤ p' then [⟨occ, p' - gone, after⟩] else [] := by
  have lt : p < p' := by
    exact (List.pairwise_cons.mp st.body.ordered).1 _ (List.mem_singleton.mpr rfl) rfl
  obtain ⟨pre, post, esPre, esPost, oldAddrs, synced, failed⟩ :=
    coldWildcardManyOwing_sync_sockets_slow storage addresses hSendFacts sources
      (fun free => by simp [phases free]) st run
  refine ⟨pre, post, esPre, esPost, oldAddrs, synced, failed, lt, ?_⟩
  unfold coldWildcardSynced coldWildcardAfterDrops
  by_cases first : coldWildcardGone (pre ++ post) occ.slot ≤ p
  · have second := Nat.le_trans first (Nat.le_of_lt lt)
    simp [ColdWildcardTracked.rechecked, first, Nat.not_lt.mpr first, Nat.not_lt.mpr second]
  · by_cases second : coldWildcardGone (pre ++ post) occ.slot ≤ p' <;>
      simp [ColdWildcardTracked.rechecked, first, second, Nat.not_le.mp first]

end ColdWildcardManySyncOwing

#print axioms coldWildcardManyOwing_sync_sockets_slow
#print axioms coldWildcardManyOwing_sync_sockets_slow_none
#print axioms coldWildcardManyOwing_sync_sockets_slow_repeated

end StackGlue.Poll

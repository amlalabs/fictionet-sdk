import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsDrain
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReports
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsRows
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwing

/-! # The head drops of one native slow sync in the order of the native run

A `ColdWildcardManySynced` receipt fixes the drops of each row and their order on
that row. It does not fix the order between rows: every size drop has the same
report. Here the order is the one of the native run, and each drop is tied to the
pull that reads the slot the drop filled. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardSyncOrder

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The drops of the native run, `pre'` and `post'`, for a receipt that lists
them as `pre` and `post`. -/
theorem ColdWildcardManySynced.native_order
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (phases : ss.udp.udp.send_error = none →
      ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged tracked refusal)
    (synced : ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
      pre post esPre esPost oldAddrs) :
    ∃ addrs' uPre uSized uDrained uChecked tMtu pre' post',
      let start := { ss.udp.udp with
        source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      let old := (ss.udp.udp.size4_max, ss.udp.udp.size6_max)
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        ((coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre').map Prod.fst)
        ((coldWildcardDropReports post').map Prod.fst) ∧
      ColdWildcardSyncReported udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now old
        s.stack.sizes start uPre uSized uDrained (udpSyncLive s.stack)
        (coldWildcardOwed ss.udp.udp refusal) pre' post' tracked ∧
      ColdWildcardDropsPulled udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now old
        start.rows tracked start (coldWildcardOwed ss.udp.udp refusal).length pre' ∧
      ColdWildcardDropsPulled udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
        s.stack.sizes uPre.rows (coldWildcardAfterDrops (coldWildcardGone pre') tracked) uSized 0 post' ∧
      (∀ i, coldWildcardDropsAt pre' i = coldWildcardDropsAt pre i ∧
        coldWildcardDropsAt post' i = coldWildcardDropsAt post i) ∧
      coldWildcardSynced (udpSyncLive s.stack) (pre' ++ post') tracked =
        coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) tracked := by
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, tracked₁, tracked₂, receipt, first, second⟩ :=
    synced.stages
  have steps := receipt.steps
  have held : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
    by_cases free : ss.udp.udp.send_error = none
    · exact phases free
    · exact st.phases_of_owed free
  have targetOk := sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer
  obtain ⟨pre', _, _, _, _, _, _, preTrace, preGone, prePulled, ps₁⟩ :=
    (st.set_sources_pending receipt.readsAddresses targetOk).drain_in_order storage.rows hSendFacts
      held steps.preDrain
  obtain rfl := preGone.tracked_eq
  have rowsPre := preGone.row_unique first
  have moved : tracked₁ = coldWildcardAfterDrops (coldWildcardGone pre') tracked := by
    rw [first.tracked_eq]
    exact congrArg (coldWildcardAfterDrops · tracked)
      (funext fun i => congrArg List.length (rowsPre i).symm)
  subst moved
  obtain ⟨drops, _, refusal₂, outcome, ps₂⟩ :=
    ps₁.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 storage.rows (.inl steps.preDrainEmpty) steps.setSizes
  obtain ⟨sizeGone, owed₂, sizeFrame⟩ := outcome.drops_of_free steps.preDrainEmpty
  obtain ⟨later, _, _, _, _, _, _, postTrace, postGone, postPulled, _⟩ :=
    ps₂.drain_in_order storage.rows hSendFacts (sizeGone.phases (preGone.phases held)) steps.postDrain
  have z4 : uSized.size4_max = s.stack.sizes.1 := by rw [sizeFrame]
  have z6 : uSized.size6_max = s.stack.sizes.2 := by rw [sizeFrame]
  rw [z4, z6] at postGone postPulled
  have pulled := ColdWildcardDropsPulled.refill (limits := s.stack.sizes) sizeGone owed₂ postTrace postPulled
  rw [owed₂, ← coldWildcardDropReports_append] at postTrace
  have gone := sizeGone.append postGone
  have rowsPost := gone.row_unique second
  refine ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, pre', drops ++ later,
    ⟨receipt.ran, steps, receipt.readsAddresses, preTrace, postTrace, receipt.udpUnblocked⟩,
    coldWildcardSyncReported_of_drains _ st.body.ordered
      (by rw [coldWildcardOwed_length]; split <;> simp) preGone gone preTrace postTrace,
    prePulled, pulled, fun i => ⟨rowsPre i, rowsPost i⟩, ?_⟩
  have counts : coldWildcardGone (pre' ++ (drops ++ later)) = coldWildcardGone (pre ++ post) := by
    funext i
    rw [coldWildcardGone_append pre', coldWildcardGone_append pre]
    exact congrArg₂ (·.length + ·.length) (rowsPre i) (rowsPost i)
  unfold coldWildcardSynced
  rw [counts]

end ColdWildcardSyncOrder

#print axioms ColdWildcardManySynced.native_order

end StackGlue.Poll

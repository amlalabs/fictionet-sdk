import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptFirst
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptSecond
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptIndex
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptRows
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptReorder
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsRows

/-! # The native report receipt of `sync_sockets_slow` while cold wildcards wait -/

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

/-- The reports of a sync that returned `ss'`. `post'` is `post` in the order of
the native run: all size drops have the same report, so a receipt alone fixes
their order only on each row. The receipt holds for `post'` as it did for `post`. -/
theorem ColdWildcardResolvingSynced.report_receipt {ss ss' : Sockets}
    {pre post : List ColdWildcardManyDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (initial : history.At udp c₀ facts₀ n ss)
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs) :
    ∃ post',
      ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post' esPre esPost oldAddrs ∧
      (∀ i, coldWildcardDropsAt post' i = coldWildcardDropsAt post i) ∧
      ∃ addrs' uPre uSized uDrained uChecked tMtu,
        RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
          ((coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre).map Prod.fst)
          ((coldWildcardDropReports post').map Prod.fst) ∧
        NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst uPre.rows n.val ∧
        UdpTableChecked udp.fictionet_layer_udpmemoryMemoryInst (addressListsOf s.stack.addresses)
          uDrained uChecked ∧
        UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst uChecked ss'.udp.udp ∧
        ColdWildcardResolvingReports udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now s.stack.sizes
          { ss.udp.udp with
            source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
          uPre uSized uDrained ss'.udp.udp (udpSyncLive s.stack)
          (coldWildcardOwed ss.udp.udp history.base.refusal) pre post' history.base.tracked history.lookups := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨_, _, q, tagged, st⟩ := initial
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, tracked₁, tracked₂, receipt, z4, z6, first, noneFailed,
    second, checked, unblocked⟩ := synced.stages
  have steps := receipt.steps
  obtain ⟨queued, rowsWait⟩ := st.body.rows_queued rows
  obtain rfl := first.left_eq.1
  let u : Udp UM U P Rows Addr := { ss.udp.udp with
    source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
  have owedSame : coldWildcardOwed u history.base.refusal = coldWildcardOwed ss.udp.udp history.base.refusal := rfl
  -- The first drain: its drops are the ones the receipt lists.
  obtain ⟨pre', _, _, preReports, preGone, freeNone, taken⟩ := udp_failed_drain_in_order rows
    (u := u) steps.preDrain history.base.refusal st.body.count queued rowsWait st.notUnfit
  obtain rfl : pre' = pre := by
    refine preGone.unique first ?_
    have both := preReports.unique receipt.preDrain
    rw [owedSame, List.map_append, List.map_append] at both
    have both := List.append_cancel_left both
    unfold coldWildcardDropReports at both
    rw [List.map_map, List.map_map] at both
    exact both
  -- The second drain, in the order of the native run.
  obtain ⟨post', tracked₃, postReports, postGone, pulled, unfit⟩ := udp_resized_drain_in_order rows steps.setSizes
    steps.preDrainEmpty steps.postDrain (first.count.trans st.body.count) (first.queued queued) noneFailed
  have byRow := postGone.row_unique second
  have receipt' : RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
      ((coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre').map Prod.fst)
      ((coldWildcardDropReports post').map Prod.fst) :=
    ⟨receipt.ran, steps, receipt.readsAddresses, receipt.preDrain, postReports, receipt.udpUnblocked⟩
  have synced' := synced.reorder byRow ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, _, tracked₃, receipt', z4, z6,
    first, noneFailed, postGone, checked, unblocked⟩
  have split := fun j t (here : history.base.tracked[j]? = some t) =>
    coldWildcardSyncRemoved_iff st.body.ordered pre' post' here
  have single := coldWildcardOwed_length ss.udp.udp history.base.refusal
  refine ⟨post', synced', byRow, addrs', uPre, uSized, uDrained, uChecked, tMtu, receipt', noneFailed, checked,
    unblocked, ?_⟩
  exact {
    owedFirst := fun r hr => by
      cases slot : ss.udp.udp.send_error with
      | none => simp [coldWildcardOwed, slot] at hr
      | some why =>
        have other := st.notUnfit.resolve_left (by rw [slot]; simp)
        have owed : coldWildcardOwed ss.udp.udp history.base.refusal =
            [(.IpResult (some ss.udp.udp.send_error_at) (.Refused why), history.base.refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, slot, other]
        rw [owed] at hr ⊢
        obtain rfl := List.mem_singleton.mp hr
        refine ⟨rfl, ⟨why, rfl, other, rfl⟩, ?_⟩
        have all_ := receipt.preDrain
        rw [owed] at all_
        exact all_.pulled rfl
    failed := fun k d here => by
      refine ⟨?_, taken k d here⟩
      rw [single, ite_eq_right fun free => by rw [freeNone free] at here; simp at here]
    sized := pulled
    removed := fun r hr => by
      obtain ⟨index, drain, rank⟩ := r
      obtain ⟨d, here, found⟩ := mem_coldWildcardSyncRemoved.mp hr
      cases drain with
      | first =>
        simp only [ColdWildcardSyncDrain.pick, List.nil_append] at here found ⊢
        obtain ⟨t, _, sock, es, met, pay, check, at_, slot, pos, own, _, read, view, entry, source, match_⟩ :=
          first.removed_entry here found
        obtain ⟨_, zero, _, report⟩ := first.owner_at here
        refine ⟨t, d, sock, es, met, pay, check, at_, here, slot.symm, own, by rw [report, slot]; rfl,
          by rw [slot, zero, pos], read, view, entry, source, match_, ?_⟩
        exact receipt.preDrain.pulled (coldWildcard_report_at here)
      | second =>
        simp only [ColdWildcardSyncDrain.pick] at here found ⊢
        obtain ⟨t, sock, es, met, pay, check, at_, slot, pos, own, read, view, entry, source, match_⟩ :=
          first.removed_later pulled here found
        refine ⟨t, d, sock, es, met, pay, check, at_, here, slot.symm, own, unfit d (List.mem_of_getElem? here),
          by rw [slot, pos], read, view, entry, source, match_, ?_⟩
        exact postReports.pulled (coldWildcard_report_at (owed := []) here)
    removedFailed := fun r hr isFirst => by
      obtain ⟨index, drain, rank⟩ := r
      obtain rfl : drain = .first := isFirst
      obtain ⟨d, here, found⟩ := mem_coldWildcardSyncRemoved.mp hr
      simp only [ColdWildcardSyncDrain.pick, List.nil_append] at here found
      obtain ⟨t, hop, _, _, _, _, _, at_, _, pos, _, lost, _⟩ := first.removed_entry here found
      exact ⟨t, hop, at_, pos, lost⟩
    removedUnfit := fun r hr isSecond => by
      obtain ⟨index, drain, rank⟩ := r
      obtain rfl : drain = .second := isSecond
      obtain ⟨d, here, found⟩ := mem_coldWildcardSyncRemoved.mp hr
      simp only [ColdWildcardSyncDrain.pick] at here found
      obtain ⟨t, _, _, _, _, _, at_, _, _, own, _⟩ := first.removed_later pulled here found
      refine ⟨t, d, at_, here, ?_⟩
      have sizes := udp_set_sizes_sizes rows steps.setSizes
      have checked := pulled.size_refused (old := some uPre) rows (by rw [sizes.1, sizes.2])
        (.inr ⟨rfl, uPre, rfl, steps.preDrainEmpty, steps.setSizes, rfl⟩) here
        (unfit d (List.mem_of_getElem? here)) own
      rwa [Nat.zero_add] at checked
    reports := by
      have one := coldWildcardOwnReports_removed (drain := .first) (earlier := []) (tracked := history.base.tracked)
        fun k d (here : pre'[k]? = some d) => by
          obtain ⟨_, zero, owner, report⟩ := first.owner_at here
          exact ⟨by rw [List.nil_append, zero]; exact owner, report⟩
      have two := coldWildcardOwnReports_removed (drain := .second) (earlier := pre') (tracked := history.base.tracked)
        fun k d (here : post'[k]? = some d) => by
          obtain ⟨_, _, _, _, _, _, chain, _⟩ := pulled k d here
          exact ⟨(chain.owner_at here).1, unfit d (List.mem_of_getElem? here)⟩
      simp only [coldWildcardOwnReports, coldWildcardRemovedReports, coldWildcardSyncRemoved,
        List.filterMap_append, List.append_assoc] at one two ⊢
      rw [one, two]
    ordered := coldWildcardSyncRemoved_ordered ..
    once := coldWildcardSyncRemoved_once ..
    split := split
    left := coldWildcardSynced_eq_left split
    kept := fun j t here stays => by
      have member := List.mem_of_getElem? here
      obtain ⟨_, sock, read⟩ := st.body.present t member
      obtain ⟨es, met, pay, m, check, sock', es', met', m', check', facts⟩ := synced'.table.kept_entry queued
        (coldWildcardOccAt_of_mem st.body.ordered member) read fun gone => stays ((split j t here).mpr gone)
      exact ⟨sock, es, met, pay, m, check, sock', es', met', m', check', read, facts⟩
    tokens := fun i some_ => by
      obtain ⟨t, member, rfl, pos, _⟩ := st.body.lookupHead i some_
      obtain ⟨inside, sock, read⟩ := st.body.present t member
      have own := coldWildcardOccAt_of_mem st.body.ordered member
      rw [pos] at own
      have table := synced'.table
      exact coldWildcardTokenOutcome_of_stages (u := u) queued rowsWait first noneFailed postGone unfit
        ⟨table.fields, table.addresses, table.count, table.empty, table.row⟩ synced'.waits member pos own inside read some_ }

/-- The same from the native run. -/
theorem coldWildcardResolving_sync_report_receipt {ss ss' : Sockets}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (initial : history.At udp c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs addrs' uPre uSized uDrained uChecked tMtu,
      ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs ∧
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        ((coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre).map Prod.fst)
        ((coldWildcardDropReports post).map Prod.fst) ∧
      ColdWildcardResolvingReports udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now s.stack.sizes
        { ss.udp.udp with
          source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
        uPre uSized uDrained ss'.udp.udp (udpSyncLive s.stack)
        (coldWildcardOwed ss.udp.udp history.base.refusal) pre post history.base.tracked history.lookups := by
  obtain ⟨pre, post, esPre, esPost, oldAddrs, synced⟩ :=
    coldWildcardResolving_sync_sockets_slow storage addresses hSendFacts sources initial run
  obtain ⟨post', synced', _, addrs', uPre, uSized, uDrained, uChecked, tMtu, receipt, _, _, _, reports⟩ :=
    synced.report_receipt storage initial
  exact ⟨pre, post', esPre, esPost, oldAddrs, addrs', uPre, uSized, uDrained, uChecked, tMtu, synced',
    receipt, reports⟩

#print axioms ColdWildcardResolvingSynced.report_receipt
#print axioms coldWildcardResolving_sync_report_receipt

end StackGlue.Poll

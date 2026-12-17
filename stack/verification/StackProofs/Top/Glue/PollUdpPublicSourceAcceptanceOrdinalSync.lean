import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOwed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFate

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The queued source entry the slow sync leaves, with its real new check and
FIFO position. An entry reported during this sync has no queued projection. -/
def PublicSourceEntry.afterSlowSync (live : UdpLiveCfg) (gone : Usize → Nat)
    (e : PublicSourceEntry) : Option PublicSourceEntry :=
  if e.pos < gone e.slot then none
  else some ((e.at_ (e.pos - gone e.slot)).rechecked live.s4 live.s6 live.addrs)

def PublicUdpOrdinalEntry.afterSourceSlowSync (live : UdpLiveCfg) (gone : Usize → Nat)
    (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with
    queued := entry.queued.bind fun
      | .source source => (source.afterSlowSync live gone).map .source
      | other => some other
    reportOwed := none }

@[simp] theorem PublicUdpOrdinalEntry.afterSourceSlowSync_source (live : UdpLiveCfg) (gone : Usize → Nat)
    (entry : PublicUdpOrdinalEntry) :
    (entry.afterSourceSlowSync live gone).sourceEntry = entry.sourceEntry.bind (PublicSourceEntry.afterSlowSync live gone) := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => rfl
    | some position =>
      cases position with
      | ordinary | bootstrap => rfl
      | source source =>
        simp only [PublicUdpOrdinalEntry.afterSourceSlowSync, PublicUdpOrdinalEntry.sourceEntry, Option.bind_some,
          PublicUdpOrdinalPosition.sourceEntry]
        cases source.afterSlowSync live gone <;> rfl

private theorem publicSourceAfterDrops_rechecked (live : UdpLiveCfg) (gone : Usize → Nat)
    (entries : List PublicSourceEntry) :
    entries.filterMap (PublicSourceEntry.afterSlowSync live gone) =
      (publicSourceAfterDrops gone entries).map (·.rechecked live.s4 live.s6 live.addrs) := by
  rw [publicSourceAfterDrops, List.map_filterMap]
  apply List.filterMap_congr
  intro entry _
  by_cases hit : entry.pos < gone entry.slot <;> simp [PublicSourceEntry.afterSlowSync, hit]

theorem PublicUdpOrdinalAlignment.source_after_slow_sync
    {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {tagged : List (Usize × Udp.Host.PendingSend)} (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (live : UdpLiveCfg) (gone : Usize → Nat) :
    let next := ledger.map (PublicUdpOrdinalEntry.afterSourceSlowSync live gone)
    next.filterMap PublicUdpOrdinalEntry.sourceEntry =
      (publicSourceAfterDrops gone history.entries).map (·.rechecked live.s4 live.s6 live.addrs) ∧
    PublicUdpOrdinalSourceAlignment next
      ((publicSourceAfterDrops gone history.entries).map (fun e => (e.occ, e.pos))) none ∧
    next.length = ledger.length ∧
    (∀ id : Nat, next[id]? = ledger[id]?.map (PublicUdpOrdinalEntry.afterSourceSlowSync live gone)) ∧
    (next.map fun entry => (entry.accepted, entry.acceptedPos)) =
      ledger.map fun entry => (entry.accepted, entry.acceptedPos) := by
  have sources : (ledger.map (PublicUdpOrdinalEntry.afterSourceSlowSync live gone)).filterMap
      PublicUdpOrdinalEntry.sourceEntry =
      (publicSourceAfterDrops gone history.entries).map (·.rechecked live.s4 live.s6 live.addrs) := by
    simp only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.afterSourceSlowSync_source,
      ← List.filterMap_filterMap, aligned.sources, publicSourceAfterDrops_rechecked]
  refine ⟨sources, ⟨?_, ?_⟩, List.length_map _, fun _ => List.getElem?_map, ?_⟩
  · simp only [sources, List.map_map, Function.comp_def, PublicSourceEntry.rechecked_occ, PublicSourceEntry.rechecked_pos]
  · simp only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.afterSourceSlowSync]
    have empty : ledger.filterMap (fun _ => (none :
        Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))) = [] :=
      List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
    rw [empty]
    rfl
  · rw [List.map_map]
    rfl

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual ordered native slow sync gives the fate of the source datagram
at this acceptance ID, with no comparison of repeated payloads. -/
theorem PublicSourceSynced.source_ordinal_fate
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.OnRows udp c₀ facts₀ n ss)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {id : Nat} {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (atId : ledger[id]? = some entry) (tracked : entry.sourceEntry = some e) :
    let live := udpSyncLive s.stack
    let gone := publicSourceGone (pre ++ post)
    let next := ledger.map (PublicUdpOrdinalEntry.afterSourceSlowSync live gone)
    PublicSourceEntryFate live history pre post e ∧
    next[id]? = some (entry.afterSourceSlowSync live gone) ∧
    ((e.pos < gone e.slot ∧ (entry.afterSourceSlowSync live gone).sourceEntry = none) ∨
      (gone e.slot ≤ e.pos ∧ (entry.afterSourceSlowSync live gone).sourceEntry =
        some ((e.at_ (e.pos - gone e.slot)).rechecked live.s4 live.s6 live.addrs))) := by
  have registered : e ∈ history.entries := by
    rw [← aligned.sources]
    exact List.mem_filterMap.mpr ⟨entry, List.mem_iff_getElem?.mpr ⟨id, atId⟩, tracked⟩
  refine ⟨synced.fate initial registered, by simp only [List.getElem?_map, atId, Option.map_some], ?_⟩
  simp only [PublicUdpOrdinalEntry.afterSourceSlowSync_source, tracked, Option.bind_some, PublicSourceEntry.afterSlowSync]
  split
  · rename_i went
    exact .inl ⟨went, rfl⟩
  · rename_i stayed
    exact .inr ⟨Nat.le_of_not_lt stayed, rfl⟩

/-- The first actual native report belongs to the same structural acceptance
index that owed it on entry to slow sync. Later reports are separate. -/
theorem PublicSourceSynced.first_source_ordinal_report
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.OnRows udp c₀ facts₀ n ss)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why)) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (addrs' : Addr)
      (uPre uSized uDrained uChecked : Udp UM U P Rows Addr) (tMtu : fictionet_layer_tcp.Tcp TM B G C O),
      ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (someOwed : PublicSourceOccurrence ×
        fictionet_interface_datagrams.SendRefusal), ledger[j]? = some other → other.reportOwed = some someOwed → id = j) ∧
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        (.IpResult (some occ.slot) (.Refused why) :: pre.map (·.report)) (post.map (·.report)) := by
  obtain ⟨id, entry, atId, owns, unique⟩ := aligned.owed_id owed
  obtain ⟨_, _, _, initialState⟩ := initial
  have report := initialState.body.report
  rw [owed] at report
  have atRow := initialState.notUnfit.resolve_left (by rw [report.1]; simp)
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, _, _, _, _, _, _, native, _⟩ := synced.stages
  have first : udpSlotReports ss.udp.udp = [.IpResult (some occ.slot) (.Refused why)] := by
    have notUnfit : occ.slot ≠ UNFIT := by simpa only [report.2.1] using atRow
    simp [udpSlotReports, udpSlotReport, report.1, report.2.1, notUnfit]
  rw [first] at native
  exact ⟨id, entry, addrs', uPre, uSized, uDrained, uChecked, tMtu, atId, owns, unique, native⟩


/-- The actual chronological removals on one native row each read the original
row and rank, across both the failed-lookup and the size report stages. -/
theorem PublicSourceSynced.drop_original_position
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {slot : Usize} {k : Nat} {drop : PublicSourceDrop}
    (at_ : (publicSourceDropsAt (pre ++ post) slot)[k]? = some drop) :
    drop.slot = slot ∧ drop.pos = k ∧ drop.occ = publicSourceOccAt history.entries slot k := by
  have sameSlot : drop.slot = slot :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? at_)).2
  obtain ⟨_, _, _, _, _, _, first, later, entries₁, _, _, _, _, before, _, _, _, sized, after, rfl, _⟩ := synced.stages
  rw [publicSourceDropsAt_append] at at_
  refine ⟨sameSlot, ?_⟩
  by_cases early : k < publicSourceGone pre slot
  · rw [List.getElem?_append_left early] at at_
    simpa using before.occs at_
  · have back : publicSourceGone pre slot + (k - publicSourceGone pre slot) = k := by omega
    rw [List.getElem?_append_right (Nat.le_of_not_lt early), publicSourceDropsAt_append] at at_
    change (publicSourceDropsAt first slot ++ publicSourceDropsAt later slot)[k - publicSourceGone pre slot]? =
      some drop at at_
    by_cases atFirst : k - publicSourceGone pre slot < publicSourceGone first slot
    · rw [List.getElem?_append_left atFirst] at at_
      obtain ⟨pos, occ⟩ := sized.occs at_
      rw [before.left.1, publicSourceOccAt_afterDrops, back] at occ
      exact ⟨pos.trans back, occ⟩
    · have tail : publicSourceGone first slot + (k - publicSourceGone pre slot - (publicSourceDropsAt first slot).length) =
        k - publicSourceGone pre slot := by
        change publicSourceGone first slot + (k - publicSourceGone pre slot - publicSourceGone first slot) = _
        omega
      rw [List.getElem?_append_right (Nat.le_of_not_lt atFirst)] at at_
      obtain ⟨pos, occ⟩ := after.occs at_
      rw [publicSourceGone_append, Nat.add_assoc, tail, back] at pos
      rw [sized.left.1, publicSourceOccAt_afterDrops, tail, before.left.1, publicSourceOccAt_afterDrops, back] at occ
      exact ⟨pos, occ⟩

/-- A source's report position identifies exactly one prior acceptance
ordinal. The same actual ordinal cannot name two rows or ranks in this drain. -/
theorem PublicSourceSynced.drop_source_ordinal
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.OnRows udp c₀ facts₀ n ss)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k : Nat} {drop : PublicSourceDrop} {occ : PublicSourceOccurrence}
    (at_ : (publicSourceDropsAt (pre ++ post) slot)[k]? = some drop) (source : drop.occ = some occ) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (e : PublicSourceEntry),
      ledger[id]? = some entry ∧ entry.sourceEntry = some e ∧ e.occ = occ ∧ e.slot = slot ∧ e.pos = k ∧
      (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (e' : PublicSourceEntry), ledger[j]? = some other →
        other.sourceEntry = some e' → e'.slot = slot → e'.pos = k → id = j) ∧
      ∀ (otherSlot : Usize) (otherRank : Nat) (otherDrop : PublicSourceDrop),
        (publicSourceDropsAt (pre ++ post) otherSlot)[otherRank]? = some otherDrop →
        e.slot = otherDrop.slot → e.pos = otherDrop.pos → otherSlot = slot ∧ otherRank = k := by
  obtain ⟨_, _, original⟩ := synced.drop_original_position at_
  obtain ⟨e, inHistory, sameSlot, sameRank, sameOcc⟩ := publicSourceOccAt_some (original.symm.trans source)
  obtain ⟨_, _, _, state⟩ := initial
  obtain ⟨id, entry, read, matched, unique⟩ := aligned.queued_source_id state.body.ordered inHistory
  refine ⟨id, entry, e, read, matched, sameOcc, sameSlot, sameRank, ?_, ?_⟩
  · exact fun j other e' read' owner i rank => unique j other e' read' owner (i.trans sameSlot.symm) (rank.trans sameRank.symm)
  · intro otherSlot otherRank otherDrop read' sameRow otherPos
    obtain ⟨where_, rank, _⟩ := synced.drop_original_position read'
    exact ⟨where_.symm.trans (sameRow.symm.trans sameSlot), rank.symm.trans (otherPos.symm.trans sameRank)⟩

#print axioms PublicUdpOrdinalAlignment.source_after_slow_sync
#print axioms PublicSourceSynced.source_ordinal_fate
#print axioms PublicSourceSynced.first_source_ordinal_report
#print axioms PublicSourceSynced.drop_source_ordinal

end StackGlue.Poll

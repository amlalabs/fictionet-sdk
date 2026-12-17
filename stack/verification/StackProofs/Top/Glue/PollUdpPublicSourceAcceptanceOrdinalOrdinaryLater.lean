import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressRetried

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.waitOrdinary (entry : PublicUdpOrdinalEntry) (hop : U64) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map fun
      | .ordinary i pos packet => .ordinary i pos (udpPacketWaiting packet hop)
      | other => other }

private theorem waits_ordinary_entry {entry : PublicUdpOrdinalEntry} {i : Usize} {packet : Udp.Host.PendingSend}
    (read : entry.ordinaryEntry = some (i, packet)) (hop : U64) :
    (entry.waitOrdinary hop).ordinaryEntry = some (i, udpPacketWaiting packet hop) ∧
    entry.sourceEntry = none ∧ (entry.waitOrdinary hop).sourceEntry = none := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => cases read
    | some position =>
      cases position with
      | source | bootstrap => cases read
      | ordinary slot pos p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (Option.some.inj read)
        exact ⟨rfl, rfl, rfl⟩

theorem PublicUdpOrdinalAlignment.ordinary_head_waits
    {ledger : List PublicUdpOrdinalEntry} {history after : PublicSourceHistory}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {packet : Udp.Host.PendingSend} (hop : U64)
    (split : tagged = earlier ++ (slot, packet) :: later) (first : pendingAtRow slot earlier = [])
    (sources : after.entries = history.entries.map (·.settled))
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      (∀ (j : Nat) (prior : PublicUdpOrdinalEntry), j < id → ledger[j]? = some prior → prior.ordinaryAt slot = none) ∧
      PublicUdpOrdinalAlignment next after (earlier ++ (slot, udpPacketWaiting packet hop) :: later) ∧
      next[id]? = some (entry.waitOrdinary hop) ∧ next.length = ledger.length ∧
      (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)) := by
  obtain ⟨before, entry, rest, sameList, pre, selected, post⟩ := publicUdpOrdinaryLedger_split (aligned.ordinary.trans split)
  have baseAt : ledger[before.length]? = some entry := by
    rw [sameList, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have beforeNone : before.filterMap (PublicUdpOrdinalEntry.ordinaryAt slot) = [] := by
    rw [← pre, pendingAtRow, List.filterMap_filterMap] at first
    exact first
  have ⟨phase, _, length, get⟩ := aligned.source_frame PublicSourceEntry.settled
    (fun e => ⟨e.settled_occ, e.settled_pos⟩) sources owed sends
  obtain ⟨waiting, oldSource, waitingSource⟩ := waits_ordinary_entry selected hop
  let settle := PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled
  let next := (ledger.map settle).set before.length (entry.waitOrdinary hop)
  have phaseSplit : ledger.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled) =
      before.map settle ++ settle entry :: rest.map settle := by rw [sameList, List.map_append, List.map_cons]
  have nextSplit : next = before.map settle ++ entry.waitOrdinary hop :: rest.map settle := by
    unfold next
    rw [show ledger.map settle = _ from phaseSplit, List.set_append_right _ _ (by rw [List.length_map]),
      List.length_map, Nat.sub_self]
    rfl
  have oldSource' : (settle entry).sourceEntry = none := by simp [settle, oldSource]
  refine ⟨before.length, entry, next, baseAt, by simp [PublicUdpOrdinalEntry.ordinaryAt, selected], ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j prior inside read
    rw [sameList, List.getElem?_append_left inside] at read
    exact List.forall_none_of_filterMap_eq_nil beforeNone prior (List.mem_iff_getElem?.mpr ⟨j, read⟩)
  · rw [nextSplit, List.filterMap_append, List.filterMap_cons, waitingSource]
    rw [← phase.sources, phaseSplit, List.filterMap_append, List.filterMap_cons, oldSource']
  · rw [nextSplit, List.filterMap_append, List.filterMap_cons, waiting]
    simp only [settle, List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource_ordinary, pre, post]
  · rw [nextSplit, List.filterMap_append, List.filterMap_cons, ← phase.owed, phaseSplit, List.filterMap_append, List.filterMap_cons]
    rfl
  · rw [nextSplit, List.map_append, List.map_cons, ← phase.sends, phaseSplit, List.map_append, List.map_cons]
    rfl
  · exact List.getElem?_set_self (by simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp baseAt).1)
  · exact List.length_set.trans length
  · exact fun j differs => (List.getElem?_set_ne differs.symm).trans (get j)


variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The actual prepare, IPv6 lookup mark and deferral keep the packet at the
original ordinal while updating its model resolution to the actual hop. -/
theorem publicSource_prepare_wait_ordinary_keeps_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (calls : UdpRetryCalls mem now before ready after unit (.later (some hop)))
    (ordinary : publicSourceAt history.entries ready.chosen 0 = false)
    (v6 : ∃ address, unit.requested.destination = .V6 address) :
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ ready q tagged earlier later packet src addrs sent unit ∧
      UdpHeadDeferred mem ready after (some hop) ∧ after.send_error = none ∧
      let nextHistory := history.ordinaryRetried c₀ q now ready.chosen packet src sent unit (.later (some hop))
      let nextTagged := earlier ++ (ready.chosen, udpPacketWaiting packet hop) :: later
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model
        (udpRunWaiting q nextTagged) nextTagged nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧ entry.ordinaryAt ready.chosen = some packet ∧
        (∀ (j : Nat) (prior : PublicUdpOrdinalEntry), j < id → ledger[j]? = some prior → prior.ordinaryAt ready.chosen = none) ∧
        PublicUdpOrdinalAlignment next nextHistory nextTagged ∧
        next[id]? = some (entry.waitOrdinary hop) ∧ next.length = ledger.length ∧
        (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)) := by
  obtain ⟨noReport, ⟨_, prepared⟩, inside, free, _, _, state⟩ :=
    initial.prepare_front (udpRowsOkOfLawful storage.rows) calls.prepared
  have front : publicSourceAt (history.entries.map (·.settled)) ready.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨earlier, packet, later, src, addrs, sent, chosen, _, destination⟩ :=
    state.ordinary_selected prepared.ready front
  obtain ⟨address, v6Dest⟩ := v6
  cases calls with
  | @later marked _ _ record defer =>
    obtain ⟨⟨_, write⟩, waiting⟩ := state.waits_ordinary storage free inside ordinary chosen
      (by rw [destination, v6Dest]; rfl) record
    have sameChosen : marked.chosen = ready.chosen := by rw [write.fields]
    have read := write.written
    rw [← sameChosen] at read
    obtain ⟨put, error, next⟩ := waiting.deferred storage (by rw [sameChosen]; exact inside) read defer
    have told := next.told_deferred now
    rw [List.append_assoc] at told
    refine ⟨earlier, packet, later, src, addrs, sent, chosen, .after_waiting write put,
      (error.trans (by rw [write.fields])).trans free, ?_, ?_⟩
    · simpa only [PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, udpRetriedEvents, udpRetriedItems,
        publicSourceRetried, PublicUdpLog.model_append, (publicLayerLog_model _).1, Option.toList, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append] using told
    · exact aligned.ordinary_head_waits hop chosen.split chosen.first rfl noReport.symm
        (by simp [PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog, udpRetriedItems]; rfl)


/-- A plain native ordinary deferral changes no packet, ordinal or FIFO rank. -/
theorem publicSource_prepare_defer_ordinary_keeps_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (calls : UdpRetryCalls mem now before ready after unit (.later none))
    (ordinary : publicSourceAt history.entries ready.chosen 0 = false) :
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ ready q tagged earlier later packet src addrs sent unit ∧
      UdpHeadDeferred mem ready after none ∧ after.send_error = none ∧
      let nextHistory := history.ordinaryRetried c₀ q now ready.chosen packet src sent unit (.later none)
      let next := ledger.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model q tagged
        nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      PublicUdpOrdinalAlignment next nextHistory tagged ∧ next.length = ledger.length ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧
        entry.ordinaryAt ready.chosen = some packet ∧
        (∀ (j : Nat) (prior : PublicUdpOrdinalEntry), j < id → ledger[j]? = some prior → prior.ordinaryAt ready.chosen = none) ∧
        next[id]? = some (entry.mapSource PublicSourceEntry.settled) ∧
        (entry.mapSource PublicSourceEntry.settled).ordinaryAt ready.chosen = some packet := by
  obtain ⟨noReport, ⟨_, prepared⟩, inside, free, _, _, state⟩ :=
    initial.prepare_front (udpRowsOkOfLawful storage.rows) calls.prepared
  have front : publicSourceAt (history.entries.map (·.settled)) ready.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨earlier, packet, later, src, addrs, sent, chosen, _, _⟩ :=
    state.ordinary_selected prepared.ready front
  obtain ⟨_, _, _, _, _, read, _⟩ := chosen.entry
  have first : (pendingAtRow ready.chosen tagged).head? = some packet := by
    rw [chosen.split, pendingAtRow, List.filterMap_append]
    have empty : earlier.filterMap (fun entry => if entry.1 = ready.chosen then some entry.2 else none) = [] := chosen.first
    rw [empty, List.nil_append]
    simp
  obtain ⟨id, entry, atId, selected, noEarlier⟩ := aligned.ordinary_head_id first
  let nextHistory := history.ordinaryRetried c₀ q now ready.chosen packet src sent unit (.later none)
  have ⟨nextAlignment, _, length, get⟩ := aligned.source_frame (after := nextHistory) PublicSourceEntry.settled
    (fun item => ⟨item.settled_occ, item.settled_pos⟩) rfl noReport.symm
      (by simp [nextHistory, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog, udpRetriedItems]; rfl)
  cases calls with
  | @later marked _ _ record defer =>
    obtain rfl := Library.ok_inj record
    obtain ⟨put, error, next⟩ := state.deferred storage inside read defer
    have told := next.told_deferred now
    refine ⟨earlier, packet, later, src, addrs, sent, chosen, put, error.trans free, ?_,
      nextAlignment, length, id, entry, atId, selected, noEarlier, ?_, ?_⟩
    · simpa [nextHistory, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, udpRetriedEvents,
        udpRetriedItems, publicSourceRetried, (publicLayerLog_model _).1] using told
    · simp only [get, atId, Option.map_some]
    · simpa only [PublicUdpOrdinalEntry.ordinaryAt, PublicUdpOrdinalEntry.mapSource_ordinary] using selected

#print axioms PublicUdpOrdinalAlignment.ordinary_head_waits
#print axioms publicSource_prepare_wait_ordinary_keeps_ordinal
#print axioms publicSource_prepare_defer_ordinary_keeps_ordinal

end StackGlue.Poll

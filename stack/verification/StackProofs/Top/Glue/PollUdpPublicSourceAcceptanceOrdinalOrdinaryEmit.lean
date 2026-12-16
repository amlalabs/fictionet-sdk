import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinary
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicUdpOrdinaryLedger_split
    {ledger : List PublicUdpOrdinalEntry} {earlier later : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {packet : Udp.Host.PendingSend}
    (split : ledger.filterMap PublicUdpOrdinalEntry.ordinaryEntry = earlier ++ (slot, packet) :: later) :
    ∃ before entry after, ledger = before ++ entry :: after ∧
      before.filterMap PublicUdpOrdinalEntry.ordinaryEntry = earlier ∧
      entry.ordinaryEntry = some (slot, packet) ∧ after.filterMap PublicUdpOrdinalEntry.ordinaryEntry = later := by
  induction ledger generalizing earlier with
  | nil => simp at split
  | cons entry tail ih =>
    cases h : entry.ordinaryEntry with
    | none =>
      obtain ⟨before, picked, after, sameLedger, pre, pickedOrdinary, post⟩ := ih (by simpa [h] using split)
      exact ⟨entry :: before, picked, after, congrArg (entry :: ·) sameLedger, by simpa [h] using pre,
        pickedOrdinary, post⟩
    | some ordinary =>
      cases earlier with
      | nil =>
        have parts : ordinary = (slot, packet) ∧ tail.filterMap PublicUdpOrdinalEntry.ordinaryEntry = later := by
          simpa [h] using split
        exact ⟨[], entry, tail, rfl, rfl, h.trans (congrArg some parts.1), parts.2⟩
      | cons first prior =>
        have parts : ordinary = first ∧
            tail.filterMap PublicUdpOrdinalEntry.ordinaryEntry = prior ++ (slot, packet) :: later := by
          simpa [h] using split
        obtain ⟨before, picked, after, sameLedger, pre, pickedOrdinary, post⟩ := ih parts.2
        exact ⟨entry :: before, picked, after, congrArg (entry :: ·) sameLedger, by simp [h, parts.1, pre],
          pickedOrdinary, post⟩

private theorem ordinary_after_source_shift (slot : Usize) (entry : PublicUdpOrdinalEntry) :
    (entry.sourceHeadLeft slot).ordinaryEntry = entry.ordinaryEntry := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => rfl
    | some packet =>
      cases packet with
      | ordinary | bootstrap => rfl
      | source tracked =>
        unfold PublicUdpOrdinalEntry.sourceHeadLeft PublicUdpOrdinalEntry.ordinaryEntry
        simp only [Option.bind_some, Option.bind_map, Function.comp_def, PublicUdpOrdinalPosition.ordinaryEntry,
          Option.bind_fun_none]

private theorem ordinary_after_source_shift_list (slot : Usize) (ledger : List PublicUdpOrdinalEntry) :
    (ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)).filterMap PublicUdpOrdinalEntry.ordinaryEntry =
      ledger.filterMap PublicUdpOrdinalEntry.ordinaryEntry := by
  simp only [List.filterMap_map, Function.comp_def, ordinary_after_source_shift]

/-- Remove the exact chosen ordinary FIFO member from the ledger without
renumbering the above or below members. The native source FIFO positions
move with the one physical head that left. -/
theorem PublicUdpOrdinalAlignment.ordinary_head_left
    {ledger : List PublicUdpOrdinalEntry} {history after : PublicSourceHistory}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {packet : Udp.Host.PendingSend}
    (split : tagged = earlier ++ (slot, packet) :: later) (first : pendingAtRow slot earlier = [])
    (sources : after.entries = publicSourceLeft (history.entries.map (·.settled)) slot)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      (∀ (j : Nat) (before : PublicUdpOrdinalEntry), j < id → ledger[j]? = some before → before.ordinaryAt slot = none) ∧
      PublicUdpOrdinalAlignment next after (earlier ++ later) ∧
      next[id]? = some { entry with queued := none } ∧ next.length = ledger.length ∧
      (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)) := by
  obtain ⟨before, entry, rest, splitLedger, pre, pick, post⟩ := publicUdpOrdinaryLedger_split (aligned.ordinary.trans split)
  have baseAt : ledger[before.length]? = some entry := by
    rw [splitLedger, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have picked : entry.ordinaryAt slot = some packet := by simp [PublicUdpOrdinalEntry.ordinaryAt, pick]
  have beforeNone : before.filterMap (PublicUdpOrdinalEntry.ordinaryAt slot) = [] := by
    rw [← pre, pendingAtRow, List.filterMap_filterMap] at first
    exact first
  have ⟨baseline, length, get⟩ := aligned.source_head_left slot sources owed sends
  let shifted := ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)
  let retired := { entry with queued := none }
  let next := shifted.set before.length retired
  have splitShifted : shifted =
      before.map (PublicUdpOrdinalEntry.sourceHeadLeft slot) ++
        entry.sourceHeadLeft slot :: rest.map (PublicUdpOrdinalEntry.sourceHeadLeft slot) := by
    dsimp only [shifted]
    rw [splitLedger, List.map_append, List.map_cons]
  have splitNext : next =
      before.map (PublicUdpOrdinalEntry.sourceHeadLeft slot) ++ retired :: rest.map (PublicUdpOrdinalEntry.sourceHeadLeft slot) := by
    unfold next
    rw [splitShifted, List.set_append_right _ _ (by rw [List.length_map]), List.length_map, Nat.sub_self]
    rfl
  dsimp only [shifted] at splitShifted
  have pickShifted : (entry.sourceHeadLeft slot).ordinaryEntry = some (slot, packet) :=
    (ordinary_after_source_shift slot entry).trans pick
  have notSource : (entry.sourceHeadLeft slot).sourceEntry = none := by
    cases h : (entry.sourceHeadLeft slot).queued with
    | none => simp [PublicUdpOrdinalEntry.ordinaryEntry, h] at pickShifted
    | some position =>
      cases position with
      | source | bootstrap => simp [PublicUdpOrdinalEntry.ordinaryEntry, PublicUdpOrdinalPosition.ordinaryEntry, h] at pickShifted
      | ordinary => simp [PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalPosition.sourceEntry, h]
  refine ⟨before.length, entry, next, baseAt, picked, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j previous inside read
    rw [splitLedger, List.getElem?_append_left inside] at read
    exact List.forall_none_of_filterMap_eq_nil beforeNone previous (List.mem_iff_getElem?.mpr ⟨j, read⟩)
  · rw [splitNext, List.filterMap_append, List.filterMap_cons]
    rw [← baseline.sources, splitShifted, List.filterMap_append, List.filterMap_cons, notSource]
    rfl
  · rw [splitNext, List.filterMap_append, List.filterMap_cons]
    simp only [retired, PublicUdpOrdinalEntry.ordinaryEntry, Option.bind_none,
      ordinary_after_source_shift_list, pre, post]
  · rw [splitNext, List.filterMap_append, List.filterMap_cons]
    rw [← baseline.owed, splitShifted, List.filterMap_append, List.filterMap_cons]
    rfl
  · rw [splitNext, List.map_append, List.map_cons, ← baseline.sends, splitShifted, List.map_append, List.map_cons]
    rfl
  · have inside := (List.getElem?_eq_some_iff.mp baseAt).1
    exact List.getElem?_set_self (by simpa only [shifted, List.length_map] using inside)
  · exact List.length_set.trans length
  · intro j differs
    exact (List.getElem?_set_ne differs.symm).trans (get j)


variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The same native ordinary emission removes the exact selected acceptance
from the ledger and the tagged run together. -/
theorem publicSource_emit_ordinary_retires_ordinal {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {u u' : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
    {sent : Udp.Host.IpSend} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out wire : Slice U8}
    {ledger : List PublicUdpOrdinalEntry}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (noReport : history.refusal = none)
    (st : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model q tagged
      (history.entries.map (·.settled)) history.lookups none)
    (ordinary : publicSourceAt history.entries u.chosen 0 = false) (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later packet src addrs sent unit)
    (size : out.length = unit.len.val) (run : udpEmit mem u now out = ok (u', wire)) :
    let after := history.next [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent]
      (publicLayerLog [.down (.unit unit.requested wire.val)])
      (publicSourceLeft (history.entries.map (·.settled)) u.chosen) none history.lookups
    UdpHeadEmitted mem u u' (udpDatagramOf packet) addrs wire ∧
    downRel (.unit unit.requested wire.val) (.send sent) ∧
    PublicSourceState mem c₀ facts₀ n u' after.ordinary after.log.model
      (udpRunSent q (earlier ++ later)) (earlier ++ later) after.entries after.lookups after.refusal ∧
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.ordinaryAt u.chosen = some packet ∧
      (∀ (j : Nat) (before : PublicUdpOrdinalEntry), j < id → ledger[j]? = some before → before.ordinaryAt u.chosen = none) ∧
      PublicUdpOrdinalAlignment next after (earlier ++ later) ∧
      next[id]? = some { entry with queued := none } ∧ next.length = ledger.length ∧
      (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft u.chosen)) := by
  obtain ⟨emitted, down, state⟩ := st.emit_ordinary storage sendFacts ordinary ready selected size run
  refine ⟨emitted, down, ?_, aligned.ordinary_head_left selected.split selected.first rfl noReport.symm ?_⟩
  · simpa only [PublicSourceHistory.next, PublicUdpLog.model_append, (publicLayerLog_model _).1, List.map_cons,
      List.map_nil] using state
  · simp [PublicSourceHistory.next, publicLayerLog]; rfl


/-- Read the selected ordinary ordinal from the original aligned tagged run,
through both the literal prepare and the literal emission. -/
theorem publicSource_prepare_emit_ordinary_retires_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now emittedAt : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {out wire : Slice U8}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (prepare : udpPrepare mem before now = ok (some unit, ready))
    (ordinary : publicSourceAt history.entries ready.chosen 0 = false)
    (size : out.length = unit.len.val) (emit : udpEmit mem ready emittedAt out = ok (after, wire)) :
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ ready q tagged earlier later packet src addrs sent unit ∧
      packet.request.dfMode = Udp.Host.udpDfMode unit.requested.df_mode ∧
      packet.request.destination = toAddress unit.requested.destination ∧
      let nextHistory := history.next [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent]
        (publicLayerLog [.down (.unit unit.requested wire.val)])
        (publicSourceLeft (history.entries.map (·.settled)) ready.chosen) none history.lookups
      UdpHeadEmitted mem ready after (udpDatagramOf packet) addrs wire ∧
      downRel (.unit unit.requested wire.val) (.send sent) ∧
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model
        (udpRunSent q (earlier ++ later)) (earlier ++ later) nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧ entry.ordinaryAt ready.chosen = some packet ∧
        (∀ (j : Nat) (prior : PublicUdpOrdinalEntry), j < id → ledger[j]? = some prior → prior.ordinaryAt ready.chosen = none) ∧
        PublicUdpOrdinalAlignment next nextHistory (earlier ++ later) ∧
        next[id]? = some { entry with queued := none } ∧ next.length = ledger.length ∧
        (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft ready.chosen)) := by
  obtain ⟨noReport, ⟨_, prepared⟩, _, _, _, _, state⟩ := initial.prepare_front (udpRowsOkOfLawful storage.rows) prepare
  have front : publicSourceAt (history.entries.map (·.settled)) ready.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨earlier, packet, later, src, addrs, sent, chosen, df, destination⟩ :=
    state.ordinary_selected prepared.ready front
  exact ⟨earlier, packet, later, src, addrs, sent, chosen, df, destination,
    publicSource_emit_ordinary_retires_ordinal storage sendFacts aligned noReport state ordinary prepared.ready chosen size emit⟩

#print axioms PublicUdpOrdinalAlignment.ordinary_head_left
#print axioms publicSource_emit_ordinary_retires_ordinal
#print axioms publicSource_prepare_emit_ordinary_retires_ordinal

end StackGlue.Poll

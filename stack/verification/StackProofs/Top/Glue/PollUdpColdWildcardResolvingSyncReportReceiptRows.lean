import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptState
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptQueued

/-! # The entries and lookups a sync keeps, at the rows it returned -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ReturnedRows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem coldWildcardOccAt_slot {tracked : List ColdWildcardTracked} {i : Usize} {k : Nat}
    {occ : ColdWildcardOccurrence} (at_ : coldWildcardOccAt tracked i k = some occ) : occ.slot = i := by
  obtain ⟨t, find, rfl⟩ := Option.map_eq_some_iff.mp at_
  have here := List.find?_some find
  simp only [decide_eq_true_eq] at here
  exact here.1

private theorem forall₂_getElem? {A B : Type} {rel : A → B → Prop} {l : List A} {l' : List B}
    (all_ : List.Forall₂ rel l l') {k : Nat} {a : A} (here : l[k]? = some a) : ∃ b, l'[k]? = some b ∧ rel a b := by
  induction all_ generalizing k with
  | nil => simp at here
  | cons one _ ih =>
    cases k with
    | zero => obtain rfl := Option.some.inj here; exact ⟨_, rfl, one⟩
    | succ k => exact ih (by simpa using here)

/-- A wildcard with no fewer entries ahead of it than left its row is in the
returned row, that many places nearer the front, over the same octets. -/
theorem UdpSyncedTable.kept_entry {mem : memory.Memory UM U P Rows Addr} {live : UdpLiveCfg}
    {drops : List ColdWildcardManyDrop} {u final : UdpState} {tracked : List ColdWildcardTracked}
    (table : UdpSyncedTable mem live drops u final) (queued : ColdWildcardRowsQueued mem u.rows tracked)
    {t : ColdWildcardTracked} (own : coldWildcardOccAt tracked t.occ.slot t.pos = some t.occ)
    {sock : Socket U P} (read : (uRowsRt mem).row u.rows t.occ.slot = ok (some sock))
    (stays : ¬ t.pos < coldWildcardGone drops t.occ.slot) :
    ∃ es met pay m check sock' es' met' m' check',
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      es[t.pos]? = some m ∧ ColdWildcardEntryMatch t.occ check pay.val m ∧
      (uRowsRt mem).row final.rows t.occ.slot = ok (some sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      es'[t.pos - coldWildcardGone drops t.occ.slot]? = some m' ∧
      QueueRechecked live.s4 live.s6 live.addrs m m' ∧ ColdWildcardEntryMatch t.occ check' pay.val m' := by
  obtain ⟨es, met, pay, view, owns⟩ := queued _ sock read
  obtain ⟨m, check, entry, source, match_⟩ := owns _ _ own
  obtain ⟨sock', left, es', met', read', split_, view', checked, _⟩ := table.row _ sock es met pay read view
  have place : left[t.pos - coldWildcardGone drops t.occ.slot]? = some m := by
    rw [split_, List.getElem?_append_right (by
      rw [List.length_map]; exact Nat.le_of_not_lt stays), List.length_map] at entry
    exact entry
  obtain ⟨m', place', rechecked⟩ := forall₂_getElem? checked place
  exact ⟨es, met, pay, m, check, sock', es', met', m', _, view, entry, match_, read', view', place', rechecked,
    (match_.recheck source rechecked).1⟩

/-- The three ways the lookup of a first wildcard goes. -/
theorem coldWildcardTokenOutcome_of_stages {mem : memory.Memory UM U P Rows Addr} {u final uPre : UdpState}
    {live : UdpLiveCfg} {n z4 z6 : Usize} {pre post : List ColdWildcardManyDrop}
    {tracked tracked₁ tracked₂ : List ColdWildcardTracked} {lookups lookups₁ : ColdWildcardLookups} {rows₂ : Rows}
    (queued : ColdWildcardRowsQueued mem u.rows tracked) (rowsWait : ColdWildcardRowsWait mem u.rows tracked lookups)
    (first : ColdWildcardFailedDrops mem u.rows tracked lookups pre uPre.rows tracked₁ lookups₁)
    (noneFailed : NoFailedLookupBelow mem uPre.rows n.val)
    (second : ColdWildcardDrops mem z4 z6 uPre.rows tracked₁ post rows₂ tracked₂)
    (unfit : ∀ d ∈ post, d.report = .Sent (.Refused .DoesNotFit))
    (table : UdpSyncedTable mem live (pre ++ post) u final)
    (waits : ∀ i sock sock', (uRowsRt mem).row u.rows i = ok (some sock) →
      (uRowsRt mem).row final.rows i = ok (some sock') →
      sock'.wait_v6 = if coldWildcardGone (pre ++ post) i = 0 then sock.wait_v6 else .None)
    {t : ColdWildcardTracked} (member : t ∈ tracked) (head : t.pos = 0)
    (own : coldWildcardOccAt tracked t.occ.slot 0 = some t.occ) (inside : t.occ.slot.val < n.val)
    {sock : Socket U P} (read : (uRowsRt mem).row u.rows t.occ.slot = ok (some sock))
    (some_ : lookups t.occ.slot ≠ .none) :
    ColdWildcardTokenOutcome mem u final pre post tracked lookups t.occ.slot := by
  have wait := rowsWait _ sock read (by rw [own]; simp)
  obtain ⟨es, met, pay, view, owns⟩ := queued _ sock read
  obtain ⟨sock', _, _, _, read', _⟩ := table.row _ sock es met pay read view
  have wait' := waits _ sock sock' read read'
  have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
    obtain ⟨_, _, entry, _⟩ := owns 0 _ own
    have len := view.len
    rw [empty] at len
    rw [List.length_eq_zero_iff.mp len.symm] at entry
    cases entry
  have count := coldWildcardGone_append pre post t.occ.slot
  cases was : lookups t.occ.slot with
  | none => exact (some_ was).elim
  | failed hop =>
    rw [was] at wait
    rcases first.row_drops t.occ.slot with ⟨_, same_⟩ | ⟨d, _, _, _, _, _, one, slot, _⟩
    · exact (noneFailed _ sock inside (same_.trans read) nonempty wait).elim
    · have occs := first.occs t.occ.slot
      have single : coldWildcardGone pre t.occ.slot = 1 := by unfold coldWildcardGone; rw [one]; rfl
      rw [one, single] at occs
      have mine : d.occ = some t.occ := (List.cons.inj occs).1.trans own
      have here : d ∈ pre := List.mem_of_mem_filter (by
        rw [← coldWildcardDropsAt, one]; exact List.mem_singleton.mpr rfl)
      refine .failed was member rfl head read wait one mine
        (List.mem_filterMap.mpr ⟨d, here, by rw [mine, slot, was]⟩) read' ?_ ?_
      · rw [wait', ite_eq_right (by omega)]
      · unfold ColdWildcardLookups.left; rw [ite_eq_right (by omega)]
  | resolving hop =>
    rw [was] at wait
    have early : coldWildcardDropsAt pre t.occ.slot = [] := by
      rcases first.row_drops t.occ.slot with ⟨none_, _⟩ | ⟨_, old, _, _, _, _, _, _, readOld, _, failed, _⟩
      · exact none_
      · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans readOld))
        rw [failed] at wait; cases wait
    have zero : coldWildcardGone pre t.occ.slot = 0 := by unfold coldWildcardGone; rw [early]; rfl
    cases dropped : coldWildcardDropsAt post t.occ.slot with
    | nil =>
      have none_ : coldWildcardGone (pre ++ post) t.occ.slot = 0 := by
        rw [count, zero]; unfold coldWildcardGone; rw [dropped]; rfl
      refine .kept was member rfl head read wait (List.length_eq_zero_iff.mp none_) read' ?_ ?_
      · rw [wait', ite_eq_left none_]; exact wait
      · unfold ColdWildcardLookups.left; rw [ite_eq_left none_]; exact was
    | cons d rest =>
      have some' : coldWildcardGone (pre ++ post) t.occ.slot ≠ 0 := by
        rw [count, zero]; unfold coldWildcardGone; rw [dropped]; simp
      have occs := second.occs t.occ.slot
      rw [dropped, first.left_eq.1, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons,
        coldWildcardOccAt_afterDrops, zero] at occs
      refine .unfit was member rfl head read wait early dropped ((List.cons.inj occs).1.trans own)
        (unfit d (List.mem_of_mem_filter (by rw [← coldWildcardDropsAt, dropped]; exact List.mem_cons_self))) ?_ read' ?_ ?_
      · intro e he
        obtain ⟨d', hd', eq⟩ := List.mem_filterMap.mp he
        cases wild : d'.occ with
        | none => rw [wild] at eq; cases eq
        | some occ =>
          obtain ⟨hop', lost⟩ := (first.reports d' hd').2 occ wild
          rw [wild, lost] at eq
          obtain rfl := Option.some.inj eq
          refine ⟨occ, hop', rfl, fun slot => ?_⟩
          have mine : d' ∈ coldWildcardDropsAt pre d'.slot := List.mem_filter.mpr ⟨hd', by simp⟩
          have owner : ∃ k, coldWildcardOccAt tracked d'.slot k = some occ := by
            have : d'.occ ∈ (coldWildcardDropsAt pre d'.slot).map (·.occ) := List.mem_map_of_mem mine
            rw [first.occs, wild] at this
            obtain ⟨k, _, eq⟩ := List.mem_map.mp this
            exact ⟨k, eq⟩
          obtain ⟨_, owner⟩ := owner
          rw [← coldWildcardOccAt_slot owner, slot, early] at mine
          cases mine
      · rw [wait', ite_eq_right some']
      · unfold ColdWildcardLookups.left; rw [ite_eq_right some']

end ReturnedRows

#print axioms UdpSyncedTable.kept_entry
#print axioms coldWildcardTokenOutcome_of_stages

end StackGlue.Poll

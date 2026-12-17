import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceContinuation

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec
open fictionet_interface_datagrams (IpSend SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private def settleEntry (e : ColdWildcardLedgerEntry) : ColdWildcardLedgerEntry :=
  match e.disposition with
  | .queued pos (.prepared _) => { e with disposition := .queued pos .syncedHeld }
  | _ => e

private def preparedAtHead (ledger : List ColdWildcardLedgerEntry) : Prop :=
  ∀ e ∈ ledger, ∀ (pos : Nat) (source : addresses.Address),
    e.disposition = .queued pos (.prepared source) → pos = 0

private theorem settle_suffix {history : List ColdWildcardOccurrenceAction}
    {earlier : List ColdWildcardLedgerEntry} (remaining : List ColdWildcardLedgerEntry)
    (headed : preparedAtHead remaining) (past : ColdWildcardOccurrenceRun history (earlier ++ remaining)) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (earlier ++ remaining.map settleEntry) := by
  induction remaining generalizing earlier history with
  | nil => exact ⟨[], rfl, rfl, by simpa using past⟩
  | cons entry rest ih =>
      have step : ∃ ms, ms.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
          ms.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
          ColdWildcardOccurrenceRun (history ++ ms) ((earlier ++ [settleEntry entry]) ++ rest) := by
        by_cases ready : ∃ source, entry.disposition = .queued 0 (.prepared source)
        · obtain ⟨source, ready⟩ := ready
          have identity : (earlier ++ entry :: rest)[earlier.length]? =
              some ⟨entry.occurrence, .queued 0 (.prepared source)⟩ := by
            rw [List.getElem?_append_right (by simp)]
            cases entry
            simp_all
          have write : (earlier ++ entry :: rest).set earlier.length
                ⟨entry.occurrence, .queued 0 .syncedHeld⟩ = (earlier ++ [settleEntry entry]) ++ rest := by
            rw [List.set_append_right _ _ (by simp)]
            simp [settleEntry, ready, List.append_assoc]
          exact ⟨[.move earlier.length none false], rfl, rfl, write ▸ .step past (.move identity (.settle source))⟩
        · have unchanged : settleEntry entry = entry := by
            cases h : entry.disposition with
            | queued pos phase =>
                cases phase with
                | prepared source =>
                    have zero := headed entry List.mem_cons_self pos source h
                    exact (ready ⟨source, zero ▸ h⟩).elim
                | _ => simp [settleEntry, h]
            | _ => simp [settleEntry, h]
          exact ⟨[], rfl, rfl, by simpa [unchanged, List.append_assoc] using past⟩
      obtain ⟨ms, erased, openOnly, next⟩ := step
      obtain ⟨more, silent, nonterminal, final⟩ := ih
        (fun e he => headed e (List.mem_cons_of_mem _ he)) next
      exact ⟨ms ++ more, by simp [erased, silent], by simp [openOnly, nonterminal],
        by simpa [List.append_assoc] using final⟩

private theorem settle_alignment {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed) :
    ColdWildcardLedgerAlignment (ledger.map settleEntry) (tracked.map (·.settled)) owed := by
  constructor
  · rw [← aligned.queue]
    clear aligned
    have one (e : ColdWildcardLedgerEntry) :
        (settleEntry e).tracked = e.tracked.map (·.settled) := by
      cases hd : e.disposition with
      | queued _ phase => cases phase <;> simp [hd, settleEntry, ColdWildcardLedgerEntry.tracked, ColdWildcardTracked.settled]
      | _ => simp [hd, settleEntry, ColdWildcardLedgerEntry.tracked]
    induction ledger with
    | nil => rfl
    | cons entry tail ih =>
        simp only [List.map_cons, List.filterMap_cons, one]
        rw [ih]
        cases entry.tracked <;> rfl
  · rw [← aligned.report]
    clear aligned
    have one (e : ColdWildcardLedgerEntry) : (settleEntry e).owed = e.owed := by
      cases hd : e.disposition with
      | queued _ phase => cases phase <;> simp [hd, settleEntry, ColdWildcardLedgerEntry.owed]
      | _ => simp [hd, settleEntry, ColdWildcardLedgerEntry.owed]
    induction ledger with
    | nil => rfl
    | cons entry tail ih => simp only [List.map_cons, List.filterMap_cons, one, ih]

private theorem select_entry {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} (next : ColdWildcardPhase)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, pos, phase⟩ :: newer) none) :
    ∃ id : Nat, ledger[id]? = some ⟨occ, .queued pos phase⟩ ∧
      ColdWildcardLedgerAlignment (ledger.set id ⟨occ, .queued pos next⟩)
        (older ++ ⟨occ, pos, next⟩ :: newer) none := by
  obtain ⟨earlier, later, shape, left, read⟩ := aligned.selected_id
  have replace : ledger.set earlier.length ⟨occ, .queued pos next⟩ =
      earlier ++ ⟨occ, .queued pos next⟩ :: later := by
    rw [shape, List.set_append_right _ _ (by simp)]
    simp
  have right := aligned.queue
  rw [shape, List.filterMap_append, List.filterMap_cons, left] at right
  have tail : later.filterMap ColdWildcardLedgerEntry.tracked = newer := by
    change older ++ ⟨occ, pos, phase⟩ :: later.filterMap ColdWildcardLedgerEntry.tracked = _ at right
    exact (List.cons.inj (List.append_cancel_left right)).2
  refine ⟨earlier.length, read, ?_⟩
  constructor
  · rw [replace, List.filterMap_append, List.filterMap_cons, left, tail]
    rfl
  · have reports := aligned.report
    rw [shape, List.filterMap_append, List.filterMap_cons] at reports
    rw [replace, List.filterMap_append, List.filterMap_cons]
    exact reports

/-- Update the phase of the exact selected tracker entry at its structural
ledger index, keeping the same physical position and all other occurrences. -/
theorem ColdWildcardLedgerAlignment.replace_queued_phase
    {ledger : List ColdWildcardLedgerEntry} {older newer : List ColdWildcardTracked}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase} (next : ColdWildcardPhase)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, pos, phase⟩ :: newer) none) :
    ∃ id : Nat, ledger[id]? = some ⟨occ, .queued pos phase⟩ ∧
      ColdWildcardLedgerAlignment (ledger.set id ⟨occ, .queued pos next⟩)
        (older ++ ⟨occ, pos, next⟩ :: newer) none := select_entry next aligned

private theorem actual_prepared_head {mem : memory.Memory UM U P Rows Addr}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × SendRefusal)} {wcLog : List ColdWildcardEvent}
    (aligned : ColdWildcardLedgerAlignment ledger tracked refusal)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls tracked refusal wcLog) :
    preparedAtHead ledger := by
  intro entry present pos source phase
  have belongs : (⟨entry.occurrence, pos, .prepared source⟩ : ColdWildcardTracked) ∈ tracked := by
    rw [← aligned.queue]
    exact List.mem_filterMap.mpr ⟨entry, present, by simp [ColdWildcardLedgerEntry.tracked, phase]⟩
  obtain ⟨_, _, table⟩ := queued
  exact (table.body.queuedPhase _ belongs).1

theorem ColdWildcardOccurrenceRun.settle_at_native_heads
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    (selected : ∀ t ∈ tracked, ∀ source, t.phase = .prepared source → t.pos = 0) :
    ∃ moves next, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next (tracked.map (·.settled)) owed := by
  have headed : preparedAtHead ledger := by
    intro entry present pos source phase
    let t : ColdWildcardTracked := ⟨entry.occurrence, pos, .prepared source⟩
    have member : t ∈ tracked := by
      rw [← aligned.queue]
      exact List.mem_filterMap.mpr ⟨entry, present, by simp [t, ColdWildcardLedgerEntry.tracked, phase]⟩
    exact selected t member source rfl
  obtain ⟨moves, quiet, nonterminal, settled⟩ := settle_suffix (earlier := []) ledger headed (by simpa using past)
  exact ⟨moves, ledger.map settleEntry, quiet, nonterminal, by simpa using settled, settle_alignment aligned⟩

theorem ColdWildcardOccurrenceRun.settle_aligned
    {mem : memory.Memory UM U P Rows Addr}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls tracked owed
      (history.filterMap ColdWildcardOccurrenceAction.erase)) :
    ∃ moves next, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next (tracked.map (·.settled)) owed := by
  obtain ⟨moves, quiet, nonterminal, settled⟩ := settle_suffix (earlier := []) ledger
    (actual_prepared_head aligned queued) (by simpa using past)
  exact ⟨moves, ledger.map settleEntry, quiet, nonterminal, by simpa using settled, settle_alignment aligned⟩

/-- A literal `udpPrepare` selects a held wildcard at the native chosen
head. Any prior prepared phases settle without changing their occurrence
identities or FIFO positions. -/
theorem coldWildcardOccurrence_prepare_held_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {phase : ColdWildcardPhase} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    {now : U64} {unit : layer.Header (IpSend U32 Unit)}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, phase⟩ :: newer) owed)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, phase⟩ :: newer) owed (history.filterMap ColdWildcardOccurrenceAction.erase))
    (held : phase.queuedCheck = some .Held)
    (native : udpPrepare mem before now = ok (some unit, after)) (selected : after.chosen = occ.slot) :
    let source := coldWildcardResolvedAddr occ.family before.source4 before.source6
    (∃ picked, ColdWildcardPrepared mem n before picked after now occ unit) ∧
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ moves ++ [.move id (some (.prepareSelectSource occ source)) false]
       let tracked := older.map (·.settled) ++ ⟨occ, 0, .prepared source⟩ :: newer.map (·.settled)
       ColdWildcardOccurrenceRun trace next ∧ ColdWildcardLedgerAlignment next tracked none ∧
       ColdWildcardManyRel mem cfg facts n after ordinary pulls tracked none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  intro source
  obtain ⟨rfl, _, built, _, _, reached⟩ :=
    coldWildcardMany_prepare_selected_of_run storage queued held native selected
  obtain ⟨moves, silent, _, settled⟩ := settle_suffix (earlier := []) ledger
    (actual_prepared_head aligned queued) (by simpa using past)
  have settledRun : ColdWildcardOccurrenceRun (history ++ moves) (ledger.map settleEntry) := by
    simpa using settled
  let fixed := (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled.phase
  have translated : ColdWildcardLedgerAlignment (ledger.map settleEntry)
      (older.map (·.settled) ++ ⟨occ, 0, fixed⟩ :: newer.map (·.settled)) none := by
    simpa only [List.map_append, List.map_cons, ColdWildcardTracked.settled, fixed] using
      settle_alignment aligned
  have stillHeld : fixed.queuedCheck = some .Held := by
    cases phase <;> simp_all [fixed, ColdWildcardTracked.settled, ColdWildcardPhase.queuedCheck]
  obtain ⟨id, identity, newAlignment⟩ := select_entry (.prepared source) translated
  refine ⟨built, id, moves, _, silent, .step settledRun (.move identity (.selectHeld fixed source stillHeld)), newAlignment, ?_⟩
  simpa only [List.filterMap_append, silent, List.append_nil, List.filterMap_cons, List.filterMap_nil,
    ColdWildcardOccurrenceAction.erase] using reached

/-- An unchecked head stays unchecked at the UDP row even when native
`prepare` successfully resolves a source. Its preparation is still recorded
on the same structural identifier and every sibling is settled. -/
theorem coldWildcardOccurrence_prepare_unchecked_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    {now : U64} {unit : layer.Header (IpSend U32 Unit)}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .unchecked⟩ :: newer) owed)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .unchecked⟩ :: newer) owed (history.filterMap ColdWildcardOccurrenceAction.erase))
    (native : udpPrepare mem before now = ok (some unit, after)) (selected : after.chosen = occ.slot) :
    let source := coldWildcardResolvedAddr occ.family before.source4 before.source6
    coldWildcardFallbackOk occ.family before.source4 before.source6 = true ∧
    (∃ picked, ColdWildcardPrepared mem n before picked after now occ unit) ∧
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ moves ++ [.move id (some (.prepareSelectSource occ source)) false]
       let tracked := older.map (·.settled) ++ ⟨occ, 0, .unchecked⟩ :: newer.map (·.settled)
       ColdWildcardOccurrenceRun trace next ∧ ColdWildcardLedgerAlignment next tracked none ∧
       ColdWildcardManyRel mem cfg facts n after ordinary pulls tracked none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  intro source
  obtain ⟨rfl, _, fallback, built, _, _, reached⟩ :=
    coldWildcardMany_prepare_unchecked_of_run storage queued native selected
  obtain ⟨moves, silent, _, settled⟩ := settle_suffix (earlier := []) ledger
    (actual_prepared_head aligned queued) (by simpa using past)
  have settledRun : ColdWildcardOccurrenceRun (history ++ moves) (ledger.map settleEntry) := by
    simpa using settled
  have translated : ColdWildcardLedgerAlignment (ledger.map settleEntry)
      (older.map (·.settled) ++ ⟨occ, 0, .unchecked⟩ :: newer.map (·.settled)) none := by
    simpa only [List.map_append, List.map_cons, ColdWildcardTracked.settled] using settle_alignment aligned
  obtain ⟨id, identity, newAlignment⟩ := select_entry .unchecked translated
  refine ⟨fallback, built, id, moves, _, silent,
    .step settledRun (.move identity (.selectUnchecked source)), newAlignment, ?_⟩
  simpa only [List.filterMap_append, silent, List.append_nil, List.filterMap_cons, List.filterMap_nil,
    ColdWildcardOccurrenceAction.erase] using reached

/-- If IP or Link refuses this selected unchecked wildcard, the real
prepare and unsent calls move the same identifier from its queue to the
native owed error slot. The error is delivered only by a later pull. -/
theorem coldWildcardOccurrence_prepare_unchecked_unsent_aligned
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before prepared after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    {now later : U64} {reason : SendRefusal} {unit : layer.Header (IpSend U32 Unit)}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .unchecked⟩ :: newer) owed)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .unchecked⟩ :: newer) owed (history.filterMap ColdWildcardOccurrenceAction.erase))
    (native : udpPrepare mem before now = ok (some unit, prepared)) (selected : prepared.chosen = occ.slot)
    (unsent : udpUnsent mem prepared later reason = ok after) :
    let source := coldWildcardResolvedAddr occ.family before.source4 before.source6
    ColdWildcardUnsent mem prepared after occ reason ∧
    ∃ (id : Nat) (settlements shifts : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (settlements.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (shifts.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ settlements ++ [.move id (some (.prepareSelectSource occ source)) false] ++
          [.move id (some (.unsentRefusal occ reason)) false] ++ shifts
       let tracked := (older ++ newer).map fun t => t.settled.behindHead occ.slot
       ColdWildcardOccurrenceRun trace next ∧ ColdWildcardLedgerAlignment next tracked (some (occ, reason)) ∧
       ColdWildcardManyRel mem cfg facts n after ordinary pulls tracked (some (occ, reason))
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  intro source
  obtain ⟨rfl, _, refused, _, _, reached⟩ :=
    coldWildcardMany_prepare_unsent_of_run storage queued native selected unsent
  obtain ⟨settlements, quiet, _, settled⟩ := settle_suffix (earlier := []) ledger
    (actual_prepared_head aligned queued) (by simpa using past)
  let stable := ledger.map settleEntry
  have settledRun : ColdWildcardOccurrenceRun (history ++ settlements) stable := by simpa [stable] using settled
  have translated : ColdWildcardLedgerAlignment stable
      (older.map (·.settled) ++ ⟨occ, 0, .unchecked⟩ :: newer.map (·.settled)) none := by
    simpa only [stable, List.map_append, List.map_cons, ColdWildcardTracked.settled] using settle_alignment aligned
  obtain ⟨id, identity, removed⟩ :=
    translated.remove_selected (next := .owes reason) (newOwed := some (occ, reason)) rfl rfl
  have same : stable.set id ⟨occ, .queued 0 .unchecked⟩ = stable := by
    have bound := List.getElem?_eq_some_iff.mp identity
    obtain ⟨inside, read⟩ := bound
    rw [← read]
    exact List.set_getElem_self inside
  have staged : ColdWildcardOccurrenceRun
      (history ++ settlements ++ [.move id (some (.prepareSelectSource occ source)) false]) stable := by
    rw [← same]
    exact .step settledRun (.move identity (.selectUnchecked source))
  have owedRun : ColdWildcardOccurrenceRun
      (history ++ settlements ++ [.move id (some (.prepareSelectSource occ source)) false] ++
        [.move id (some (.unsentRefusal occ reason)) false]) (stable.set id ⟨occ, .owes reason⟩) :=
    .step staged (.move identity (.owed 0 .unchecked reason))
  let gone : Usize → Nat := fun i => if i = occ.slot then 1 else 0
  obtain ⟨shifts, silent, final⟩ := owedRun.reindex gone
  refine ⟨refused, id, settlements, shifts, _, quiet, silent, final, ?_, ?_⟩
  · simpa only [← List.map_append, List.map_map, Function.comp_def] using removed.behind_head occ.slot
  · simpa only [List.filterMap_append, quiet, silent, List.append_nil, List.filterMap_cons, List.filterMap_nil,
      ColdWildcardOccurrenceAction.erase, List.append_assoc, List.nil_append, List.cons_append, source] using reached

#print axioms coldWildcardOccurrence_prepare_held_aligned
#print axioms coldWildcardOccurrence_prepare_unchecked_unsent_aligned
#print axioms coldWildcardOccurrence_prepare_unchecked_aligned

end StackGlue.Poll

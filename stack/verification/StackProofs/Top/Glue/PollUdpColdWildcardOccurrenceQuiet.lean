import StackProofs.Top.Glue.PollUdpColdWildcardOccurrencePrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private def afterHead (cfg : Cfg) (slot : Usize) (entry : ColdWildcardLedgerEntry) : ColdWildcardLedgerEntry :=
  if entry.occurrence.slot = slot then
    match entry.disposition with
    | .queued pos _ => { entry with disposition := .queued (pos - 1) (entry.occurrence.recheckedPhase cfg) }
    | _ => entry
  else entry

private theorem apply_after_head (cfg : Cfg) (slot : Usize)
    {history : List ColdWildcardOccurrenceAction} {earlier : List ColdWildcardLedgerEntry}
    (remaining : List ColdWildcardLedgerEntry)
    (past : ColdWildcardOccurrenceRun history (earlier ++ remaining)) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (earlier ++ remaining.map (afterHead cfg slot)) := by
  induction remaining generalizing earlier history with
  | nil => exact ⟨[], rfl, rfl, by simpa using past⟩
  | cons entry rest ih =>
      let shifted := afterHead cfg slot entry
      have one : ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
          moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
          ColdWildcardOccurrenceRun (history ++ moves) ((earlier ++ [shifted]) ++ rest) := by
        by_cases same : entry.occurrence.slot = slot
        · cases h : entry.disposition with
          | queued pos phase =>
              have index : (earlier ++ entry :: rest)[earlier.length]? = some entry := by
                rw [List.getElem?_append_right (by simp)]
                simp
              have write : (earlier ++ entry :: rest).set earlier.length shifted =
                  (earlier ++ [shifted]) ++ rest := by
                rw [List.set_append_right _ _ (by simp)]
                simp [List.append_assoc]
              have shape : shifted = ⟨entry.occurrence, .queued (pos - 1) (entry.occurrence.recheckedPhase cfg)⟩ := by
                simp [shifted, afterHead, same, h]
              have step : ColdWildcardOccurrenceRun
                  (history ++ [.move earlier.length none false]) ((earlier ++ entry :: rest).set earlier.length shifted) := by
                rw [shape]
                have found : (earlier ++ entry :: rest)[earlier.length]? = some ⟨entry.occurrence, .queued pos phase⟩ := by
                  rw [index]
                  cases entry
                  simp_all
                exact .step past (.move found (.quietRecheck pos phase cfg))
              exact ⟨[.move earlier.length none false], rfl, rfl, write ▸ step⟩
          | _ => exact ⟨[], rfl, rfl, by simpa [shifted, afterHead, same, h, List.append_assoc] using past⟩
        · exact ⟨[], rfl, rfl, by simpa [shifted, afterHead, same, List.append_assoc] using past⟩
      obtain ⟨moves, quiet, openOnly, advanced⟩ := one
      obtain ⟨further, silent, nonterminal, final⟩ := ih advanced
      exact ⟨moves ++ further, by simp [quiet, silent], by simp [openOnly, nonterminal],
        by simpa [shifted, List.append_assoc] using final⟩

private theorem aligned_after_head (cfg : Cfg) (slot : Usize)
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    (aligned : ColdWildcardLedgerAlignment ledger tracked none) :
    ColdWildcardLedgerAlignment (ledger.map (afterHead cfg slot))
      (tracked.map (·.afterHead cfg slot)) none := by
  constructor
  · rw [← aligned.queue]
    clear aligned
    have one (e : ColdWildcardLedgerEntry) :
        (afterHead cfg slot e).tracked = e.tracked.map (·.afterHead cfg slot) := by
      by_cases slotEq : e.occurrence.slot = slot <;> cases h : e.disposition <;>
        simp [afterHead, ColdWildcardLedgerEntry.tracked, ColdWildcardTracked.afterHead, slotEq, h]
    induction ledger with
    | nil => rfl
    | cons entry tail ih =>
        simp only [List.map_cons, List.filterMap_cons, one]
        rw [ih]
        cases entry.tracked <;> rfl
  · rw [← aligned.report]
    clear aligned
    have one (e : ColdWildcardLedgerEntry) : (afterHead cfg slot e).owed = e.owed := by
      by_cases slotEq : e.occurrence.slot = slot <;> cases h : e.disposition <;>
        simp [afterHead, ColdWildcardLedgerEntry.owed, slotEq, h]
    induction ledger with
    | nil => rfl
    | cons entry tail ih => simp only [List.map_cons, List.filterMap_cons, one, ih]

private theorem continue_after_head (cfg : Cfg) (slot : Usize)
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked none) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (ledger.map (afterHead cfg slot)) ∧
      ColdWildcardLedgerAlignment (ledger.map (afterHead cfg slot)) (tracked.map (·.afterHead cfg slot)) none := by
  obtain ⟨moves, quiet, nonterminal, reached⟩ := apply_after_head cfg slot (earlier := []) ledger (by simpa using past)
  exact ⟨moves, quiet, nonterminal, by simpa using reached, aligned_after_head cfg slot aligned⟩

/-- Follow the real after-head check while retaining readback of every
already completed ledger entry at its original identifier. -/
theorem ColdWildcardOccurrenceRun.after_quiet_head (cfg : Cfg) (slot : Usize)
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked none) :
    ∃ moves next, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next (tracked.map (·.afterHead cfg slot)) none ∧
      (∀ (id : Nat) (entry : ColdWildcardLedgerEntry),
        ledger[id]? = some entry → entry.disposition.terminal = true → next[id]? = some entry) := by
  obtain ⟨moves, silent, noTerminal, reached, next⟩ := continue_after_head cfg slot past aligned
  refine ⟨moves, _, silent, noTerminal, reached, next, ?_⟩
  intro id entry read closed
  rw [List.getElem?_map, read]
  by_cases same : entry.occurrence.slot = slot
  · cases h : entry.disposition <;> simp_all [afterHead, ColdWildcardDisposition.terminal]
  · simp [afterHead, same]

end StackGlue.Poll

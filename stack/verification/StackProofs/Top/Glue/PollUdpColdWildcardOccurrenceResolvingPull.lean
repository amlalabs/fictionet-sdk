import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingPullQuiet

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "PullAt" => ColdWildcardPullAt UM U P Rows Addr
local notation "PullRead" => ColdWildcardPullRead UM U P Rows Addr

private theorem extend_answer {answer : layer.Pulled Ab} {source : ColdWildcardPullSource}
    {earlier later : List ColdWildcardOccurrenceAction} {ledger next : List ColdWildcardLedgerEntry}
    (read : ColdWildcardOccurrencePullAnswer answer source earlier ledger)
    (silent : later.filterMap ColdWildcardOccurrenceAction.terminalId = [])
    (keeps : ∀ (id : Nat) (entry : ColdWildcardLedgerEntry),
      ledger[id]? = some entry → entry.disposition.terminal = true → next[id]? = some entry) :
    ColdWildcardOccurrencePullAnswer answer source (earlier ++ later) next := by
  cases source with
  | silent | ordinary => simp_all [ColdWildcardOccurrencePullAnswer]
  | queued occ =>
      obtain ⟨id, one, exactAnswer, found⟩ := read
      exact ⟨id, by simp [one, silent], exactAnswer, keeps id _ found rfl⟩
  | unsent occ reason =>
      obtain ⟨id, one, exactAnswer, found⟩ := read
      exact ⟨id, by simp [one, silent], exactAnswer, keeps id _ found rfl⟩

private theorem record_owed_report
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {a : PullAt} {why : Nr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig} {wcLog : List ColdWildcardEvent}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.table.tracked a.table.refusal)
    (eventEq : a.table.wcLog = history.filterMap ColdWildcardOccurrenceAction.erase)
    (taken : ColdWildcardOwedTaken cfg facts n a.table.u a.table.l a.table.h a.table.q a.table.wcLog why
      (.Up (.IpResult (some a.table.u.send_error_at) (.Refused why))) a.table.refusal l h q wcLog) :
    ∃ moves next,
      moves.filterMap ColdWildcardOccurrenceAction.erase = (ColdWildcardPullSource.ofOwed a.table.refusal).logItems ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧ ColdWildcardLedgerAlignment next a.table.tracked none ∧
      wcLog = (history ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      ColdWildcardOccurrencePullAnswer (.Up (.IpResult (some a.table.u.send_error_at) (.Refused why)))
        (ColdWildcardPullSource.ofOwed a.table.refusal) moves next := by
  cases eq : a.table.refusal with
  | none =>
      rw [eq] at taken aligned
      cases taken
      exact ⟨[], ledger, rfl, by simpa using past, aligned, by simpa using eventEq, rfl⟩
  | some owed =>
      rw [eq] at taken aligned
      cases taken with
      | wildcard occ slot _ _ =>
          obtain ⟨id, read, finished⟩ := aligned.deliver_report
          let report : Ab := .IpResult (some occ.slot) (.Refused why)
          let move := ColdWildcardOccurrenceAction.move id (some (.drainUnsentRefusal occ why report)) true
          let next := ledger.set id ⟨occ, .refused why report⟩
          refine ⟨[move], next, rfl, .step past (.move read (.report why)), finished, ?_, ?_⟩
          · simpa [move, report, ColdWildcardOccurrenceAction.erase] using
              congrArg (· ++ [.drainUnsentRefusal occ why report]) eventEq
          · exact ⟨id, rfl, by rw [slot], List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1⟩

private theorem reindex_keeps_terminal (gone : Usize → Nat) {ledger : List ColdWildcardLedgerEntry}
    (id : Nat) (entry : ColdWildcardLedgerEntry) (read : ledger[id]? = some entry)
    (terminal : entry.disposition.terminal = true) : (ledger.map (·.reindex gone))[id]? = some entry := by
  rw [List.getElem?_map, read]
  cases h : entry.disposition <;> simp_all [ColdWildcardLedgerEntry.reindex, ColdWildcardDisposition.terminal]

/-- One read of the actual guarded native drain preserves the occurrence
ledger, including a refill of the just-consumed slot with another wildcard. -/
theorem ColdWildcardPullReadMove.occurrence_step_at_heads
    {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {a b : PullAt} {read : PullRead} {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry}
    (heads : ∀ t ∈ a.table.tracked, ∀ source, t.phase = .prepared source → t.pos = 0)
    (native : ColdWildcardPullReadMove mem cfg facts n a read b)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.table.tracked a.table.refusal)
    (eventEq : a.table.wcLog = history.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ moves next, moves.filterMap ColdWildcardOccurrenceAction.erase = read.logItems ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next b.table.tracked b.table.refusal ∧
      b.table.wcLog = (history ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      ColdWildcardOccurrencePullAnswer read.answer read.source moves next := by
  cases native with
  | free _ noRefusal move after =>
      rw [noRefusal] at aligned
      obtain ⟨moves, next, log, replay, tracked, reported⟩ := move.occurrence_quiet_at_heads heads past aligned
      refine ⟨moves, next, by simpa [ColdWildcardPullRead.logItems] using log, replay, ?_, ?_, reported⟩
      · rw [after]; exact tracked
      · cases move <;> simp_all [ColdWildcardPullSource.logItems]
  | reported _ _ _ _ _ _ _ taken _ _ =>
      obtain ⟨moves, next, log, replay, tracked, kept, reported⟩ := record_owed_report past aligned eventEq taken
      exact ⟨moves, next, by simpa [ColdWildcardPullRead.logItems] using log, replay, tracked, kept, reported⟩
  | reportedOrdinary _ _ _ _ _ _ slot _ _ _ _ _ taken _ _ _ _ _ _ _ _ =>
      obtain ⟨moves, next, log, replay, tracked, kept, reported⟩ := record_owed_report past aligned eventEq taken
      let gone : Usize → Nat := fun i => if i = slot then 1 else 0
      obtain ⟨shifts, silent, openOnly, final⟩ := replay.reindex_nonterminal gone
      refine ⟨moves ++ shifts, next.map (·.reindex gone), ?_, ?_, tracked.behind_head slot, ?_,
        extend_answer reported openOnly (reindex_keeps_terminal gone)⟩
      · simp [log, silent, ColdWildcardPullRead.logItems]
      · simpa only [List.append_assoc] using final
      · simpa only [List.filterMap_append, silent, List.append_nil] using kept
  | reportedWildcard _ _ _ _ _ _ before after occ phase hop _ taken split _ _ _ _ =>
      obtain ⟨moves, earlier, log, replay, tracked, kept, reported⟩ := record_owed_report past aligned eventEq taken
      rw [split] at tracked
      obtain ⟨id, read, removed⟩ := tracked.remove_selected
        (next := .owes .AddressUnreachable6) (newOwed := some (occ, .AddressUnreachable6)) rfl rfl
      let action := ColdWildcardOccurrenceAction.move id (some (.unsentRefusal occ .AddressUnreachable6)) false
      let updated := earlier.set id ⟨occ, .owes .AddressUnreachable6⟩
      have write : ColdWildcardOccurrenceStep earlier action updated := .move read (.owed 0 phase .AddressUnreachable6)
      let gone : Usize → Nat := fun i => if i = occ.slot then 1 else 0
      obtain ⟨shifts, silent, openOnly, final⟩ := (ColdWildcardOccurrenceRun.step replay write).reindex_nonterminal gone
      refine ⟨moves ++ [action] ++ shifts, updated.map (·.reindex gone), ?_, ?_, removed.behind_head occ.slot, ?_, ?_⟩
      · simp [log, silent, action, ColdWildcardPullRead.logItems, ColdWildcardOccurrenceAction.erase]
      · simpa only [List.append_assoc] using final
      · simp only [List.filterMap_append, silent, List.filterMap_cons, List.filterMap_nil, List.append_nil,
          action, ColdWildcardOccurrenceAction.erase] at kept ⊢
        rw [kept, List.append_assoc]
      · apply extend_answer (extend_answer reported (later := [action]) rfl (fun _ _ => write.keeps_terminal))
          openOnly (reindex_keeps_terminal gone)

theorem ColdWildcardPullReadMove.occurrence_step
    {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {a b : PullAt} {read : PullRead} {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry}
    (reached : a.Table mem cfg facts n)
    (native : ColdWildcardPullReadMove mem cfg facts n a read b)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.table.tracked a.table.refusal)
    (eventEq : a.table.wcLog = history.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ moves next, moves.filterMap ColdWildcardOccurrenceAction.erase = read.logItems ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next b.table.tracked b.table.refusal ∧
      b.table.wcLog = (history ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      ColdWildcardOccurrencePullAnswer read.answer read.source moves next :=
  native.occurrence_step_at_heads (ColdWildcardManyResolvingState.prepared_positions reached.state) past aligned eventEq

#print axioms ColdWildcardPullReadMove.occurrence_step

end StackGlue.Poll

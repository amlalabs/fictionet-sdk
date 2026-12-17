import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingPull

open Aeneas Aeneas.Std fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "PullAt" => ColdWildcardPullAt UM U P Rows Addr
local notation "PullRead" => ColdWildcardPullRead UM U P Rows Addr

/-- Pair one read with its occurrence actions and the ledger reached by those
same actions. The native read includes its actual answer and resulting UDP state. -/
structure ColdWildcardOccurrenceReadReceipt (UM U P Rows Addr : Type) where
  read : ColdWildcardPullRead UM U P Rows Addr
  moves : List ColdWildcardOccurrenceAction
  ledger : List ColdWildcardLedgerEntry

/-- The report's exact native source and answer identify its unique terminal
entry in this step's checked occurrence ledger. -/
def ColdWildcardOccurrenceReadReceipt.Checked
    (receipt : ColdWildcardOccurrenceReadReceipt UM U P Rows Addr) : Prop :=
  receipt.moves.filterMap ColdWildcardOccurrenceAction.erase = receipt.read.logItems ∧
    ColdWildcardOccurrencePullAnswer receipt.read.answer receipt.read.source receipt.moves receipt.ledger

/-- Fold the actual ordered reads of the guarded native pull. The receipt list
has the same chronological reads and every occurrence action happens in the
corresponding literal read. The resulting ledger aligns with the exact final
state of the native trace, including an error still owed if a trace ends there. -/
theorem ColdWildcardPullAllTrace.follow_occurrences_at_heads
    {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {now : U64}
    {a b : PullAt} {reads : List PullRead} {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry}
    (native : ColdWildcardPullAllTrace mem cfg facts n now a reads b)
    (heads : ∀ t ∈ a.table.tracked, ∀ source, t.phase = .prepared source → t.pos = 0)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.table.tracked a.table.refusal)
    (eventEq : a.table.wcLog = history.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (receipts : List (ColdWildcardOccurrenceReadReceipt UM U P Rows Addr)) (next : List ColdWildcardLedgerEntry),
      receipts.map ColdWildcardOccurrenceReadReceipt.read = reads ∧
      (∀ receipt ∈ receipts, receipt.Checked) ∧
      (let trace := history ++ receipts.flatMap ColdWildcardOccurrenceReadReceipt.moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next b.table.tracked b.table.refusal ∧
       b.table.wcLog = trace.filterMap ColdWildcardOccurrenceAction.erase) := by
  induction native generalizing history ledger with
  | done a => exact ⟨[], ledger, rfl, by simp, by simpa using past, aligned, by simpa using eventEq⟩
  | @step a mid b read rest ran nativeReturn move state tail ih =>
      obtain ⟨moves, next, log, replay, alignedNext, nextEvents, reported⟩ :=
        move.occurrence_step_at_heads heads past aligned eventEq
      obtain ⟨restReceipts, final, readsEq, valid, finalReplay, finalAlignment, finalEvents⟩ :=
        ih (ColdWildcardManyResolvingState.prepared_positions state.state) replay alignedNext nextEvents
      let receipt : ColdWildcardOccurrenceReadReceipt UM U P Rows Addr := ⟨read, moves, next⟩
      refine ⟨receipt :: restReceipts, final, by simp [receipt, readsEq], ?_, ?_, finalAlignment, ?_⟩
      · intro item itemMem
        rcases List.mem_cons.mp itemMem with rfl | inTail
        · exact ⟨log, reported⟩
        · exact valid item inTail
      · simpa only [List.flatMap_cons, List.append_assoc, receipt] using finalReplay
      · simpa only [List.flatMap_cons, List.append_assoc, receipt] using finalEvents

theorem ColdWildcardPullAllTrace.follow_occurrences
    {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {now : U64}
    {a b : PullAt} {reads : List PullRead} {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry}
    (native : ColdWildcardPullAllTrace mem cfg facts n now a reads b)
    (reached : a.Table mem cfg facts n)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.table.tracked a.table.refusal)
    (eventEq : a.table.wcLog = history.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (receipts : List (ColdWildcardOccurrenceReadReceipt UM U P Rows Addr)) (next : List ColdWildcardLedgerEntry),
      receipts.map ColdWildcardOccurrenceReadReceipt.read = reads ∧
      (∀ receipt ∈ receipts, receipt.Checked) ∧
      (let trace := history ++ receipts.flatMap ColdWildcardOccurrenceReadReceipt.moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next b.table.tracked b.table.refusal ∧
       b.table.wcLog = trace.filterMap ColdWildcardOccurrenceAction.erase) :=
  native.follow_occurrences_at_heads (ColdWildcardManyResolvingState.prepared_positions reached.state) past aligned eventEq

#print axioms ColdWildcardPullAllTrace.follow_occurrences

end StackGlue.Poll

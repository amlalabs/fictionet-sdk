import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceQuiet
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTrace

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every native read either accounts for no wildcard terminal action, or for
one with the same source, actual answer and terminal ledger entry. -/
def ColdWildcardOccurrencePullAnswer (answer : layer.Pulled Ab) (source : ColdWildcardPullSource)
    (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry) : Prop :=
  match source with
  | .silent | .ordinary => moves.filterMap ColdWildcardOccurrenceAction.terminalId = []
  | .queued occ => ∃ id : Nat,
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [id] ∧
      answer = .Up (.Unsent occ.slot .DoesNotFit occ.remote) ∧ next[id]? = some ⟨occ, .doesNotFit⟩
  | .unsent occ reason => ∃ id : Nat,
      let report : Ab := .IpResult (some occ.slot) (.Refused reason)
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [id] ∧
      answer = .Up report ∧ next[id]? = some ⟨occ, .refused reason report⟩

/-- Use the literal lane 139 read classification to account for one quiet
pull in the occurrence ledger. A native queued DoesNotFit may clear a lookup;
other reads preserve all wildcard lookup tokens and terminal identities. -/
theorem ColdWildcardResolvingPullMove.occurrence_quiet_at_heads
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {n : Usize}
    {a b : ColdWildcardManyAt UM U P Rows Addr}
    {lookups lookups' : ColdWildcardLookups} {answer : layer.Pulled Ab} {source : ColdWildcardPullSource}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (heads : ∀ t ∈ a.tracked, ∀ source, t.phase = .prepared source → t.pos = 0)
    (move : ColdWildcardResolvingPullMove mem cfg n a lookups answer b lookups' source)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.tracked none) :
    ∃ (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      moves.filterMap ColdWildcardOccurrenceAction.erase = source.logItems ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next b.tracked none ∧ ColdWildcardOccurrencePullAnswer answer source moves next := by
  obtain ⟨settlements, stable, quiet, noTerminal, settled, stableAligned⟩ := past.settle_at_native_heads aligned heads
  cases move with
  | quiet _ _ _ _ => exact ⟨settlements, stable, quiet, settled, stableAligned, noTerminal⟩
  | ordinaryRefused _ slot _ _ _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨moves, next, silent, noMore, final, finalAligned, _⟩ :=
        settled.after_quiet_head (cfgWithLive cfg a.q.live) slot stableAligned
      refine ⟨settlements ++ moves, next, ?_, ?_, ?_, ?_⟩
      · simp [quiet, silent, ColdWildcardPullSource.logItems]
      · simpa only [List.append_assoc] using final
      · simpa only [List.map_map, Function.comp_def] using finalAligned
      · simp [ColdWildcardOccurrencePullAnswer, noTerminal, noMore]
  | wildcardRefused _ picked older newer answerEq split head _ _ _ _ =>
      let occ := picked.occ
      let settledPhase := picked.settled.phase
      have selectedMap : picked.settled = ⟨occ, 0, settledPhase⟩ := by
        cases picked
        simp_all [ColdWildcardTracked.settled, occ, settledPhase]
      have selected : ColdWildcardLedgerAlignment stable
          (older.map (·.settled) ++ ⟨occ, 0, settledPhase⟩ :: newer.map (·.settled)) none := by
        rw [split, List.map_append, List.map_cons, selectedMap] at stableAligned
        exact stableAligned
      obtain ⟨id, read, removed⟩ := selected.remove_selected (next := .doesNotFit) (newOwed := none) rfl rfl
      let terminal := stable.set id ⟨occ, .doesNotFit⟩
      have marked : ColdWildcardOccurrenceRun (history ++ settlements ++ [.move id none true]) terminal :=
        .step settled (.move read (.quietSizeReport settledPhase))
      obtain ⟨moves, next, silent, noMore, final, finalAligned, keeps⟩ :=
        marked.after_quiet_head (cfgWithLive cfg a.q.live) occ.slot removed
      refine ⟨settlements ++ [.move id none true] ++ moves, next, ?_, ?_, ?_, ?_⟩
      · simp only [List.filterMap_append, quiet, silent, ColdWildcardOccurrenceAction.erase, List.filterMap_cons,
          List.append_nil, List.filterMap_nil, ColdWildcardPullSource.logItems]
      · simpa only [List.append_assoc] using final
      · simpa only [occ, ← List.map_append, List.map_map, Function.comp_def] using finalAligned
      · refine ⟨id, by simp [ColdWildcardOccurrenceAction.terminalId, noTerminal, noMore], answerEq, ?_⟩
        exact keeps id ⟨occ, .doesNotFit⟩ (List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1) rfl

theorem ColdWildcardManyResolvingState.prepared_positions
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts}
    {n : Usize} {a : ColdWildcardManyAt UM U P Rows Addr} {lookups : ColdWildcardLookups}
    (reached : a.Resolving mem cfg facts n lookups) :
    ∀ t ∈ a.tracked, ∀ source, t.phase = .prepared source → t.pos = 0 := by
  intro t live source phase
  have old := reached.body.queuedPhase t live
  unfold ColdWildcardTracked.QueuedPhase at old
  rw [phase] at old
  exact old.1

theorem ColdWildcardResolvingPullMove.occurrence_quiet
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {n : Usize}
    {facts : Udp.Host.Facts} {a b : ColdWildcardManyAt UM U P Rows Addr}
    {lookups lookups' : ColdWildcardLookups} {answer : layer.Pulled Ab} {source : ColdWildcardPullSource}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (reached : a.Resolving mem cfg facts n lookups)
    (move : ColdWildcardResolvingPullMove mem cfg n a lookups answer b lookups' source)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger a.tracked none) :
    ∃ (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      moves.filterMap ColdWildcardOccurrenceAction.erase = source.logItems ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧
      ColdWildcardLedgerAlignment next b.tracked none ∧ ColdWildcardOccurrencePullAnswer answer source moves next :=
  move.occurrence_quiet_at_heads (ColdWildcardManyResolvingState.prepared_positions reached) past aligned

#print axioms ColdWildcardResolvingPullMove.occurrence_quiet

end StackGlue.Poll

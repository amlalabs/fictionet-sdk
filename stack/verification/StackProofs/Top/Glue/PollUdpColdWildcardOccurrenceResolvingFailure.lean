import StackProofs.Top.Glue.PollUdpColdWildcardOccurrencePrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingFailed

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls StackEffect.StorageSliceVec
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The native failure either preserves the old report or refills it. Only
an actual selected wildcard changes the occurrence ownership of the slot. -/
inductive ColdWildcardFailureLedgerChange (tracked : List ColdWildcardTracked)
    (lookups : ColdWildcardLookups) :
    Option (ColdWildcardOccurrence × SendRefusal) → List ColdWildcardTracked → ColdWildcardLookups →
    Option (ColdWildcardOccurrence × SendRefusal) → List ColdWildcardEvent → Prop where
  | pending (prior : Option (ColdWildcardOccurrence × SendRefusal)) :
      ColdWildcardFailureLedgerChange tracked lookups prior tracked lookups prior []
  | free : ColdWildcardFailureLedgerChange tracked lookups none (tracked.map (·.settled)) lookups none []
  | ordinary (slot : Usize) : ColdWildcardFailureLedgerChange tracked lookups none
      (tracked.map fun t => t.settled.behindHead slot) lookups none []
  | wildcard (occ : ColdWildcardOccurrence) (hop : U64) (older newer : List ColdWildcardTracked)
      (phase : ColdWildcardPhase)
      (selected : tracked.map (·.settled) = older ++ ⟨occ, 0, phase⟩ :: newer)
      (failed : lookups occ.slot = .failed hop) :
      ColdWildcardFailureLedgerChange tracked lookups none ((older ++ newer).map (·.behindHead occ.slot))
        (lookups.set occ.slot .none) (some (occ, .AddressUnreachable6)) [.unsentRefusal occ .AddressUnreachable6]

/-- The exact lower native `failed_v6` call opens a wildcard refusal only when
its chosen failed lookup immediately refills the slot. A later pull must
read that same occurrence to create a terminal transition. -/
theorem ColdWildcardResolvingFailed.follow_occurrences
    {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {before after : UdpState} {token : U64}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups} {prior : Option (ColdWildcardOccurrence × SendRefusal)}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (initial : ColdWildcardManyResolvingState mem cfg facts n before ordinary pulls q tagged tracked lookups prior)
    (failed : ColdWildcardResolvingFailed mem cfg facts n before after token ordinary pulls q tagged tracked lookups prior)
    (past : ColdWildcardOccurrenceRun history ledger) (aligned : ColdWildcardLedgerAlignment ledger tracked prior) :
    ∃ (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry)
        (newTracked : List ColdWildcardTracked) (newLookups : ColdWildcardLookups)
        (newOwed : Option (ColdWildcardOccurrence × SendRefusal)) (extra : List RetainedUdpEvent)
        (q' : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)),
      ColdWildcardFailureLedgerChange tracked (fun i => (lookups i).fail token) prior
        newTracked newLookups newOwed (moves.filterMap ColdWildcardOccurrenceAction.erase) ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) next ∧ ColdWildcardLedgerAlignment next newTracked newOwed ∧
      ColdWildcardManyResolvingState mem cfg facts n after
        (ordinary ++ [retainedFailedV6 token] ++ extra) (pulls ++ [.failed token.val]) q' tagged'
        newTracked newLookups newOwed := by
  cases failed with
  | owed _ _ _ reached =>
      exact ⟨[], ledger, tracked, _, prior, [], _, _, .pending prior, rfl, by simpa using past, aligned,
        by simpa only [List.append_nil] using reached⟩
  | free empty noRefusal marked rows refill =>
      subst noRefusal
      have heads : ∀ t ∈ tracked, ∀ source, t.phase = .prepared source → t.pos = 0 := by
        intro t member source phase
        have old := initial.body.queuedPhase t member
        unfold ColdWildcardTracked.QueuedPhase at old
        rw [phase] at old
        exact old.1
      obtain ⟨settlements, stable, quiet, openOnly, stableRun, stableAligned⟩ := past.settle_at_native_heads aligned heads
      cases refill with
      | empty _ _ reached =>
          exact ⟨settlements, stable, tracked.map (·.settled), _, none, [], _, _, by rw [quiet]; exact .free, openOnly,
            stableRun, stableAligned, by simpa only [List.append_nil] using reached⟩
      | ordinary slot _ _ older newer _ _ _ _ _ _ _ _ reached =>
          let gone : Usize → Nat := fun i => if i = slot then 1 else 0
          obtain ⟨shifts, silent, noMore, final⟩ := stableRun.reindex_nonterminal gone
          have erased : (settlements ++ shifts).filterMap ColdWildcardOccurrenceAction.erase = [] := by simp [quiet, silent]
          let markedRun : RunWithConfig :=
            { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
          refine ⟨settlements ++ shifts, stable.map (·.reindex gone),
            tracked.map (fun t => t.settled.behindHead slot), (fun i => (lookups i).fail token), none,
            [coldWildcardRefillEvent], coldWildcardLookupRefused markedRun (older ++ newer), older ++ newer,
            by rw [erased]; exact .ordinary slot, by simp [openOnly, noMore], ?_, ?_, ?_⟩
          · simpa only [List.append_assoc] using final
          · simpa only [gone, List.map_map, Function.comp_def] using stableAligned.behind_head slot
          · simpa only [markedRun, List.map_map, Function.comp_def] using reached
      | wildcard older newer occ phase hop split failed _ _ _ reached =>
          rw [split] at stableAligned
          obtain ⟨id, read, removed⟩ := stableAligned.remove_selected
            (next := .owes .AddressUnreachable6) (newOwed := some (occ, .AddressUnreachable6)) rfl rfl
          let mark := ColdWildcardOccurrenceAction.move id (some (.unsentRefusal occ .AddressUnreachable6)) false
          let updated := stable.set id ⟨occ, .owes .AddressUnreachable6⟩
          have unsent : ColdWildcardOccurrenceRun (history ++ settlements ++ [mark]) updated :=
            .step stableRun (.move read (.owed 0 phase .AddressUnreachable6))
          let gone : Usize → Nat := fun i => if i = occ.slot then 1 else 0
          obtain ⟨shifts, silent, noMore, final⟩ := unsent.reindex_nonterminal gone
          have erased : (settlements ++ [mark] ++ shifts).filterMap ColdWildcardOccurrenceAction.erase =
              [.unsentRefusal occ .AddressUnreachable6] := by
            simp only [List.filterMap_append, quiet, silent, mark, List.filterMap_cons, List.filterMap_nil,
              List.append_nil, List.nil_append, ColdWildcardOccurrenceAction.erase]
          let markedRun : RunWithConfig :=
            { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
          refine ⟨settlements ++ [mark] ++ shifts, updated.map (·.reindex gone),
            (older ++ newer).map (·.behindHead occ.slot), ColdWildcardLookups.set (fun i => (lookups i).fail token) occ.slot .none,
            some (occ, .AddressUnreachable6), [], markedRun, tagged.map (pendingAfterFailedV6 token),
            by rw [erased]; exact .wildcard occ hop older newer phase split failed, ?_, ?_, removed.behind_head occ.slot, ?_⟩
          · simp only [List.filterMap_append, openOnly, noMore, mark, List.filterMap_cons, List.filterMap_nil,
              List.append_nil, ColdWildcardOccurrenceAction.terminalId]
          · simpa only [List.append_assoc] using final
          · simpa only [List.append_nil] using reached

#print axioms ColdWildcardResolvingFailed.follow_occurrences

end StackGlue.Poll

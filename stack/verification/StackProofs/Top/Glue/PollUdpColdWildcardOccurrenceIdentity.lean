import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceContinuation

open Aeneas Aeneas.Std fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A reached native (slot, FIFO position) names at most one ledger entry,
without comparing packet metadata. -/
theorem ColdWildcardLedgerAlignment.queued_id_unique
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {native : Udp UM U P Rows Addr}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem} {wcLog : List ColdWildcardEvent}
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    (reached : ColdWildcardManyRel mem cfg facts n native ordinary pulls tracked owed wcLog)
    {i j pos : Nat} {a b : ColdWildcardOccurrence} {phaseA phaseB : ColdWildcardPhase}
    (readA : ledger[i]? = some ⟨a, .queued pos phaseA⟩)
    (readB : ledger[j]? = some ⟨b, .queued pos phaseB⟩) (same : a.slot = b.slot) : i = j := by
  obtain ⟨_, _, table⟩ := reached
  have sorted := table.body.ordered
  rw [← aligned.queue, List.pairwise_filterMap] at sorted
  obtain ⟨hi, eqA⟩ := List.getElem?_eq_some_iff.mp readA
  obtain ⟨hj, eqB⟩ := List.getElem?_eq_some_iff.mp readB
  rcases lt_trichotomy i j with earlier | coincides | later
  · have test := List.pairwise_iff_getElem.mp sorted i j hi hj earlier
    rw [eqA, eqB] at test
    exact (Nat.lt_irrefl pos (test ⟨a, pos, phaseA⟩ rfl ⟨b, pos, phaseB⟩ rfl same)).elim
  · exact coincides
  · have test := List.pairwise_iff_getElem.mp sorted j i hj hi later
    rw [eqB, eqA] at test
    exact (Nat.lt_irrefl pos (test ⟨b, pos, phaseB⟩ rfl ⟨a, pos, phaseA⟩ rfl same.symm)).elim

/-- The native wildcard refusal slot contains at most one ledger identifier,
regardless of whether separate accepts used the same payload or endpoints. -/
theorem ColdWildcardLedgerAlignment.owed_id_unique
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {occ : ColdWildcardOccurrence} {reason : SendRefusal}
    (aligned : ColdWildcardLedgerAlignment ledger tracked (some (occ, reason)))
    {i j : Nat} {a b : ColdWildcardOccurrence} {reasonA reasonB : SendRefusal}
    (readA : ledger[i]? = some ⟨a, .owes reasonA⟩)
    (readB : ledger[j]? = some ⟨b, .owes reasonB⟩) : i = j := by
  have singleton : (ledger.filterMap ColdWildcardLedgerEntry.owed).Pairwise (fun _ _ => False) := by
    rw [aligned.report]
    simp
  rw [List.pairwise_filterMap] at singleton
  obtain ⟨hi, eqA⟩ := List.getElem?_eq_some_iff.mp readA
  obtain ⟨hj, eqB⟩ := List.getElem?_eq_some_iff.mp readB
  rcases lt_trichotomy i j with earlier | coincides | later
  · have test := List.pairwise_iff_getElem.mp singleton i j hi hj earlier
    rw [eqA, eqB] at test
    exact (test (a, reasonA) rfl (b, reasonB) rfl).elim
  · exact coincides
  · have test := List.pairwise_iff_getElem.mp singleton j i hj hi later
    rw [eqB, eqA] at test
    exact (test (b, reasonB) rfl (a, reasonA) rfl).elim

#print axioms ColdWildcardLedgerAlignment.queued_id_unique
#print axioms ColdWildcardLedgerAlignment.owed_id_unique

end StackGlue.Poll

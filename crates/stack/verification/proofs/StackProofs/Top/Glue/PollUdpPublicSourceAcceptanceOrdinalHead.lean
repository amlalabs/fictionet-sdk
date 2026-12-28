import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPhase

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A native source entry at a given slot and FIFO rank identifies at most one
accepted ID, even when every submitted endpoint and byte is repeated. -/
theorem PublicUdpOrdinalAlignment.queued_source_id_unique
    {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    {i j : Nat} {a b : PublicUdpOrdinalEntry} {sourceA sourceB : PublicSourceEntry}
    (readA : ledger[i]? = some a) (readB : ledger[j]? = some b)
    (queuedA : a.sourceEntry = some sourceA) (queuedB : b.sourceEntry = some sourceB)
    (slot : sourceA.slot = sourceB.slot) (pos : sourceA.pos = sourceB.pos) : i = j := by
  rw [← aligned.sources, List.pairwise_filterMap] at ordered
  obtain ⟨hi, eqA⟩ := List.getElem?_eq_some_iff.mp readA
  obtain ⟨hj, eqB⟩ := List.getElem?_eq_some_iff.mp readB
  rcases lt_trichotomy i j with earlier | coincides | later
  · have rank := List.pairwise_iff_getElem.mp ordered i j hi hj earlier
    rw [eqA, eqB] at rank
    exact (Nat.lt_irrefl _ (pos ▸ rank sourceA queuedA sourceB queuedB slot)).elim
  · exact coincides
  · have rank := List.pairwise_iff_getElem.mp ordered j i hj hi later
    rw [eqB, eqA] at rank
    exact (Nat.lt_irrefl _ (pos ▸ rank sourceB queuedB sourceA queuedA slot.symm)).elim

theorem PublicUdpOrdinalAlignment.queued_source_id
    {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    {source : PublicSourceEntry} (present : source ∈ history.entries) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧ entry.sourceEntry = some source ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source' : PublicSourceEntry), ledger[j]? = some other → other.sourceEntry = some source' →
        source'.slot = source.slot → source'.pos = source.pos → id = j := by
  rw [← aligned.sources, List.mem_filterMap] at present
  obtain ⟨entry, inLedger, sourceEq⟩ := present
  obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp inLedger
  exact ⟨id, entry, read, sourceEq, fun _ _ _ read' queued' slot pos =>
    aligned.queued_source_id_unique ordered read read' sourceEq queued' slot.symm pos.symm⟩

private def sourceAfterHead (slot : Usize) (entry : PublicSourceEntry) : Option PublicSourceEntry :=
  if entry.slot = slot ∧ entry.pos = 0 then none
  else some (entry.onRow slot fun e => e.at_ (e.pos - 1))

def PublicUdpOrdinalEntry.sourceHeadLeft (slot : Usize) (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.bind fun
      | .source source => (sourceAfterHead slot source.settled).map .source
      | .ordinary i pos packet => some (.ordinary i (if i = slot then pos - 1 else pos) packet) }

theorem PublicUdpOrdinalAlignment.source_head_left
    {ledger : List PublicUdpOrdinalEntry} {history after : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary) (slot : Usize)
    (sources : after.entries = publicSourceLeft (history.entries.map (·.settled)) slot)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    let next := ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)
    PublicUdpOrdinalAlignment next after ordinary ∧
    next.length = ledger.length ∧
    ∀ id : Nat, next[id]? = ledger[id]?.map (PublicUdpOrdinalEntry.sourceHeadLeft slot) := by
  have sourceStep (entry : PublicUdpOrdinalEntry) :
      (entry.sourceHeadLeft slot).sourceEntry = entry.sourceEntry.bind (sourceAfterHead slot ·.settled) := by
    cases entry with
    | mk accepted acceptedPos queued owed =>
      cases queued with
      | none => rfl
      | some queue =>
        cases queue with
        | ordinary => rfl
        | source tracked =>
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, PublicUdpOrdinalEntry.sourceEntry, Option.bind_some,
            PublicUdpOrdinalPosition.sourceEntry]
          cases sourceAfterHead slot tracked.settled <;> rfl
  have ordinaryStep (entry : PublicUdpOrdinalEntry) :
      (entry.sourceHeadLeft slot).ordinaryEntry = entry.ordinaryEntry := by
    cases entry with
    | mk accepted acceptedPos queued owed =>
      cases queued with
      | none => rfl
      | some queue =>
        cases queue with
        | ordinary => rfl
        | source tracked =>
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, PublicUdpOrdinalEntry.ordinaryEntry, Option.bind_some,
            PublicUdpOrdinalPosition.ordinaryEntry]
          cases sourceAfterHead slot tracked.settled <;> rfl
  have afterSources : ∀ entries : List PublicSourceEntry,
      publicSourceLeft entries slot = entries.filterMap (sourceAfterHead slot) := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      by_cases removed : entry.slot = slot ∧ entry.pos = 0
      · simp only [publicSourceLeft, List.filter_cons, removed, List.filterMap_cons, sourceAfterHead]
        exact ih
      · simp only [publicSourceLeft, List.filter_cons, removed, decide_false, Bool.not_false, ↓reduceIte,
          List.filterMap_cons, sourceAfterHead, List.map_cons]
        exact congrArg (List.cons _) ih
  refine ⟨⟨?_, ?_, ?_, ?_⟩, List.length_map _, fun _ => List.getElem?_map⟩
  · simp only [List.filterMap_map, Function.comp_def, sourceStep, ← List.filterMap_filterMap]
    rw [aligned.sources, sources, afterSources, List.filterMap_map]
    rfl
  · simpa only [List.filterMap_map, Function.comp_def, ordinaryStep] using aligned.ordinary
  · simpa only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.sourceHeadLeft, owed] using aligned.owed
  · simpa only [List.map_map, Function.comp_def, PublicUdpOrdinalEntry.sourceHeadLeft, sends] using aligned.sends

#print axioms PublicUdpOrdinalAlignment.queued_source_id
#print axioms PublicUdpOrdinalAlignment.source_head_left

end StackGlue.Poll

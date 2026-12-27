import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTrace
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts

/-! # What a run of pulls did with the histories, the wildcards and their lookups -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "At'" => ColdWildcardPullAt UM U P Rows Addr
local notation "Read'" => ColdWildcardPullRead UM U P Rows Addr

/-- The run from `a` to `b` by `reads`. -/
structure ColdWildcardPullAllTotals (a b : At') (reads : List Read') : Prop where
  ordinary : ∃ added, b.table.l = a.table.l ++ added
  pulls : b.table.h =
    a.table.h ++ reads.flatMap fun r => r.source.ordinaryItems r.answer
  wildcards : b.table.wcLog =
    a.table.wcLog ++ reads.flatMap (·.logItems)
  log : b.log = a.log ++ reads.flatMap (·.lookupItems)
  answers : ∀ r ∈ reads, r.source.Answers r.answer
  /-- Each wildcard left its queue in one read or is still tracked. Equal sends
  count as often as they were queued. -/
  kept : (a.table.tracked.map (·.occ)).Perm
    (reads.flatMap (·.leaves) ++ b.table.tracked.map (·.occ))
  order : (b.table.tracked.map (·.occ)).Sublist (a.table.tracked.map (·.occ))
  /-- The refusal owed at the start and each wildcard whose lookup had failed are
  reported in order, once each. A refusal not reported yet is still owed. -/
  owed : (reads.filterMap fun r => match r.source with | .unsent occ why => some (occ, why) | _ => none) ++
      b.table.refusal.toList =
    a.table.refusal.toList ++ reads.flatMap fun r => r.refilled.toList.map fun w => (w.1, .AddressUnreachable6)
  /-- A row keeps its lookup, token included, unless the lookup had failed or the
  wildcard that waited no longer fits. -/
  lookups : ∀ i, b.lookups i = a.lookups i ∨ (b.lookups i = .none ∧
    ∃ t ∈ a.table.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ ∃ r ∈ reads,
      r.source = .queued t.occ ∨ ∃ hop, a.lookups i = .failed hop ∧ r.refilled = some (t.occ, hop))
  /-- The wildcard first on a row that still has a lookup is the one that was. -/
  heads : ColdWildcardHeadsKept a.table.tracked b.table.tracked b.lookups

/-- A wildcard behind the one that left row `i` is not first on it. -/
theorem ColdWildcardHeadsKept.behind {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {i : Usize} (idle : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos) :
    ColdWildcardHeadsKept tracked (tracked.map (·.behindHead i)) lookups := by
  intro j _ t ht _ pos
  refine ⟨_, List.mem_map_of_mem ht, ColdWildcardTracked.behindHead_slot i t, ?_⟩
  unfold ColdWildcardTracked.behindHead
  rw [ite_eq_right fun h => by have := idle t ht h; omega]
  exact pos

/-- Two wildcards first on the same row are one. -/
theorem coldWildcard_first_unique {tracked : List ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {t t' : ColdWildcardTracked} (ht : t ∈ tracked) (ht' : t' ∈ tracked) (slot : t.occ.slot = t'.occ.slot)
    (pos : t.pos = 0) (pos' : t'.pos = 0) : t = t' := by
  induction ordered with
  | nil => cases ht
  | cons first _ ih =>
    rcases List.mem_cons.mp ht with rfl | h <;> rcases List.mem_cons.mp ht' with rfl | h'
    · rfl
    · have := first _ h' slot; omega
    · have := first _ h slot.symm; omega
    · exact ih h h'

end StackGlue.Poll

import LinkLayer.Top.CacheSteps
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.NeighbourRecordBounds

/-! # The neighbors whose link address the record has are those of the Neighbor Cache -/

open Aeneas Aeneas.Std
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}

/-- A neighbor whose link address the record of an Ethernet link has is one whose link address the link has. -/
theorem LinkConfigRel.resolved6 (rel : LinkConfigRel c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      ∀ a entry, cs.state.nd.cache a = some entry → entry.reach ≠ .incomplete → ∃ hop, ip6Of hop = a ∧ Resolved6 s hop := by
  obtain ⟨cs, body⟩ := rel
  refine ⟨cs, body.runs, fun a entry cached known => ?_⟩
  obtain ⟨row, found, read⟩ := Option.bind_eq_some_iff.mp (body.inv.cache_eq a ▸ cached)
  have named := List.find?_some found
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
  split at read <;> cases read
  exact ⟨row.address, named.2, named.1, row, List.mem_of_find?_eq_some found, rfl,
    fun looks => known (by simp [readEntry, readReach, looks])⟩

#print axioms LinkConfigRel.resolved6

end LinkLayerForm

import LinkLayer.Top.Ahead
import LinkLayer.Top.StateReads

/-! # A link that holds no advertisement owes none

The link drops an advertisement only for an anycast address. When it was asked for no such address, the rules
owe an advertisement only while the link still holds it, also after a poll that came late. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}

/-- No advertisement is owed, however late the link was polled, by the state that the fields read. -/
theorem LinkClockRel.none_owed (rel : LinkClockRel c₀ s t l h) (none_ : NoAnycast l)
    (sent : owedNds (owedFrames s) = []) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs ∧
      cs.state.nd.owedNa = [] := by
  obtain ⟨cs, body⟩ := rel
  have facts := body.at_target
  refine ⟨cs, facts.runs, { reads_of_stateInv facts.inv rfl rfl rfl with }, ?_⟩
  obtain ⟨dropped, live, perm, anycast, rows⟩ := facts.inv.owed_nd_rel
  have live_nil : live = [] := by
    change owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) = [] at sent
    rw [sent] at rows
    cases rows
    rfl
  have dropped_nil : dropped = [] := List.eq_nil_iff_forall_not_mem.mpr fun x member => by
    obtain ⟨own, held, is⟩ := List.any_eq_true.mp (anycast x member).1.2
    simp [none_.own facts.runs own held] at is
  rw [dropped_nil, live_nil] at perm
  exact perm.eq_nil

/-- The same at the link's own clock. -/
theorem LinkConfigRel.none_owed (rel : LinkConfigRel c₀ s l h) (none_ : NoAnycast l)
    (sent : owedNds (owedFrames s) = []) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs ∧
      cs.state.nd.owedNa = [] :=
  (LinkClockRel.of_linkConfigRel rel).none_owed none_ sent

/-- A link whose queue is empty owes no ARP reply and no advertisement. -/
theorem LinkConfigRel.none_owed_of_empty (rel : LinkConfigRel c₀ s l h) (none_ : NoAnycast l)
    (empty : s.owed_len.val = 0) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      cs.state.arp.owed = [] ∧ cs.state.nd.owedNa = [] := by
  obtain ⟨cs, runs, reads, owed⟩ := rel.none_owed none_ (congrArg owedNds (owedFrames_nil empty))
  exact ⟨cs, runs, reads.replies_nil empty, owed⟩

#print axioms LinkClockRel.none_owed
#print axioms LinkConfigRel.none_owed

end LinkLayerForm

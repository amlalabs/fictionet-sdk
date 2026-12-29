import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock

/-! # Time and router bounds on the neighbour record -/

open Aeneas Aeneas.Std
open LinkLayerState LinkLayerForm

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

open _root_.Link.Calls _root_.Link.Nd

/-- Times used for solicitation spacing are bounded by the Link clock, and at
most two neighbours can be on the default router list. -/
structure NeighbourRecordBounds (q : State) (clock : Nat) : Prop where
  retrans : q.nd.vars.retransTimer ≤ U32.max
  since : ∀ a e, q.nd.cache a = some e → q.nd.since a ≤ clock
  sent : ∀ a t, t ∈ q.nd.nsTimes a → t ≤ clock
  listed : ∀ others : List Ip6, others.Nodup →
    (∀ a ∈ others, (q.nd.routers a).isSome = true) → others.length ≤ 2

private theorem record_bounds {c : Config} {s : lm.State} {q : State} (inv : StateInv c s q) :
    NeighbourRecordBounds q s.now.val where
  retrans := by rw [inv.vars_eq]; exact inv.retrans_bounds.2
  since := by
    intro a e cached
    obtain ⟨row, found, read⟩ := Option.bind_eq_some_iff.mp (inv.cache_eq a ▸ cached)
    have named := List.find?_some found
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
    obtain ⟨nonzero, rfl⟩ := named
    have live : row.failed = false := by cases failed : row.failed <;> simp_all
    exact ((inv.cache_fields row (List.mem_of_find?_eq_some found) nonzero).since_owed live).2
  sent := fun _ _ => inv.nsTimes_le
  listed := by
    intro others nodup listed
    have subset : others ⊆ s.nd.routers.val.map (fun row => ip6Of row.address) := by
      intro a mem
      have listed := listed a mem
      rw [inv.routers_eq, Option.isSome_map, List.find?_isSome] at listed
      obtain ⟨row, mem, named⟩ := listed
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
      exact List.mem_map.mpr ⟨row, mem, named.2⟩
    have two : s.nd.routers.val.length = 2 := s.nd.routers.property
    simpa only [List.length_map, two] using nodup.length_le_of_subset subset

/-- The bounds hold at the configuration clock, including after a setter moved
that clock ahead of Link's native clock. -/
theorem _root_.LinkLayerForm.LinkClockRel.neighbour_record_bounds
    {c : Config} {s : lm.State} {clock : U64} {log : List LinkConfigEv} {crossed : LinkCrossed}
    (rel : LinkClockRel c s clock log crossed) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log cs ∧
      NeighbourRecordBounds cs.state clock.val := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, body.at_target.runs, record_bounds body.at_target.inv⟩

/-- With IPv6 disabled, no neighbour has a cache entry. -/
theorem _root_.LinkLayerForm.DisabledV6EthClockRel.no_neighbour_entries
    {c : Config} {s : lm.State} {clock : U64} {log : List LinkConfigEv} {crossed : LinkCrossed}
    (rel : DisabledV6EthClockRel c s clock log crossed) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log cs ∧
      ∀ a, cs.state.nd.cache a = none := by
  obtain ⟨cs, body⟩ := rel.at_target
  exact ⟨cs, body.runs, body.inv.nd_empty.q_cache_none⟩

end LinkLayerTop

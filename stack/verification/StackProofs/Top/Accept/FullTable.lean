import RfcFormLinkStation

/-! # Eight addresses in use fill the count of `NotLearned`

`NotLearned` adds the lengths of three lists: the pairs, the requests with no answer, and the requests of the
last second for an address in neither. Eight addresses that are each in one of them make the sum eight. -/

set_option autoImplicit false

namespace StackAccept

theorem eight_counted {q : _root_.Link.Station.State} {others : List _root_.Link.Bytes} (apart : others.Nodup)
    (eight : others.length = 8)
    (used : ∀ a ∈ others, a ∈ q.table.map (·.1.spa) ∨ a ∈ q.unanswered.map Prod.fst ∨
      ∃ time, (a, time) ∈ q.asked ∧ q.clock < time + 1000) :
    8 ≤ q.table.length + q.unanswered.length +
      (q.asked.filter fun x => decide (q.clock < x.2 + 1000 ∧ x.1 ∉ q.unanswered.map Prod.fst ∧
        x.1 ∉ q.table.map (·.1.spa))).length := by
  have within : others ⊆ q.table.map (·.1.spa) ++ q.unanswered.map Prod.fst ++
      (q.asked.filter fun x => decide (q.clock < x.2 + 1000 ∧ x.1 ∉ q.unanswered.map Prod.fst ∧
        x.1 ∉ q.table.map (·.1.spa))).map Prod.fst := by
    intro a member
    by_cases held : a ∈ q.table.map (·.1.spa) ++ q.unanswered.map Prod.fst
    · exact List.mem_append_left _ held
    · obtain ⟨table, unanswered⟩ := not_or.mp (List.mem_append.not.mp held)
      obtain ⟨time, asked, recent⟩ := ((used a member).resolve_left table).resolve_left unanswered
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(a, time), List.mem_filter.mpr ⟨asked, decide_eq_true ⟨recent, unanswered, table⟩⟩, rfl⟩)
  simpa [eight, Nat.add_assoc] using (List.Nodup.subperm apart within).length_le

#print axioms eight_counted

end StackAccept

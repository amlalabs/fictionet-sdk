import NetProofs.Acceptance.Heap

/-! # The heap that `build` makes of the program's allocator

Nothing is asked of an allocator but that it answers (`AnswersRequests`). It may refuse whatever it is asked, and
`HeapOf` (`onAllocator`) is a heap that a network grows from. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetAccept

variable {A G : Type} {asks : fictionet_net.iface.heap.Heap G A}

theorem on_allocator_grows (answers : AnswersRequests asks) : Grows (onAllocator asks) where
  later := ⟨true, rfl⟩
  nothing _ _ _ _ _ _ := ⟨_, rfl⟩
  places clone copies g n value := by
    by_cases none_ : n = 0#usize
    · exact ⟨_, g, ite_eq_left none_, by rintro _ ⟨⟩; subst none_; rfl⟩
    · obtain ⟨answer, g', ran, is⟩ := answers.places clone copies g n value
      exact ⟨answer, g', (ite_eq_right none_).trans ran, is⟩
  grow := answers.grow
  give_back := answers.give_back

/-- It refuses what the allocator refuses, and nothing else. -/
theorem on_allocator_counts {refusals : G → Nat} (counts : CountsRefusals asks refusals) :
    CountsRefusals (onAllocator asks) refusals where
  places {_ _ _ _ n _ _} run := by
    by_cases none_ : n = 0#usize
    · cases Library.ok_inj ((ite_eq_left none_).symm.trans run); rfl
    · exact counts.places ((ite_eq_right none_).symm.trans run)
  grow := counts.grow
  give_back := counts.give_back

/-- And it keeps the record that the allocator keeps. -/
theorem on_allocator_records {record : G → List Machines.Storage.Refusal} (records : RecordsRefusals asks record) :
    RecordsRefusals (onAllocator asks) record where
  places {_ _ _ _ n _ _} run := by
    by_cases none_ : n = 0#usize
    · cases Library.ok_inj ((ite_eq_left none_).symm.trans run); exact (List.append_nil _).symm
    · exact records.places ((ite_eq_right none_).symm.trans run)
  grow := records.grow
  give_back := records.give_back

end NetAccept

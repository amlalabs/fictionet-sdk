import FictionetEngineLink
import CodecMeaning.Equality

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkDerived

theorem event_clone (x : InitialEvent) :
    InitialEvent.Insts.CoreCloneClone.clone x = ok x := rfl

theorem event_assert_fields (x : InitialEvent) :
    InitialEvent.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem event_eq (a b : InitialEvent) :
    ∃ same, InitialEvent.Insts.CoreCmpPartialEqInitialEvent.eq a b = ok same ∧
      (same = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp only [InitialEvent.Insts.CoreCmpPartialEqInitialEvent.eq,
      InitialEvent.read_discriminant]
  all_goals first
    | solve | simp
    | simpa using CodecMeaning.byte_array_eq _ _

#print axioms event_clone
#print axioms event_assert_fields
#print axioms event_eq

end LinkDerived

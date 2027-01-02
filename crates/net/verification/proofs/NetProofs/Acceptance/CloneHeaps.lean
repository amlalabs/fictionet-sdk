import NetProofs.Acceptance.HeapWitness
import NetProofs.Top.Clone

/-! # Clones of a heap that answer as the heap does, and one that does not

A reference to an allocator and `Global` are their own clones. `counted` counts what it refused: its clone may begin to
count anew, which makes it another heap that answers alike. `another` is an allocator of its own with nothing left. -/

open Aeneas Aeneas.Std Result
open Machines.Storage SameVec NetAccept

set_option autoImplicit false

namespace NetClone

/-- The heap of the global allocator, while there is memory. It has no state: every `Global` is the same allocator. -/
def global : fictionet_net.iface.heap.Heap Unit Unit where
  LATER := ok true
  places := fun _ g n value => ok (some (same value n), g)
  room := fun {T} g n => ok (some ⟨alloc.vec.Vec.new T, n⟩, g)
  grow := fun g table places => ok (true, g, { table with size := places })
  give_back := fun g _ => ok g

theorem global_grows : Grows global where
  later := ⟨true, rfl⟩
  nothing _ _ _ _ _ _ := ⟨_, rfl⟩
  places _ _ g n value := ⟨_, g, rfl, by rintro _ ⟨⟩; exact same_val value n⟩
  grow g _ _ := ⟨true, g, _, rfl, rfl, fun _ => le_rfl, nofun⟩
  give_back g _ := ⟨g, rfl⟩

/-- `clone` of a reference to an allocator, and of `Global`: the allocator itself. -/
def itself (G : Type) : core.clone.Clone G := { clone := ok }

theorem itself_copies (G : Type) : Copies (itself G) := fun _ => rfl

/-- A clone of a network on the heap that counts is that network, with as many requests left. -/
theorem counted_net_copies (acquire : Bool) :
    Copies (ownedNetClone acquire counted_grows (itself (Nat × Nat))) :=
  owned_net_copies acquire counted_grows (itself_copies _)

/-- And so is one on the global allocator. -/
theorem global_net_copies (acquire : Bool) : Copies (ownedNetClone acquire global_grows (itself Unit)) :=
  owned_net_copies acquire global_grows (itself_copies _)

/-- The clone of the heap that counts, which begins to count anew. -/
def anew : core.clone.Clone (Nat × Nat) := { clone := fun g => ok (g.1, 0) }

/-- Two such heaps with as many requests left answer alike, whatever they counted. -/
theorem counted_alike : AnswerAlike counted (fun g g' => g.1 = g'.1) where
  places {_ _ g g' _ n _ _} is run := by
    by_cases none_ : n = 0#usize
    · cases Library.ok_inj ((congrArg ok (ite_eq_left none_)).symm.trans run)
      exact ⟨g', congrArg ok (ite_eq_left none_), is⟩
    have run := (congrArg ok (ite_eq_right none_)).symm.trans run
    rcases g with ⟨_ | _, _⟩ <;> rcases g' with ⟨_, _⟩ <;> cases is <;> cases Library.ok_inj run <;>
      exact ⟨_, congrArg ok (ite_eq_right none_), rfl⟩
  grow {_ g g'} := by
    rcases g with ⟨_ | _, _⟩ <;> rcases g' with ⟨_, _⟩ <;> rintro _ _ _ _ _ ⟨⟩ run <;> cases Library.ok_inj run <;>
      exact ⟨_, rfl, rfl⟩
  give_back is run := by cases Library.ok_inj run; exact ⟨_, rfl, is⟩

/-- So `anew` answers alike, and is not that heap. -/
theorem anew_alike : (∀ g, ∃ g', anew.clone g = ok g' ∧ g.1 = g'.1) ∧ ¬ Copies anew :=
  ⟨fun g => ⟨_, rfl, rfl⟩, fun copies => by cases Library.ok_inj (copies (0, 1))⟩

/-- A clone that is another allocator, with nothing left. -/
def another : core.clone.Clone (Nat × Nat) := { clone := fun _ => ok (0, 0) }

/-- It does not answer alike: a table that the heap lets grow once more may not grow there. -/
theorem another_refuted {same : Nat × Nat → Nat × Nat → Prop} (alike : AnswerAlike counted same) :
    ¬ ∀ g, ∃ g', another.clone g = ok g' ∧ same g g' := by
  intro clones
  obtain ⟨_, is, same_⟩ := clones (1, 0)
  cases Library.ok_inj is
  obtain ⟨_, ran, -⟩ := alike.grow (table := ⟨alloc.vec.Vec.new Unit, 0#usize⟩) (places := 1#usize) same_ rfl
  cases Library.ok_inj ran

#print axioms counted_net_copies
#print axioms global_net_copies
#print axioms anew_alike
#print axioms another_refuted

end NetClone

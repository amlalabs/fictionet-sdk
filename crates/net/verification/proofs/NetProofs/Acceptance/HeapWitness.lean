import NetProofs.Acceptance.Heap
import StackProofs.Lemmas.SameVec

/-! # The promise of a heap can be kept, whatever the heap refuses

`Keeps` asks nothing that no heap can do: here is a heap for every choice of the requests to refuse.
The choice may look at all that was asked before, so equal requests may be answered differently. Nor does `Grows`:
`counted` lets a table grow for a time, and then no more. And every heap has a twin that keeps a record of what it refuses
(`recorded`), so there is a record to read for each answer a heap can give. -/

open Aeneas Aeneas.Std Result
open SameVec

set_option autoImplicit false

namespace NetAccept

/-- The heap that refuses a request when `refuses` says so of the log. Its state is the log. -/
def heapThat (refuses : List Event → Bool) : fictionet_net.iface.heap.Heap (List Event) Unit where
  LATER := ok true
  places := fun {T} _ log n value =>
    ok (if refuses log then (none, log ++ [.refused]) else (some (same value n), log ++ [.granted T n]))
  room := fun {T} log n =>
    ok (if refuses log then (none, log ++ [.refused]) else (some ⟨alloc.vec.Vec.new T, n⟩, log ++ [.granted T n]))
  grow := fun log table _ => ok (false, log, table)
  give_back := fun log held => ok (log ++ [.back held])

theorem heapThat_keeps (refuses : List Event → Bool) : Keeps (heapThat refuses) id where
  places _ _ log n value := by
    cases no : refuses log
    · exact .inl ⟨same value n, _, by simp [heapThat, no], same_val value n, rfl⟩
    · exact .inr ⟨_, by simp [heapThat, no], rfl⟩
  room log n := by
    cases no : refuses log
    · exact .inl ⟨_, by simp [heapThat, no], rfl⟩
    · exact .inr ⟨_, by simp [heapThat, no], rfl⟩
  give_back _ _ := ⟨_, rfl, rfl⟩

/-- The heap that grants as many requests as the first number of its state says, and every one for no places. The second
counts what it refused. -/
def counted : fictionet_net.iface.heap.Heap (Nat × Nat) Unit where
  LATER := ok true
  places := fun _ g n value => ok (if n = 0#usize then (some (same value n), g) else match g with
    | (left + 1, refused) => (some (same value n), left, refused)
    | (0, refused) => (none, 0, refused + 1))
  room := fun {T} g n => ok (match g with
    | (left + 1, refused) => (some ⟨alloc.vec.Vec.new T, n⟩, left, refused)
    | (0, refused) => (none, 0, refused + 1))
  grow := fun g table places => ok (match g with
    | (left + 1, refused) => (true, (left, refused), { table with size := places })
    | (0, refused) => (false, (0, refused + 1), table))
  give_back := fun g _ => ok g

theorem counted_grows : Grows counted where
  later := ⟨true, rfl⟩
  nothing _ _ _ _ _ value := ⟨same value 0#usize, rfl⟩
  places _ _ g n value := by
    by_cases none_ : n = 0#usize
    · exact ⟨some (same value n), g, congrArg ok (ite_eq_left none_), by rintro _ ⟨⟩; exact same_val value n⟩
    rcases g with ⟨_ | _, _⟩
    · exact ⟨none, _, congrArg ok (ite_eq_right none_), nofun⟩
    · exact ⟨some (same value n), _, congrArg ok (ite_eq_right none_), by rintro _ ⟨⟩; exact same_val value n⟩
  grow
    | (0, _), table, _ => ⟨false, _, table, rfl, rfl, nofun, fun _ => rfl⟩
    | (_ + 1, _), _, _ => ⟨true, _, _, rfl, rfl, fun _ => le_rfl, nofun⟩
  give_back g _ := ⟨g, rfl⟩

theorem counted_counts : CountsRefusals counted (·.2) where
  places {_ _ g _ n} _ _ run := by
    have run := Library.ok_inj run
    split at run
    · cases run; rfl
    · rcases g with ⟨_ | _, _⟩ <;> cases run <;> rfl
  grow {_ g} _ _ _ _ _ run := by rcases g with ⟨_ | _, _⟩ <;> cases Library.ok_inj run <;> rfl
  give_back run := by cases Library.ok_inj run; rfl

/-- `heap` with a record of its refusals beside its state. -/
def recorded {G A : Type} (heap : fictionet_net.iface.heap.Heap G A) :
    fictionet_net.iface.heap.Heap (G × List Machines.Storage.Refusal) A where
  LATER := heap.LATER
  places clone g n value := do
    let (answer, g') ← heap.places clone g.1 n value
    ok (answer, g', g.2 ++ if answer.isNone then [⟨0, n.val⟩] else [])
  room g n := do
    let (answer, g') ← heap.room g.1 n
    ok (answer, g', g.2 ++ if answer.isNone then [⟨0, n.val⟩] else [])
  grow g table places := do
    let (grown, g', table') ← heap.grow g.1 table places
    ok (grown, (g', g.2 ++ if grown then [] else [⟨table.written.len.val, places.val⟩]), table')
  give_back g held := do
    let g' ← heap.give_back g.1 held
    ok (g', g.2)

section recorded

variable {G A T : Type} {heap : fictionet_net.iface.heap.Heap G A} {g : G × List Machines.Storage.Refusal}

private theorem bind_gives {α β : Type} (x : Result α) {f : α → Result β} {g : β → Result α}
    (gives : ∀ a, (f a >>= g) = ok a) : ((x >>= f) >>= g) = x := by
  rw [bind_assoc, funext gives]
  exact bind_pure x

/-! It gives each request the answer that `heap` gives, and leaves the state of `heap` that `heap` leaves. -/

theorem recorded_places (clone : core.clone.Clone T) (n : Usize) (value : T) :
    (do let (answer, g') ← (recorded heap).places clone g n value; ok (answer, g'.1)) = heap.places clone g.1 n value :=
  bind_gives _ fun _ => bind_tc_ok _ _

theorem recorded_grow (table : fictionet_block.table.Table T A) (places : Usize) :
    (do let (grown, g', table') ← (recorded heap).grow g table places; ok (grown, g'.1, table')) = heap.grow g.1 table places :=
  bind_gives _ fun _ => bind_tc_ok _ _

theorem recorded_give_back (held : T) :
    (do let g' ← (recorded heap).give_back g held; ok g'.1) = heap.give_back g.1 held :=
  bind_gives _ fun _ => bind_tc_ok _ _

theorem recorded_records (heap : fictionet_net.iface.heap.Heap G A) : RecordsRefusals (recorded heap) (·.2) where
  places run := by
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  grow run := by
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  give_back run := by
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl

/-- A network grows from it if it does from `heap`. -/
theorem recorded_grows (grows : Grows heap) : Grows (recorded heap) where
  later := grows.later
  nothing gives _ clone copies g value :=
    have ⟨block, run⟩ := grows.nothing gives clone copies g.1 value
    ⟨block, thenOk run (by simp)⟩
  places clone copies g n value :=
    have ⟨answer, _, run, is⟩ := grows.places clone copies g.1 n value
    ⟨answer, _, thenOk run rfl, is⟩
  grow g table places :=
    have ⟨grown, _, table', run, is⟩ := grows.grow g.1 table places
    ⟨grown, _, table', thenOk run rfl, is⟩
  give_back g held :=
    have ⟨_, run⟩ := grows.give_back g.1 held
    ⟨_, thenOk run rfl⟩

end recorded

/-- The heap that says it has nothing to give later. -/
def shut {G A : Type} (heap : fictionet_net.iface.heap.Heap G A) : fictionet_net.iface.heap.Heap G A :=
  { heap with LATER := ok false }

theorem shut_grows {G A : Type} {heap : fictionet_net.iface.heap.Heap G A} (grows : Grows heap) : Grows (shut heap) where
  later := ⟨false, rfl⟩
  nothing gives := nomatch Library.ok_inj (gives : ok false = ok true)
  places := grows.places
  grow := grows.grow
  give_back := grows.give_back

theorem shut_counts {G A : Type} {heap : fictionet_net.iface.heap.Heap G A} {refusals : G → Nat}
    (counts : CountsRefusals heap refusals) : CountsRefusals (shut heap) refusals where
  places := counts.places
  grow := counts.grow
  give_back := counts.give_back

end NetAccept

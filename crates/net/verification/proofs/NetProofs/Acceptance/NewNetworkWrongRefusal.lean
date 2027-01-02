import NetProofs.Acceptance.HeapTable
import NetProofs.Acceptance.HeapWitness
import NetProofs.Acceptance.Sample

/-! # Builders that take a refusal of the heap wrongly are refused

Each asks for memory of its own before it runs the program's `build`. The heaps here are the ones of
`HeapWitness.lean`, that refuse the requests a test chooses. -/

open Aeneas Aeneas.Std Result fictionet_core
open SameVec

set_option autoImplicit false

namespace NetAccept

/-- What the statement says of a run on a heap that refuses what `refuses` says, on a device that is served. -/
private theorem on_heapThat {make : Makers.{1}} (meets : NewNetworkMeets make) (refuses : List Event → Bool) :
    Builds (quiet (bareCaps 1500#usize)) (noHeap_grows Unit) id (plain false) few (bareCaps 1500#usize) [] ((), (), ()) false ⟨0#u64⟩
      (make.build (quiet (bareCaps 1500#usize)) (heapThat refuses) (noHeap Unit) (plain false) [] ((), (), ()) false ⟨0#u64⟩) :=
  meets.build _ _ _ (heapThat_keeps refuses) _ (noHeap_grows Unit) _ _ _ _ _ rfl _

/-- One block was granted, one refused, and nothing came back. -/
private theorem none_back {T : Type} {n : Usize} : ∀ {came}, Returned [.granted T n, .refused] came → came = 0
  | _, .granted (.refused .nil) => rfl

/-- It asks for two octets one by one. When the second is refused, the first stays where it is. -/
def keepsFirst : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, h) ← heap.room (T := U8) h 1#usize
      let (second, h) ← heap.room (T := U8) h 1#usize
      match second with
      | none => ok (.Err .Allocation, h, device)
      | some _ => calls.build driver heap later b h g device now }

theorem keepsFirst_refuted : ¬ NewNetworkMeets keepsFirst := by
  intro meets
  obtain ⟨_, _, events, run, logged, right, -⟩ := on_heapThat meets (fun log => log.length == 1)
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [keepsFirst, heapThat] using run
  obtain rfl : _ = events := logged
  exact Multiset.cons_ne_zero (none_back right.2.2.2.2)

/-- It asks for the link's two tables of neighbours. When the second is refused, the first stays where it is. -/
def keepsNeighbours : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, h) ← heap.places fictionet_layer_link.Neighbour.Insts.CoreCloneClone h 3#usize
        fictionet_layer_link.NO_NEIGHBOUR
      let (second, h) ← heap.places fictionet_layer_link.nd.Neighbour6.Insts.CoreCloneClone h 3#usize
        fictionet_layer_link.nd.NO_NEIGHBOUR6
      match second with
      | none => ok (.Err .Allocation, h, device)
      | some _ => calls.build driver heap later b h g device now }

theorem keepsNeighbours_refuted : ¬ NewNetworkMeets keepsNeighbours := by
  intro meets
  obtain ⟨_, _, events, run, logged, right, -⟩ := on_heapThat meets (fun log => log.length == 1)
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [keepsNeighbours, heapThat] using run
  obtain rfl : _ = events := logged
  exact Multiset.cons_ne_zero (none_back right.2.2.2.2)

/-! ### Something else comes back -/

/-- It asks for two octets one by one. When the second is refused, it gives back `other` for the first. -/
def givesInstead (other : alloc.vec.Vec U8) : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, h) ← heap.room (T := U8) h 1#usize
      let (second, h) ← heap.room (T := U8) h 1#usize
      match second with
      | none => do
        let h ← heap.give_back h other
        ok (.Err .Allocation, h, device)
      | some _ => calls.build driver heap later b h g device now }

/-- A vector of another length does not stand for the block granted. -/
private theorem givesInstead_refuted {other : alloc.vec.Vec U8} (length : other.len ≠ 1#usize) :
    ¬ NewNetworkMeets (givesInstead other) := by
  intro meets
  obtain ⟨_, _, events, run, logged, right, -⟩ := on_heapThat meets (fun log => log.length == 1)
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [givesInstead, heapThat] using run
  obtain rfl : _ = events := logged
  have one : ∀ {came}, Returned [.granted U8 1#usize, .refused, .back other] came → Owns other came
    | _, .granted (.refused (.back owns .nil)) => by simpa using owns
  exact length (one right.2.2.2.2).octets

/-- An empty vector, and the octet is lost. -/
theorem losesFirst_refuted : ¬ NewNetworkMeets (givesInstead (alloc.vec.Vec.new U8)) :=
  givesInstead_refuted (by decide)

/-- A block of two octets, where one was granted. -/
theorem givesLonger_refuted : ¬ NewNetworkMeets (givesInstead (same 0#u8 2#usize)) :=
  givesInstead_refuted ((same_len 0#u8 2#usize).trans_ne (by decide))

/-- It asks for a table of one row and for the row's octet. When the next request is refused, it gives back the table,
whose row has lost its octet. -/
def losesRowsBlock : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, h) ← heap.room (T := alloc.vec.Vec U8) h 1#usize
      let (_, h) ← heap.room (T := U8) h 1#usize
      let (third, h) ← heap.room (T := U8) h 1#usize
      match third with
      | none => do
        let h ← heap.give_back h (same (alloc.vec.Vec.new U8) 1#usize)
        ok (.Err .Allocation, h, device)
      | some _ => calls.build driver heap later b h g device now }

theorem losesRowsBlock_refuted : ¬ NewNetworkMeets losesRowsBlock := by
  intro meets
  obtain ⟨_, _, events, run, logged, right, -⟩ := on_heapThat meets (fun log => log.length == 2)
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [losesRowsBlock, heapThat] using run
  obtain rfl : _ = events := logged
  have table : ∀ {held : alloc.vec.Vec (alloc.vec.Vec U8)} {came},
      Returned [.granted (alloc.vec.Vec U8) 1#usize, .granted U8 1#usize, .refused, .back held] came → Owns held came
    | _, _, .granted (.granted (.refused (.back owns .nil))) => by simpa using owns
  have := (table right.2.2.2.2).rows (.new U8) (by simp [same_val])
  exact absurd this (by decide)

/-- It tells a refusal of the heap as one of the stack. -/
def blamesStack : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (first, h) ← heap.room (T := U8) h 1#usize
      match first with
      | none => ok (.Err .ArenasRefused, h, device)
      | some _ => calls.build driver heap later b h g device now }

theorem blamesStack_refuted : ¬ NewNetworkMeets blamesStack := by
  intro meets
  obtain ⟨_, _, _, run, -, right, -⟩ := on_heapThat meets (fun _ => true)
  obtain ⟨rfl, -⟩ : _ ∧ _ := by simpa [blamesStack, heapThat] using run
  exact right.2.2.2.1 few_good.numbered

#print axioms keepsFirst_refuted
#print axioms keepsNeighbours_refuted
#print axioms losesFirst_refuted
#print axioms givesLonger_refuted
#print axioms losesRowsBlock_refuted
#print axioms blamesStack_refuted

end NetAccept

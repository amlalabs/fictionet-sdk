import NetProofs.Acceptance.Heap
import StackProofs.Lemmas.SameVec

/-! # The promise of a heap can be kept, whatever the heap refuses

`Keeps` asks nothing that no heap can do: here is a heap for every choice of the requests to refuse.
The choice may look at all that was asked before, so equal requests may be answered differently. -/

open Aeneas Aeneas.Std Result
open SameVec

set_option autoImplicit false

namespace NetAccept

/-- The heap that refuses a request when `refuses` says so of the log. Its state is the log. -/
def heapThat (refuses : List Event → Bool) : fictionet_net.iface.heap.Heap (List Event) Unit where
  places := fun {T} _ log n value =>
    ok (if refuses log then (none, log ++ [.refused]) else (some (same value n), log ++ [.granted T n]))
  room := fun {T} log n =>
    ok (if refuses log then (none, log ++ [.refused]) else (some ⟨alloc.vec.Vec.new T, n⟩, log ++ [.granted T n]))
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

end NetAccept

module

public import FictionetCore.Groups.queue_Queue

@[expose] public section

/-! # `Queue::pop` of an empty queue, the one place proofs read it

`Queue::pop` of a queue whose count is `0` answers nothing and the queue as
it was (`pop_empty_eq`); so a pop that answered an item was of a queue whose
count is not `0` (`pop_some_len_ne_zero`). What `pop` takes from a queue
that holds items is `QueueProofs.pop_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Queue

variable {T : Type} {N : Usize}

theorem pop_empty_eq (q : queue.Queue T N) (empty : q.len = 0#usize) :
    queue.Queue.pop q = ok (none, q) := by
  unfold queue.Queue.pop
  simp only [empty, ↓reduceIte]

theorem pop_some_len_ne_zero {q q' : queue.Queue T N} {item : T}
    (h : queue.Queue.pop q = ok (some item, q')) : q.len ≠ 0#usize := by
  intro empty
  rw [pop_empty_eq q empty] at h
  simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h

end CoreEffect.Queue

module

public import FictionetCore.Groups.queue_Queue

@[expose] public section

/-! # `Queue::is_empty`, the one place proofs read it

`Queue::is_empty` answers whether the queue's count is `0`.

`is_empty_eq` states the call. It is the only proof that unfolds
`queue.Queue.is_empty`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Queue

variable {T : Type} {N : Usize}

theorem is_empty_eq (q : queue.Queue T N) :
    queue.Queue.is_empty q = ok (decide (q.len = 0#usize)) := by
  unfold queue.Queue.is_empty
  rfl

end CoreEffect.Queue

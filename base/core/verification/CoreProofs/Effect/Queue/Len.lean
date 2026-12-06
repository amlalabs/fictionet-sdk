module

public import FictionetCore.Groups.queue_Queue

@[expose] public section

/-! # `Queue::len`, the one place proofs read it

`Queue::len` answers the queue's count.

`len_eq` states the call. It is the only proof that unfolds
`queue.Queue.impl.len`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Queue

variable {T : Type} {N : Usize}

theorem len_eq (q : queue.Queue T N) : queue.Queue.impl.len q = ok q.len := by
  unfold queue.Queue.impl.len
  rfl

end CoreEffect.Queue

import FictionetCore
import Queue

/-! # `Queue::len`, the one place proofs read it

`Queue::len` answers the queue's count: the length of the list it holds. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Queue

variable {T : Type} {N : Usize}

/-- The effect of `Queue::len`: the queue's count. -/
theorem len_eq (q : fictionet_core.queue.Queue T N) :
    fictionet_core.queue.Queue.impl.len q = ok q.len := rfl

/-- On a queue holding `xs`, the count is the length of `xs`. -/
theorem len_val (q : fictionet_core.queue.Queue T N) (xs : List T) (h : QueueProofs.Holds q xs) :
    q.len.val = xs.length := h.1

end DnsEffect.Queue

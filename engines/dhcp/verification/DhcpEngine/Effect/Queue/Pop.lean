import FictionetCore.Groups.queue_Queue
import DhcpEngine.Effect.Result
import FictionetCore.Groups.queue_Queue_back
import FictionetCore.Groups.queue_Queue_impl_len
import FictionetCore.Groups.queue_Queue_pop

/-! # `Queue::pop` on an empty queue

Form: one equation lemma (`pop_empty_eq`), since the call always answers.

Core's `QueueProofs.pop_spec` gives what `pop` takes out and what the queue
then holds; DHCP proofs read `pop` through it. The one fact it does not
state, which `Client::drain`'s empty case needs, is that a pop of an empty
queue hands back the queue unchanged: `pop_empty_eq`, the only DHCP proof
that unfolds `fictionet_core.queue.Queue.pop`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace DhcpEffect

/-- `Queue::pop` of an empty queue answers nothing and the queue as it was. -/
theorem pop_empty_eq {T : Type _} {N : Usize} (q : queue.Queue T N) (hl : q.len = 0#usize) :
    queue.Queue.pop q = ok (none, q) := by
  unfold queue.Queue.pop
  simp only [hl, ↓reduceIte]

end DhcpEffect

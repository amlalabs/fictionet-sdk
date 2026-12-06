import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind

/-! # `Queue::push`, read by name

`QueueProofs.push_spec` states what `push` leaves as a disjunction of two
conjunctions. `Pushed` names the two cases and their facts (`mk_iff` gives
the spec's form), so the resolver proofs read a push by name: `push_named`
for a push still to be made, `push_holds` for one that had room. A queue
holds at most its capacity (`holds_cap`). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Queue

variable {T : Type} {N : Usize}

/-- What `push` of `item` onto the queue `q` holding `xs` answered (`r`) and
left (`q'`): the item stored behind the others, or, on a full queue, handed
back with the queue as it was. -/
@[mk_iff pushed_iff]
inductive Pushed (q : fictionet_core.queue.Queue T N) (xs : List T) (item : T)
    (r : core.result.Result Unit T) (q' : fictionet_core.queue.Queue T N) : Prop
  | stored (room : xs.length < N.val) (ok_r : r = .Ok ()) (holds : QueueProofs.Holds q' (xs ++ [item]))
  | full (full : N.val ≤ xs.length) (err_r : r = .Err item) (same : q' = q)

/-- What `push` of `item` onto the queue `q` holding `xs` did, by name. -/
structure PushOut (q : fictionet_core.queue.Queue T N) (xs : List T) (item : T) : Type where
  r : core.result.Result Unit T
  q' : fictionet_core.queue.Queue T N
  run : fictionet_core.queue.Queue.push q item = ok (r, q')
  pushed : Pushed q xs item r q'

/-- `QueueProofs.push_spec`, its cases named. -/
theorem push_named (q : fictionet_core.queue.Queue T N) (xs : List T)
    (h : QueueProofs.Holds q xs) (item : T) : Nonempty (PushOut q xs item) := by
  obtain ⟨r, q', hrun, hp⟩ := QueueProofs.push_spec q xs h item
  exact ⟨{ r := r, q' := q', run := hrun, pushed := (pushed_iff q xs item r q').mpr hp }⟩

/-- A queue holds at most `N` items. -/
theorem holds_cap {q : fictionet_core.queue.Queue T N} {zs : List T}
    (hh : QueueProofs.Holds q zs) : zs.length ≤ N.val := by
  obtain ⟨-, cap, -⟩ := hh
  exact cap

/-- Putting an item back on a queue that had room for it. -/
theorem push_holds {q1 q2 : fictionet_core.queue.Queue T N} {x : T}
    {u : core.result.Result Unit T} {rest : List T} (hh : QueueProofs.Holds q1 rest)
    (hroom : rest.length < N.val) (hpush : fictionet_core.queue.Queue.push q1 x = ok (u, q2)) :
    QueueProofs.Holds q2 (rest ++ [x]) := by
  obtain ⟨po⟩ := push_named q1 rest hh x
  have hrun := po.run
  rw [hpush] at hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hrun)
  cases po.pushed with
  | stored _ _ holds => exact holds
  | full full _ _ => omega

end DnsEffect.Queue

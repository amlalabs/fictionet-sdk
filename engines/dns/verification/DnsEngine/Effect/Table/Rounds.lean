import Queue
import DnsEngine.Effect.Lib.Bind

/-! # One round of the queue loops of `table`

`table::drop_where` and `table::queue_any` both take an item out of the queue
with `Queue::pop`, may put it back with `Queue::push`, and count down the
rounds left. These are the queue facts both walks read: what `pop` took from
a queue holding `zs`, that `push` had room, and the count after a round. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Table

variable {T : Type} {N : Usize}

/-- The rounds left before one round: one more than after it. -/
theorem pred_val {left left1 : Usize} (more : left > 0#usize)
    (next : left - 1#usize = ok left1) : left.val = left1.val + 1 := by
  obtain ⟨c, hc, hv⟩ := DnsEffect.Lib.ok_of_spec
    (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
  rw [next] at hc
  obtain rfl := DnsEffect.Lib.ok_inj hc
  simp at hv; scalar_tac

/-- Taking an item out of a queue holding `zs`: there was none only when
`zs` is empty. -/
theorem pop_none {q q1 : fictionet_core.queue.Queue T N} {zs : List T}
    (hh : QueueProofs.Holds q zs) (hpop : fictionet_core.queue.Queue.pop q = ok (none, q1))
    (hne : 0 < zs.length) : False := by
  obtain ⟨q', hpop', _⟩ := QueueProofs.pop_spec q zs hh
  rw [hpop] at hpop'
  cases zs with
  | nil => simp at hne
  | cons x rest => cases (Prod.mk.inj (DnsEffect.Lib.ok_inj hpop')).1

/-- Taking item `x` out of a queue holding `zs`: `zs` starts with `x`, and the
queue holds the rest. -/
theorem pop_some {q q1 : fictionet_core.queue.Queue T N} {x : T} {zs : List T}
    (hh : QueueProofs.Holds q zs) (hpop : fictionet_core.queue.Queue.pop q = ok (some x, q1)) :
    ∃ rest, zs = x :: rest ∧ QueueProofs.Holds q1 rest := by
  obtain ⟨q', hpop', hh'⟩ := QueueProofs.pop_spec q zs hh
  rw [hpop] at hpop'
  obtain ⟨hx, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hpop')
  cases zs with
  | nil => cases hx
  | cons y rest =>
    obtain rfl := Option.some.inj hx
    exact ⟨rest, rfl, hh'⟩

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
  obtain ⟨u', q2', hpush', hcase⟩ := QueueProofs.push_spec q1 rest hh x
  rw [hpush] at hpush'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hpush')
  rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
  · exact h
  · omega

end DnsEffect.Table

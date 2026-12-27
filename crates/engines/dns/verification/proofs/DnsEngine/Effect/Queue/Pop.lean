import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind

/-! # `Queue::pop`, read by name

`QueueProofs.pop_spec` states what `pop` takes from a queue holding a list.
`pop_some` and `pop_none` read a run of `pop` against it: an item came off
the front and the queue holds the rest, or the list was empty. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Queue

variable {T : Type} {N : Usize}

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

end DnsEffect.Queue

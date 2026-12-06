import FictionetEngineDns
import Queue
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Queue.Push

/-! # `Dns::enqueue`, the one place proofs read it

`Dns::enqueue` pushes one output on the output queue; a full queue hands the
output back and stays as it was. Every other part of the resolver is kept.

`enqueue_effect` states a call; `enqueue_frame` says it changes the output
queue only. It is the only proof that unfolds `Dns.enqueue`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord

set_option autoImplicit false

namespace DnsEffect.Dns

variable {L S A C Q P X : Usize}

/-- The effect of `Dns::enqueue`: the output queue after `Queue::push`, every
other part kept. -/
theorem enqueue_effect (s s' : Dns L S A C Q P X) (o : Queued) :
    Dns.enqueue s o = ok s' ↔
      ∃ r q, fictionet_core.queue.Queue.push s.output o = ok (r, q) ∧
        s' = { s with output := q } := by
  unfold Dns.enqueue
  constructor
  · intro h
    obtain ⟨⟨r, q⟩, hp, h2⟩ := DnsEffect.Lib.bind_ok_inv h
    change (ok { s with output := q } : Result _) = ok s' at h2
    rw [ok.injEq] at h2; exact ⟨r, q, hp, h2.symm⟩
  · rintro ⟨r, q, hp, rfl⟩
    rw [hp, bind_ok]; rfl

/-- `Dns::enqueue` changes the output queue only. -/
theorem enqueue_frame {s s' : Dns L S A C Q P X} {o : Queued} (h : Dns.enqueue s o = ok s') :
    ∀ p, p ∉ [Part.output] → p.Same s s' := by
  obtain ⟨r, q, -, rfl⟩ := (enqueue_effect s s' o).mp h
  dns_same

/-- On an output queue holding `xs` with room, `Dns::enqueue` appends the output. -/
theorem enqueue_room (s : Dns L S A C Q P X) (o : Queued) (xs : List Queued)
    (hh : QueueProofs.Holds s.output xs) (room : xs.length < Q.val) :
    ∃ q, Dns.enqueue s o = ok { s with output := q } ∧ QueueProofs.Holds q (xs ++ [o]) := by
  obtain ⟨po⟩ := DnsEffect.Queue.push_named s.output xs hh o
  cases po.pushed with
  | stored _ _ held => exact ⟨po.q', (enqueue_effect s _ o).mpr ⟨po.r, po.q', po.run, rfl⟩, held⟩
  | full full _ _ => omega

/-- On a full output queue, `Dns::enqueue` changes nothing. -/
theorem enqueue_full (s : Dns L S A C Q P X) (o : Queued) (xs : List Queued)
    (hh : QueueProofs.Holds s.output xs) (full : Q.val ≤ xs.length) :
    Dns.enqueue s o = ok s := by
  obtain ⟨po⟩ := DnsEffect.Queue.push_named s.output xs hh o
  cases po.pushed with
  | stored room _ _ => omega
  | full _ _ same => exact (enqueue_effect s _ o).mpr ⟨po.r, po.q', po.run, by rw [same]⟩

end DnsEffect.Dns

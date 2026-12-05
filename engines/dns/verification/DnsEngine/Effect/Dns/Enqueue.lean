import FictionetEngineDns
import Queue
import DnsEngine.Record.Resolver

/-! # `Dns::enqueue`, the one place proofs read it

`Dns::enqueue` pushes one output on the output queue; a full queue hands the
output back and stays as it was. Every other part of the resolver is kept. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord

set_option autoImplicit false

namespace DnsEffect.Dns

variable {L S A C Q P X : Usize}

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- The effect of `Dns::enqueue`: the output queue after `Queue::push`, every
other part kept. -/
theorem enqueue_effect (s s' : Dns L S A C Q P X) (o : Queued) :
    Dns.enqueue s o = ok s' ↔
      ∃ r q, fictionet_core.queue.Queue.push s.output o = ok (r, q) ∧
        s' = { s with output := q } := by
  unfold Dns.enqueue
  constructor
  · intro h
    obtain ⟨⟨r, q⟩, hp, h2⟩ := bind_ok_inv h
    change (ok { s with output := q } : Result _) = ok s' at h2
    rw [ok.injEq] at h2; exact ⟨r, q, hp, h2.symm⟩
  · rintro ⟨r, q, hp, rfl⟩
    rw [hp, bind_ok]; rfl

/-- `Dns::enqueue` changes the output queue only. -/
theorem enqueue_frame {s s' : Dns L S A C Q P X} {o : Queued} (h : Dns.enqueue s o = ok s') :
    ∀ p, p ∉ [DnsPart.output] → p.Same s s' := by
  obtain ⟨r, q, -, rfl⟩ := (enqueue_effect s s' o).mp h
  dns_same

/-- On an output queue holding `xs` with room, `Dns::enqueue` appends the output. -/
theorem enqueue_room (s : Dns L S A C Q P X) (o : Queued) (xs : List Queued)
    (hh : QueueProofs.Holds s.output xs) (room : xs.length < Q.val) :
    ∃ q, Dns.enqueue s o = ok { s with output := q } ∧ QueueProofs.Holds q (xs ++ [o]) := by
  obtain ⟨r, q, hp, hcase⟩ := QueueProofs.push_spec s.output xs hh o
  rcases hcase with ⟨_, _, held⟩ | ⟨full, _, _⟩
  · exact ⟨q, (enqueue_effect s _ o).mpr ⟨r, q, hp, rfl⟩, held⟩
  · omega

/-- On a full output queue, `Dns::enqueue` changes nothing. -/
theorem enqueue_full (s : Dns L S A C Q P X) (o : Queued) (xs : List Queued)
    (hh : QueueProofs.Holds s.output xs) (full : Q.val ≤ xs.length) :
    Dns.enqueue s o = ok s := by
  obtain ⟨r, q, hp, hcase⟩ := QueueProofs.push_spec s.output xs hh o
  rcases hcase with ⟨room, _, _⟩ | ⟨_, _, rfl⟩
  · omega
  · exact (enqueue_effect s _ o).mpr ⟨r, s.output, hp, rfl⟩

end DnsEffect.Dns

import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # Helpers for the tick effect files

* `l2_index_mut`: `index_mut_usize` on an array answers the element and the
  write back.
* `l2_enqueue_with`: `Dns::enqueue` changes the output queue only (the
  resolver's frame of the one call the tick steps end with). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord

set_option autoImplicit false

namespace DnsEffect.Lib

/-- `index_mut_usize` answers the element `index_usize` reads and the write
back. -/
theorem l2_index_mut {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) :
    Array.index_mut_usize a i = ok (x, Std.Array.set a i) := by
  simp [Array.index_mut_usize, h]

variable {L S A C Q P X : Usize}

/-- `Dns::enqueue` answers the resolver with a new output queue and every
other field kept. -/
theorem l2_enqueue_with {s s' : Dns L S A C Q P X} {x : Queued} (h : Dns.enqueue s x = ok s') :
    ∃ q, s' = { s with output := q } := by
  unfold Dns.enqueue at h
  obtain ⟨⟨u, q⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  exact ⟨q, (ok_inj h).symm⟩

/-- `Dns::enqueue` changes the output queue only. -/
theorem l2_enqueue_same {s s' : Dns L S A C Q P X} {x : Queued} (h : Dns.enqueue s x = ok s') :
    ∀ p, p ∉ [Part.output] → p.Same s s' := by
  obtain ⟨q, rfl⟩ := l2_enqueue_with h
  dns_same

/-- Two frames in a row: the parts neither step changes are kept. -/
theorem l2_same_trans {s1 s2 s3 : Dns L S A C Q P X} {l1 l2 l : List Part}
    (h1 : ∀ p, p ∉ l1 → p.Same s1 s2) (h2 : ∀ p, p ∉ l2 → p.Same s2 s3)
    (hl : ∀ p, p ∈ l1 ∨ p ∈ l2 → p ∈ l) : ∀ p, p ∉ l → p.Same s1 s3 :=
  fun p hp => Part.Same.trans (h1 p (fun h => hp (hl p (.inl h))))
    (h2 p (fun h => hp (hl p (.inr h))))

end DnsEffect.Lib

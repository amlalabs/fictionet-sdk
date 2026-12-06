import FictionetEngineDns
import DnsEngine.Record.Resolver

/-! # Helpers for the tick effect files

* `l2_index_mut`: `index_mut_usize` on an array answers the element and the
  write back.
* `l2_same_trans`: two frames in a row make one. -/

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

/-- Two frames in a row: the parts neither step changes are kept. -/
theorem l2_same_trans {s1 s2 s3 : Dns L S A C Q P X} {l1 l2 l : List Part}
    (h1 : ∀ p, p ∉ l1 → p.Same s1 s2) (h2 : ∀ p, p ∉ l2 → p.Same s2 s3)
    (hl : ∀ p, p ∈ l1 ∨ p ∈ l2 → p ∈ l) : ∀ p, p ∉ l → p.Same s1 s3 :=
  fun p hp => Part.Same.trans (h1 p (fun h => hp (hl p (.inl h))))
    (h2 p (fun h => hp (hl p (.inr h))))

end DnsEffect.Lib

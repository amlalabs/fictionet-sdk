import FictionetEngineDns
import DnsEngine.Record.Resolver

/-! # Two frames in a row make one

A step made of two steps keeps every part neither of them changes:
`same_trans` joins the two `Same` frames into one over the parts either
changed. -/

open Aeneas Aeneas.Std fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolverRecord

variable {L S A C Q P X : Usize}

/-- Two frames in a row: the parts neither step changes are kept. -/
theorem same_trans {s1 s2 s3 : Dns L S A C Q P X} {l1 l2 l : List Part}
    (h1 : ∀ p, p ∉ l1 → p.Same s1 s2) (h2 : ∀ p, p ∉ l2 → p.Same s2 s3)
    (hl : ∀ p, p ∈ l1 ∨ p ∈ l2 → p ∈ l) : ∀ p, p ∉ l → p.Same s1 s3 :=
  fun p hp => Part.Same.trans (h1 p (fun h => hp (hl p (.inl h))))
    (h2 p (fun h => hp (hl p (.inr h))))

end DnsResolverRecord

import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::entropy`, the one place proofs read it

`entropy` stores a draw (a query ID and a source port) when the resolver
holds none; with a draw already held it changes nothing.
`dns_entropy_effect` states a run as `DnsEntropyRun`; it is the only proof
that unfolds `Dns.entropy`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `entropy` with draw `(id, port)` did: stored it when no
draw was held, or kept the resolver as it was. -/
inductive DnsEntropyRun (s : Dns L S A C Q P X) (id port : U16) : Dns L S A C Q P X → Prop
  | drawn (empty : s.draw = none) : DnsEntropyRun s id port { s with draw := some (id, port) }
  | held {d : U16 × U16} (full : s.draw = some d) : DnsEntropyRun s id port s

private theorem dns_entropy_of_run {s s' : Dns L S A C Q P X} {id port : U16}
    (run : DnsEntropyRun s id port s') : Dns.entropy s id port = ok s' := by
  cases run with
  | drawn empty => unfold Dns.entropy; simp only [empty]
  | held full => unfold Dns.entropy; simp only [full]

private theorem dns_entropy_run_of {s s' : Dns L S A C Q P X} {id port : U16}
    (h : Dns.entropy s id port = ok s') : DnsEntropyRun s id port s' := by
  unfold Dns.entropy at h
  cases hd : s.draw with
  | none =>
    simp only [hd] at h
    rw [← ok_inj h]
    exact .drawn hd
  | some d =>
    simp only [hd] at h
    rw [← ok_inj h]
    exact .held hd

/-- The effect lemma of `Dns::entropy`. -/
theorem dns_entropy_effect (s s' : Dns L S A C Q P X) (id port : U16) :
    Dns.entropy s id port = ok s' ↔ DnsEntropyRun s id port s' :=
  ⟨dns_entropy_run_of, dns_entropy_of_run⟩

/-- `entropy` changes the draw only. -/
theorem DnsEntropyRun.same {s s' : Dns L S A C Q P X} {id port : U16}
    (run : DnsEntropyRun s id port s') :
    ∀ p, p ∉ [DnsPart.draw] → p.Same s s' := by
  cases run with
  | drawn => dns_same
  | held => intro p _; exact DnsPart.Same.refl p s

end DnsEffect.Lib

import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::entropy`, the one place proofs read it

`entropy` stores a draw (a query ID, a source port, and case bits) when the
resolver holds none; with a draw already held it changes nothing.
`dns_entropy_effect` states a run as `DnsEntropyRun`; it is the only proof
that unfolds `Dns.entropy`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `entropy` with draw `draw` did: stored it when no
draw was held, or kept the resolver as it was. -/
inductive DnsEntropyRun (s : Dns L S A C Q P X) (draw : Draw) : Dns L S A C Q P X → Prop
  | drawn (empty : s.draw = none) : DnsEntropyRun s draw { s with draw := some draw }
  | held {d : Draw} (full : s.draw = some d) : DnsEntropyRun s draw s

private theorem dns_entropy_of_run {s s' : Dns L S A C Q P X} {draw : Draw}
    (run : DnsEntropyRun s draw s') : Dns.entropy s draw = ok s' := by
  cases run with
  | drawn empty => unfold Dns.entropy; simp only [empty]
  | held full => unfold Dns.entropy; simp only [full]

private theorem dns_entropy_run_of {s s' : Dns L S A C Q P X} {draw : Draw}
    (h : Dns.entropy s draw = ok s') : DnsEntropyRun s draw s' := by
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
theorem dns_entropy_effect (s s' : Dns L S A C Q P X) (draw : Draw) :
    Dns.entropy s draw = ok s' ↔ DnsEntropyRun s draw s' :=
  ⟨dns_entropy_run_of, dns_entropy_of_run⟩

/-- `entropy` changes the draw only. -/
theorem DnsEntropyRun.same {s s' : Dns L S A C Q P X} {draw : Draw}
    (run : DnsEntropyRun s draw s') :
    ∀ p, p ∉ [Part.draw] → p.Same s s' := by
  cases run with
  | drawn => dns_same
  | held => intro p _; exact Part.Same.refl p s

end DnsEffect.Lib

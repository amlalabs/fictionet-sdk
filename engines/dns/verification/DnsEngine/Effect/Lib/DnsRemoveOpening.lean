import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::remove_opening`, the one place proofs read it

`remove_opening` removes from the table of connections being opened the
row between `local` and `remote` (`table::remove` with the pair as the
test), and stores the table and its count back. `dns_remove_opening_effect`
states a run as `DnsRemoveOpeningRun`; it is the only proof that unfolds
`Dns.remove_opening`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- The test `remove_opening` removes by: the opening between `l` and `r`. -/
def removeOpeningKey (l r : Endpoint) : table.Between := table.Between.mk l r

/-- What a run of `remove_opening` did: `table::remove` on the openings,
stored back. -/
inductive DnsRemoveOpeningRun (s : Dns L S A C Q P X) (l r : Endpoint) :
    Dns L S A C Q P X → Prop
  | run {i : Usize} {a : Array Open C}
      (remove : table.remove Open.Insts.CoreMarkerCopy
        table.Between.Insts.Fictionet_engine_dnsTableTestOpen s.opening s.opening_count
        (removeOpeningKey l r) = ok (i, a)) :
      DnsRemoveOpeningRun s l r { s with opening_count := i, opening := a }

private theorem dns_remove_opening_of_run {s s' : Dns L S A C Q P X} {l r : Endpoint}
    (run : DnsRemoveOpeningRun s l r s') : Dns.remove_opening s l r = ok s' := by
  cases run with
  | run remove =>
    unfold removeOpeningKey at remove
    unfold Dns.remove_opening
    rw [remove]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair]

private theorem dns_remove_opening_run_of {s s' : Dns L S A C Q P X} {l r : Endpoint}
    (h : Dns.remove_opening s l r = ok s') : DnsRemoveOpeningRun s l r s' := by
  unfold Dns.remove_opening at h
  obtain ⟨⟨i, a⟩, remove, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact .run remove

/-- The effect lemma of `Dns::remove_opening`. -/
theorem dns_remove_opening_effect (s s' : Dns L S A C Q P X) (l r : Endpoint) :
    Dns.remove_opening s l r = ok s' ↔ DnsRemoveOpeningRun s l r s' :=
  ⟨dns_remove_opening_run_of, dns_remove_opening_of_run⟩

/-- `remove_opening` changes the openings and their count only. -/
theorem DnsRemoveOpeningRun.same {s s' : Dns L S A C Q P X} {l r : Endpoint}
    (run : DnsRemoveOpeningRun s l r s') :
    ∀ p, p ∉ [DnsPart.opening_count, DnsPart.opening] → p.Same s s' := by
  cases run with
  | run => dns_same

end DnsEffect.Lib

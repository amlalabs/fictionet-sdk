import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::established`, the one place proofs read it

`established` records a connection that has opened: when the table has
room and no connection with its key is open, the connection is stored at
the end of the table; either way the opening between its two ends is
removed (`remove_opening`). `dns_established_effect` states a run as
`DnsEstablishedRun`; it is the only proof that unfolds `Dns.established`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `established` on connection `c` did. -/
inductive DnsEstablishedRun (s : Dns L S A C Q P X) (c : Connection) : Dns L S A C Q P X → Prop
  /-- A new connection with room in the table: stored, then the opening
  removed. -/
  | added {a : Array Connection C} {i : Usize} {s' : Dns L S A C Q P X}
      (has : Dns.has_connection s c.key = ok false)
      (fits : s.connection_count < C)
      (store : Array.update s.connections s.connection_count c = ok a)
      (count : s.connection_count + 1#usize = ok i)
      (settle : Dns.remove_opening { s with connection_count := i, connections := a }
        c.local c.remote = ok s') :
      DnsEstablishedRun s c s'
  /-- A full table or a known key: the opening removed only. -/
  | kept {b : Bool} {s' : Dns L S A C Q P X}
      (has : Dns.has_connection s c.key = ok b)
      (no : ¬ s.connection_count < C ∨ b = true)
      (settle : Dns.remove_opening s c.local c.remote = ok s') :
      DnsEstablishedRun s c s'

private theorem dns_established_of_run {s s' : Dns L S A C Q P X} {c : Connection}
    (run : DnsEstablishedRun s c s') : Dns.established s c = ok s' := by
  cases run with
  | added has fits store count settle =>
    unfold Dns.established
    simp only [has, bind_ok, bind_tc_ok, fits, decide_true, Bool.false_eq_true,
      not_false_eq_true, Bool.and_self, ↓reduceIte, store, count, uncurry_apply_pair]
    exact settle
  | @kept b _ has no settle =>
    unfold Dns.established
    have hc : (decide (s.connection_count < C) && decide ¬ b = true) = false := by
      rcases no with h | h
      · simp only [h, decide_false, Bool.false_and]
      · simp only [h, not_true_eq_false, decide_false, Bool.and_false]
    simp only [has, bind_ok, bind_tc_ok, hc, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
    exact settle

private theorem dns_established_run_of {s s' : Dns L S A C Q P X} {c : Connection}
    (h : Dns.established s c = ok s') : DnsEstablishedRun s c s' := by
  unfold Dns.established at h
  obtain ⟨b, has, h⟩ := bind_ok_inv h
  by_cases fits : s.connection_count < C
  · cases b with
    | false =>
      simp only [fits, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte,
        Bool.false_eq_true, not_false_eq_true, decide_not] at h
      obtain ⟨⟨i, a⟩, hm, h⟩ := bind_ok_inv h
      obtain ⟨a1, store, hm⟩ := bind_ok_inv hm
      obtain ⟨i1, count, hm⟩ := bind_ok_inv hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hm)
      simp only [uncurry_apply_pair] at h
      exact .added has fits store count h
    | true =>
      simp only [fits, decide_true, Bool.true_and, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok, uncurry_apply_pair] at h
      exact .kept has (Or.inr rfl) h
  · simp only [fits, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok,
      bind_tc_ok, uncurry_apply_pair] at h
    exact .kept has (Or.inl fits) h

/-- The effect lemma of `Dns::established`. -/
theorem dns_established_effect (s s' : Dns L S A C Q P X) (c : Connection) :
    Dns.established s c = ok s' ↔ DnsEstablishedRun s c s' :=
  ⟨dns_established_run_of, dns_established_of_run⟩

end DnsEffect.Lib

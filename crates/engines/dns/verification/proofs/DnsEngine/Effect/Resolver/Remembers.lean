import DnsEngine.Effect.Lib.Returns
import DnsEngine.Top.Resolver.RoundTrip

/-! # `remember` returns

Its times are at most `LIMIT`, and so is the mean of two of them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

theorem remember_returns {rows : Slice round_trips.RoundTrip} {oldest : Usize} {time : U64}
    (few : oldest.val < rows.val.length) (means : ∀ pair ∈ rows.val, pair.mean.val ≤ 2 ^ 61)
    (short : time.val ≤ 2 ^ 61) (host : fictionet_core.addresses.Address)
    (server : fictionet_core.addresses.Endpoint) :
    round_trips.remember rows oldest host server time ⦃ oldest' rows' =>
      rows'.val.length = rows.val.length ∧ oldest'.val < rows'.val.length ∧
        ∀ pair ∈ rows'.val, pair.mean.val ≤ 2 ^ 61 ⦄ := by
  have kept (i : Nat) (new : round_trips.RoundTrip) (small : new.mean.val ≤ 2 ^ 61) :
      ∀ pair ∈ rows.val.set i new, pair.mean.val ≤ 2 ^ 61 := fun pair member =>
    (List.mem_or_eq_of_mem_set member).elim (means pair) (· ▸ small)
  obtain ⟨found, run, is_⟩ := place_ok rows host server
  refine after_run run ?_
  cases found with
  | none =>
    step as ⟨rows', rows'_⟩
    step as ⟨next, next_⟩
    have long : rows'.val.length = rows.val.length := by simp [rows'_]
    have small : ∀ pair ∈ rows'.val, pair.mean.val ≤ 2 ^ 61 := by
      rw [rows'_, Slice.set_val_eq]; exact kept _ _ short
    split
    · next inside => exact (WP.spec_ok _).2 ⟨long, by simpa using inside, small⟩
    · exact (WP.spec_ok _).2 ⟨long, by simp only [UScalar.ofNatCore_val_eq]; omega, small⟩
  | some i =>
    obtain ⟨pair, at_, -⟩ := is_
    have mean := means pair (List.mem_of_getElem? at_)
    simp only [(slice_index_iff _ _ _).2 at_, bind_ok]
    step as ⟨sum, sum_⟩
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 at_
    step as ⟨was, puts, was_, puts_⟩
    step as ⟨half, half_⟩
    exact ⟨by simp [puts_], by simpa [puts_] using few, by
      rw [puts_, Slice.set_val_eq]; exact kept _ _ (by simp only; omega)⟩

end DnsResolver

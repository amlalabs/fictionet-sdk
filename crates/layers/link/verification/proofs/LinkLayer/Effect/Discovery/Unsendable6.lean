import LinkLayer.Lemmas.ResCap.Helpers

/-! # `discovery::Link::unsendable6`, the one place proofs read it

A solicitation that no address can send and no address test will: its lookup ends, unless IP has no room for
the notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerResCap

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Row `row` wants a solicitation and its last went `RetransTimer` ago, but the host has no address to send it
from and tests none. -/
structure Unsendable (s : lm.State) (now : U64) (row : nd.Neighbour6) : Prop where
  wants : row.want_ns ≠ .Nothing
  source : nd.Nd.assigned_source lm.mem s.nd = ok 0#u128
  untested : nd.Nd.has_tentative lm.mem s.nd = ok false
  spaced : discovery.Link.ns_ready lm.mem s row.ns_spaced_from now = ok true

/-- Only the own addresses, `RetransTimer` and the row matter. -/
theorem Unsendable.of_same {s s' : lm.State} {now : U64} {row : nd.Neighbour6} (unsendable : Unsendable s now row)
    (own : s'.nd.own = s.nd.own) (len : s'.nd.own_len = s.nd.own_len) (retrans : s'.nd.retrans_ms = s.nd.retrans_ms) :
    Unsendable s' now row := by
  obtain ⟨wants, source, untested, spaced⟩ := unsendable
  refine ⟨wants, ?_, ?_, ?_⟩
  · simpa only [nd.Nd.assigned_source, nd.Nd.owned, own, len] using source
  · simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using untested
  · simpa only [discovery.Link.ns_ready, retrans] using spaced

/-- The effect relation of `discovery::Link::unsendable6` on row `row` at `place`. -/
inductive Unsendable6Run (s : lm.State) (now : U64) (place : Usize) (row : nd.Neighbour6) : lm.State → Prop
  | stays (sendable : ¬ Unsendable s now row) : Unsendable6Run s now place row s
  | full (unsendable : Unsendable s now row)
      (refused : discovery.Link.no_source_place lm.mem s row = ok (false, s)) : Unsendable6Run s now place row s
  | ends {told s' : lm.State} (unsendable : Unsendable s now row)
      (giveUp : discovery.Link.no_source_place lm.mem s row = ok (true, told))
      (forget : discovery.Link.forget6 lm.mem told place = ok s') : Unsendable6Run s now place row s'

theorem unsendable6_run {s s' : lm.State} {now : U64} {place : Usize}
    (run : discovery.Link.unsendable6 lm.mem s now place = ok s') :
    ∃ row, s.nd.cache.val[place.val]? = some row ∧ Unsendable6Run s now place row s' := by
  unfold discovery.Link.unsendable6 at run
  rw [mem_cache_ref, Std.bind_ok] at run
  obtain ⟨row, index, run⟩ := result_bind_eq_ok run
  refine ⟨row, (cache_index_bounds s.nd.cache place row index).2, ?_⟩
  obtain ⟨⟨wanted, nothing⟩, read, run⟩ := result_bind_eq_ok run
  obtain ⟨rfl, same⟩ : wanted = row.want_ns ∧ (nothing = true ↔ row.want_ns = .Nothing) := by
    cases asked : row.want_ns <;> rw [asked] at read <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj read) <;> simp
  rw [uncurry_apply_pair] at run
  obtain ⟨source, assigned, run⟩ := result_bind_eq_ok run
  obtain ⟨tests, test, run⟩ := result_bind_eq_ok run
  obtain ⟨ready, spacing, answer⟩ := result_bind_eq_ok run
  split at answer
  · rename_i ends
    obtain ⟨⟨⟨wants, rfl⟩, rfl⟩, rfl⟩ : ((row.want_ns ≠ .Nothing ∧ source = 0#u128) ∧ tests = false) ∧ ready = true := by
      simpa [← same] using ends
    have unsendable : Unsendable s now row := ⟨wants, assigned, test, spacing⟩
    obtain ⟨⟨told, mid⟩, giveUp, rest⟩ := result_bind_eq_ok answer
    cases told with
    | true => exact .ends unsendable giveUp rest
    | false =>
      obtain rfl := (no_source_place_fields giveUp).2.2.2.2.1 rfl
      obtain rfl := Library.ok_inj rest
      exact .full unsendable giveUp
  · rename_i stays
    obtain rfl := Library.ok_inj answer
    refine .stays fun ⟨wants, source', untested, spaced⟩ => stays ?_
    obtain rfl := Library.ok_inj (assigned.symm.trans source')
    obtain rfl := Library.ok_inj (test.symm.trans untested)
    obtain rfl := Library.ok_inj (spacing.symm.trans spaced)
    simpa [← same] using wants

end LinkEffect

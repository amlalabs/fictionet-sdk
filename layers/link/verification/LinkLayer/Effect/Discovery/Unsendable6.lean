import LinkLayer.Lemmas.ResCap.Helpers

/-! # `discovery::Link::unsendable6`, the one place proofs read it

A solicitation that no address can send and no address test will: its lookup ends, unless IP has no room for
the notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerResCap

set_option autoImplicit false

namespace LinkEffect

/-- Row `row` wants a solicitation, the host has no address to send it from, and its timer ran out by `now`. -/
structure Unsendable (s : ArrayLink) (now : U64) (row : nd.Neighbour6) : Prop where
  wants : row.want_ns ≠ .Nothing
  source : nd.Nd.assigned_source Mem s.nd = ok 0#u128
  due : ∃ at_ : U64, discovery.Link.ns_due Mem s row = ok at_ ∧ at_.val ≤ now.val

/-- The effect relation of `discovery::Link::unsendable6` on row `row` at `place`. -/
inductive Unsendable6Run (s : ArrayLink) (now : U64) (place : Usize) (row : nd.Neighbour6) : ArrayLink → Prop
  | stays (sendable : ¬ Unsendable s now row) : Unsendable6Run s now place row s
  | full (unsendable : Unsendable s now row)
      (refused : discovery.Link.give_up_place Mem s row = ok (false, s)) : Unsendable6Run s now place row s
  | ends {told s' : ArrayLink} (unsendable : Unsendable s now row)
      (giveUp : discovery.Link.give_up_place Mem s row = ok (true, told))
      (forget : discovery.Link.forget6 Mem told place = ok s') : Unsendable6Run s now place row s'

theorem unsendable6_run {s s' : ArrayLink} {now : U64} {place : Usize}
    (run : discovery.Link.unsendable6 Mem s now place = ok s') :
    ∃ row, s.nd.cache.val[place.val]? = some row ∧ Unsendable6Run s now place row s' := by
  unfold discovery.Link.unsendable6 at run
  rw [mem_cache_ref, Std.bind_ok] at run
  obtain ⟨row, index, run⟩ := result_bind_eq_ok run
  refine ⟨row, (slice_index_ok_bounds s.nd.cache place row index).2, ?_⟩
  have wanted : (match row.want_ns with
      | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
      | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
      | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false) : Result (nd.Solicit × Bool)) =
      ok (row.want_ns, decide (row.want_ns = .Nothing)) := by
    cases row.want_ns <;> rfl
  rw [wanted, Std.bind_ok, uncurry_apply_pair] at run
  obtain ⟨source, assigned, run⟩ := result_bind_eq_ok run
  obtain ⟨at_, due, run⟩ := result_bind_eq_ok run
  split at run
  · rename_i ends
    obtain ⟨⟨wants, rfl⟩, passed⟩ : (row.want_ns ≠ .Nothing ∧ source = 0#u128) ∧ at_ ≤ now := by simpa using ends
    have unsendable : Unsendable s now row := ⟨wants, assigned, at_, due, by scalar_tac⟩
    obtain ⟨⟨told, mid⟩, giveUp, run⟩ := result_bind_eq_ok run
    cases told with
    | true => exact .ends unsendable giveUp run
    | false =>
      obtain rfl := (give_up_place_fields giveUp).2.2.2.2.1 rfl
      obtain rfl := Library.ok_inj run
      exact .full unsendable giveUp
  · rename_i stays
    obtain rfl := Library.ok_inj run
    refine .stays fun ⟨wants, source', at', due', passed⟩ => stays ?_
    obtain rfl := Library.ok_inj (assigned.symm.trans source')
    obtain rfl := Library.ok_inj (due.symm.trans due')
    simpa [wants] using (by scalar_tac : at_ ≤ now)

end LinkEffect

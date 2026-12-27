import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # The pass of `discovery::Link::timers` over the Neighbor Cache

`timers_loop1_next` is one row of the loop and `timers_loop1_end` its end, read here only: a proof about the
loop goes over `rowTimers`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkEffect

attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer

/-- What the loop does at `place`, where `row` is: the timer of a row that wants no solicitation, when it ran
out, and then the end of a lookup whose solicitation no address can send. -/
noncomputable def rowTimers (s : ArrayLink) (now : U64) (place : Usize) (row : nd.Neighbour6) : Result ArrayLink :=
  if row.address = 0#u128 then ok s
  else do
    let s₁ ←
      if row.want_ns = .Nothing ∧ row.deadline.val ≤ now.val then discovery.Link.neighbour_timer Mem s now row
      else ok s
    discovery.Link.unsendable6 Mem s₁ now place

theorem timers_loop1_end {s : ArrayLink} {now : U64} {place : Usize} (past : 8 ≤ place.val) :
    discovery.Link.timers_loop1 Mem s now place = ok (LinkMarkFree.rowOf s) := by
  have past : ¬ place < 8#usize := fun less => absurd (show place.val < 8 from less) (by omega)
  rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right past]
  rfl

theorem timers_loop1_next {s s₁ : ArrayLink} {now : U64} {place next : Usize} {row : nd.Neighbour6}
    (inside : place.val < 8) (read : s.nd.cache.val[place.val]? = some row)
    (pass : rowTimers s now place row = ok s₁) (after : next.val = place.val + 1) :
    discovery.Link.timers_loop1 Mem s now place = discovery.Link.timers_loop1 Mem s₁ now next := by
  obtain ⟨_, index, found⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice place (by simpa [Slice.length, Array.val_to_slice] using inside))
  obtain rfl : row = _ := (List.getElem?_eq_some_iff.mp read).2.symm.trans
    (by simpa [Array.val_to_slice] using found.symm)
  obtain ⟨_, sum, value⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
  obtain rfl : _ = next := UScalar.eq_of_val_eq (value.trans after.symm)
  rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left (show place < 8#usize from inside),
    mem_cache_ref, Std.bind_ok, index, Std.bind_ok]
  refine (congrArg (· >>= _) (Eq.trans ?_ pass)).trans ((Std.bind_ok _ _).trans ((congrArg (· >>= _) sum).trans (Std.bind_ok _ _)))
  unfold rowTimers
  by_cases held : row.address = 0#u128
  · simp [held]
  · have same (asks : nd.Solicit) (is : row.want_ns = asks) : { row with want_ns := asks } = row := by subst is; rfl
    cases wants : row.want_ns <;> simp [held, same _ wants, uncurry_apply_pair, UScalar.le_equiv]

end LinkEffect

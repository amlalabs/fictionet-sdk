import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Step.Driven.Notices.Fresh

/-! # The place of a new lookup of an IPv6 next hop -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkEffect

set_option autoImplicit false

namespace LinkDriven

/-- An address Link may look up has no entry. -/
theorem wanted_absent {s : ArrayLink} {address : U128} {len : Usize} (wanted : Resolve6Wanted Mem s address len) :
    nd.Nd.place Mem s.nd address = ok 8#usize := by
  obtain ⟨_, _, _, _, size, _, place, missing⟩ := wanted
  obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans size)
  obtain ⟨i, post⟩ := place_spec s.nd address
  obtain rfl := Library.ok_inj (post.run.symm.trans place)
  have full : i = 8#usize := UScalar.eq_of_val_eq (by have := post.idx_le; scalar_tac)
  exact full ▸ place

/-- `apply6` for a lookup of an address without an entry: it takes a place, or changes nothing. -/
theorem lookup_steps {s s' : ArrayLink} {now : U64} {address : U128} {listed : Bool} (absent : nd.Nd.place Mem s.nd address = ok 8#usize)
    (run : discovery.Link.apply6 Mem s now address (some (lookupEntry listed)) lookupActions .No = ok s') :
    Apply6Rest Mem s now address lookupActions .No 8#usize 8#usize (some (lookupEntry listed)) s' := by
  have acts : lookupActions.routers = .Keep ∧ lookupActions.queued ≠ .Unreachable := by
    simp [lookupActions, no_actions_eq]
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable _ givenUp => exact absurd givenUp acts.2
  | kept settle rest =>
    obtain ⟨routers, _, place, size⟩ := settle
    cases routers with
    | remove removed => rw [acts.1] at removed; cases removed
    | keep =>
      obtain rfl := Library.ok_inj (absent.symm.trans place)
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans size)
      exact rest

theorem absent_of_place {n : ArrayNd} {address : U128} (held : address ≠ 0#u128)
    (place : nd.Nd.place Mem n address = ok 8#usize) : ∀ row ∈ n.cache.val, row.address ≠ address := by
  intro row member
  obtain ⟨i, post⟩ := place_spec n address
  obtain rfl := Library.ok_inj (place.symm.trans post.run)
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
  exact post.no_dup held j (by simpa using inside) _ (List.getElem?_eq_getElem inside)

end LinkDriven

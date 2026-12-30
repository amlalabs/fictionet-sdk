import RouterProofs.Effect.Interface.PlacesLink
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.FinishApply6
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Lemmas.Nd.Wire.OwnPlace
import LinkLayer.Lemmas.PlaceBounds

/-! # Observation in the router's cache

Lookups use the first matching row. Even without uniqueness of rows,
refreshing that row must change what the next lookup reads. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect
open RouterProofs.Effect.Places (placesMem PLink)

set_option autoImplicit false

namespace RouterProofs.Solicitation

variable {s s' : PLink} {src : U128} {i : Usize}

private theorem size (s : PLink) : s.nd.cache.to_slice.len = 8#usize :=
  UScalar.eq_of_val_eq (by simp [s.nd.cache.property])

private theorem rows (s : PLink) :
    placesMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache = ok s.nd.cache.to_slice :=
  array_as_ref_eq _

private theorem before (nz : src ≠ 0#u128) (found : nd.Nd.place placesMem s.nd src = ok i) :
    ∀ j, j < i.val → ∀ row, s.nd.cache.val[j]? = some row → row.address ≠ src := by
  obtain ⟨k, post⟩ := LinkLayerNdWire.nd_place_loop_spec src s.nd.cache.to_slice 0#usize (Nat.zero_le _)
  unfold nd.Nd.place at found
  rw [rows, Std.bind_ok, ite_eq_right nz, post.run, ok.injEq] at found
  subst i
  exact fun j hj row read => post.none_between j (Nat.zero_le _) hj row (by simpa only [Array.val_to_slice] using read)

private theorem lookup {row : nd.Neighbour6} (nz : src ≠ 0#u128)
    (atRow : s.nd.cache.val[i.val]? = some row) (addr : row.address = src) (live : row.failed = false)
    (first : ∀ j, j < i.val → ∀ r, s.nd.cache.val[j]? = some r → r.address ≠ src) :
    nd.Nd.entry placesMem s.nd src = ok (some row.entry) := by
  obtain ⟨k, post⟩ := LinkLayerNdWire.nd_place_loop_spec src s.nd.cache.to_slice 0#usize (Nat.zero_le _)
  have inside : i.val < s.nd.cache.to_slice.val.length :=
    by simpa only [Array.val_to_slice] using (List.getElem?_eq_some_iff.mp atRow).choose
  have same : k = i := by
    apply UScalar.eq_of_val_eq
    rcases lt_trichotomy k.val i.val with lt | eq | gt
    · obtain ⟨r, read, address⟩ := post.found (lt.trans inside)
      exact False.elim (first k.val lt r (by simpa only [Array.val_to_slice] using read) address)
    · exact eq
    · exact False.elim (post.none_between i.val (Nat.zero_le _) gt row (by simpa only [Array.val_to_slice] using atRow) addr)
  subst k
  have notEnd : i ≠ s.nd.cache.to_slice.len := by scalar_tac
  obtain ⟨r, read, hr⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice i inside)
  have eq : r = row := by
    rw [hr]
    simp only [Array.val_to_slice]
    exact (List.getElem?_eq_some_iff.mp atRow).choose_spec
  rw [eq] at read
  unfold nd.Nd.entry nd.Nd.place
  rw [rows, Std.bind_ok, ite_eq_right nz, post.run, Std.bind_ok, Std.bind_ok,
    ite_eq_right notEnd, read, Std.bind_ok, live]
  rfl

private theorem still_missing (miss : nd.Nd.place placesMem s.nd src = ok 8#usize) :
    nd.Nd.entry placesMem s.nd src = ok none := by
  unfold nd.Nd.entry
  rw [miss, Std.bind_ok, rows, Std.bind_ok, size, ite_eq_left rfl]

private theorem give_cache {r : nd.Neighbour6} {b : Bool}
    (give : discovery.Link.give_up_place placesMem s r = ok (b, s')) : s'.nd.cache = s.nd.cache := by
  cases (give_up_place_effect placesMem ..).mp give with
  | idle => rfl
  | resolving _ _ _ queue => exact (queue_up_keeps_parts placesMem queue).nd_cache

private theorem written {row : nd.Neighbour6} {now : U64}
    (finish : discovery.Link.finish_apply6 placesMem s now i row = ok s') :
    i.val < 8 ∧ s'.nd.cache.val = s.nd.cache.val.set i.val row := by
  obtain ⟨_, _, _, borrow, update, rest, _⟩ := finish_apply6_writes placesMem finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ((array_as_mut_eq _).symm.trans borrow))
  obtain ⟨inside, set⟩ := slice_update_bounds update
  rw [Array.val_to_slice, s.nd.cache.property] at inside
  rw [Array.val_to_slice] at set
  refine ⟨inside, ?_⟩
  rw [rest.nd_cache]
  exact (arrayMutBack_val _ _ (by rw [set, List.length_set, s.nd.cache.property])).trans set

private theorem after_write {mid : PLink} {row : nd.Neighbour6} {now : U64} {k : Usize}
    (nz : src ≠ 0#u128) (found : nd.Nd.place placesMem s.nd src = ok k)
    (slot : i = k ∨ k = 8#usize) (same : mid.nd.cache = s.nd.cache)
    (finish : discovery.Link.finish_apply6 placesMem mid now i row = ok s')
    (addr : row.address = src) (live : row.failed = false) :
    nd.Nd.entry placesMem s'.nd src = ok (some row.entry) := by
  obtain ⟨lt, wrote⟩ := written finish
  rw [same] at wrote
  apply lookup (i := i) nz _ addr live
  · intro j hj r read
    rw [wrote, List.getElem?_set_ne (by omega)] at read
    exact before nz found j (by rcases slot with rfl | rfl <;> scalar_tac) r read
  · rw [wrote, List.getElem?_set_self (by rw [s.nd.cache.property]; exact lt)]

private theorem evicted_cache {mid : PLink} {fresh : Bool} {row : nd.Neighbour6}
    (ev : Apply6Evict placesMem s fresh row mid) : mid.nd.cache = s.nd.cache := by
  cases ev with
  | keep => rfl
  | note _ _ gave noted =>
    unfold discovery.Link.note_ns_evicted at noted
    obtain ⟨_, _, rest⟩ := Library.bind_ok_inv noted
    rw [← Library.ok_inj rest]
    have same := give_cache gave
    exact same

/-- An observation updates a live entry even if the cache is full.
A declined insertion leaves the cache unchanged and had no previous row. -/
theorem observed {now : U64} {entry : nd.Entry} (nz : src ≠ 0#u128)
    (run : discovery.Link.apply6 placesMem s now src (some entry) nd.NO_ACTIONS .No = ok s') :
    nd.Nd.entry placesMem s'.nd src = ok (some entry) ∨
      nd.Nd.entry placesMem s.nd src = ok none ∧ s'.nd.cache = s.nd.cache := by
  cases apply6_to_run placesMem _ _ _ _ _ _ _ run with
  | unreachable _ bad => simp [no_actions_eq] at bad
  | @kept mid k len settle rest =>
    have eq : mid = s := settle.routers.eq_of_keep (by rw [no_actions_eq])
    subst mid
    have length : nd.Nd.cache_len placesMem s.nd = ok 8#usize := by
      unfold nd.Nd.cache_len
      rw [rows, Std.bind_ok, size]
    have eqLen := Library.ok_inj (settle.size.symm.trans length)
    subst len
    cases rest with
    | full miss _ _ => exact .inr ⟨still_missing (miss ▸ settle.place), rfl⟩
    | evictRefused miss _ _ _ _ _ _ _ give =>
      exact .inr ⟨still_missing (miss ▸ settle.place), give_cache give⟩
    | fresh miss _ _ _ write =>
      exact .inl (after_write nz settle.place (.inr miss) (evicted_cache write.evict) write.finish rfl rfl)
    | update _ write =>
      exact .inl (after_write nz settle.place (.inl rfl) (evicted_cache write.evict) write.finish rfl rfl)

end RouterProofs.Solicitation

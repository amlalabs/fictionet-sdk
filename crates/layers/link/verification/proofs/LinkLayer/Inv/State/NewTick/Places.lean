import LinkLayer.Effect.New
import LinkLayer.Effect.NdNew
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.StationSend
import LinkNdRun.FixedAndOpts

/-! # The places of a new link

This file: `places_of_fit`, `new_places`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Memory that fits has a place for a neighbour, more for IPv6 neighbours than for default routers, and
beside the notices of other kinds a place for the notice of each lookup. -/
theorem places_of_fit {config : memory.Config} {arenas : lm.Arenas} {layout : memory.Layout}
    (laid : memory.layout config = ok layout) (fits : memory.Arenas.fit lm.mem arenas layout = ok true) :
    0 < arenas.neighbours.val.length ∧ 2 < arenas.neighbours6.val.length ∧
      arenas.neighbours.val.length + arenas.neighbours6.val.length + config.upward_notices.val ≤
        arenas.owed_up.val.length := by
  unfold memory.layout at laid
  obtain ⟨least, leastRun, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨routers, routersRun, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨least6, least6Run, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  rw [ok.injEq] at laid
  subst laid
  have one : 0 < least.val := by
    unfold memory.at_least_one at leastRun
    split_ifs at leastRun <;> cases Library.ok_inj leastRun <;> scalar_tac
  have two : 2 ≤ routers.val := by
    unfold memory.at_least_two at routersRun
    split_ifs at routersRun <;> cases Library.ok_inj routersRun <;> scalar_tac
  have three : 2 < least6.val := by
    unfold memory.at_least_one_beside at least6Run
    simp only [lift, Std.bind_ok] at least6Run
    have sum := Library.usize_sat_add_val routers 1#usize
    split_ifs at least6Run <;> cases Library.ok_inj least6Run <;> scalar_tac
  unfold memory.Arenas.fit at fits
  simp only [link_places, Std.bind_ok, lift] at fits
  split_ifs at fits <;> try (simp at fits; done)
  split at fits <;> try (simp at fits; done)
  rename_i failures failuresSum
  split at fits <;> try (simp at fits; done)
  rename_i needed neededSum
  have failuresVal := LinkNdRun.checked_add_some _ _ _ failuresSum
  have neededVal := LinkNdRun.checked_add_some _ _ _ neededSum
  simp only [ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at fits
  have enough : needed.val ≤ arenas.owed_up.to_slice.len.val := fits.2
  simp only [nb_slice_len, cache_slice_len, up_slice_len] at failuresVal neededVal enough
  exact ⟨by scalar_tac, by scalar_tac, by omega⟩

private theorem filled_length {α : Type} {inst : core.clone.Clone α} {places filled : Slice α} {value : α}
    (cloned : inst.clone value ⦃ v => v = value ⦄) (run : core.slice.Slice.fill inst places value = ok filled) :
    filled.val.length = places.val.length := by
  obtain ⟨_, ran, -, values⟩ := LinkStationSend.ok_of_spec (core.slice.Slice.fill.spec inst places value cloned)
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  rw [values, List.length_replicate]

/-- What `new_places` gives. -/
structure NewPlaces (arenas : lm.Arenas) (s : lm.State) : Prop where
  neighbours : s.neighbours.val.length = arenas.neighbours.val.length
  neighbours6 : s.nd.cache.val.length = arenas.neighbours6.val.length
  notices : s.owed_up.val.length = arenas.owed_up.val.length
  room : EnoughPlaces s

/-- A new link has the places of the memory it was given, and they have the room for the notices. -/
theorem new_places {config : memory.Config} {arenas : lm.Arenas} {medium : Medium}
    {address : Std.Array U8 6#usize} {sources : Sources} {deviceMtu : U32} {s : lm.State}
    (run : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) :
    NewPlaces arenas s := by
  cases LinkEffect.link_new_to_run lm.mem config arenas medium address sources deviceMtu _ run with
  | created layoutCall fitCall _ _ _ _ ndCall nbMut nbFill upMut upFill fields =>
    obtain ⟨w, made⟩ := LinkEffect.nd_new_to_run lm.mem _ _ _ _ _ _ _ _ ndCall
    obtain ⟨some4, some6, room⟩ := places_of_fit layoutCall fitCall
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans nbMut)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_owed_up_mut _).symm.trans upMut)
    obtain ⟨cacheSlice, cacheBack⟩ := Library.ok_pair_inj ((mem_cache_mut _).symm.trans made.cacheMut)
    have rows : s.neighbours.val.length = arenas.neighbours.val.length := by
      have size := filled_length (nb_clone_eq _) nbFill
      rw [nb_slice_val] at size
      rw [fields.neighboursEq, Neighbours.back_val _ _ size, size]
    have cache : s.nd.cache.val.length = arenas.neighbours6.val.length := by
      have size := filled_length (nb6_clone_eq _) made.cacheFill
      rw [← cacheSlice, cache_slice_val] at size
      rw [fields.ndEq, made.cacheEq, ← cacheBack, Neighbours6.back_val _ _ size, size]
    have ups : s.owed_up.val.length = arenas.owed_up.val.length := by
      have size := filled_length (up_clone_eq _) upFill
      rw [up_slice_val] at size
      rw [fields.owedUpEq, Notices.back_val _ _ size, size]
    exact ⟨rows, cache, ups, ⟨by rw [rows, cache, ups, fields.upwardNoticesEq]; exact room, by rw [rows]; exact some4, by rw [cache]; exact some6⟩⟩

end LinkLayerState

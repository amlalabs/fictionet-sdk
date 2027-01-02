import LinkLayer.Effect.ReadyNs
import LinkLayer.Effect.Wanted
import RouterProofs.Effect.Interface.PlacesPull

/-! # Which neighbor the link of a port asks next

`places_wanted` reads the search for the next ARP request, and `places_ready_ns` the one for the next Neighbor Solicitation.
The answer is one of the eight places, and its request goes at `now`, or it is 8. Then none goes, or the link has no address to
ask from. The router's proofs need no more of the order in which Link asks. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

open LinkEffect LinkLayerNdWire

variable {α : Type} {s : PlacesLink} {now : U64} {at_ : Usize}

private theorem row_read {n : Usize} {a : Std.Array α n} {i : Usize} {x : α} :
    Slice.index_usize a.to_slice i = ok x ↔ a.val[i.val]? = some x := by
  rw [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice]
  cases a.val[i.val]? <;> simp

private theorem place_of_mem {a : Std.Array α 8#usize} {x : α} (mem : x ∈ a.val) :
    ∃ i : Usize, i.val < (8#usize).val ∧ a.val[i.val]? = some x := by
  obtain ⟨i, is⟩ := List.mem_iff_getElem?.mp mem
  have below : i < (8#usize).val := by rw [← a.property]; exact (List.getElem?_eq_some_iff.mp is).1
  exact ⟨UScalar.ofNatCore i (by scalar_tac), below, is⟩

private theorem neighbour_read {rows : Slice Neighbour} {n : Neighbour}
    (asRef : Places.placesMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
    (read : Slice.index_usize rows at_ = ok n) : s.neighbours.val[at_.val]? = some n := by
  cases Library.ok_inj ((LinkLayerState.array_as_ref_eq s.neighbours).symm.trans asRef)
  exact row_read.mp read

/-- No ARP request goes at `now`, or the one of the place `at_` does. -/
theorem places_wanted (run : Link.wanted Places.placesMem s now = ok at_) :
    at_ = 8#usize ∧ (s.addresses_len = 0#usize ∨ ∀ n ∈ s.neighbours.val, asksNow n now = false) ∨
      at_.val < 8 ∧ s.addresses_len ≠ 0#usize ∧ ∃ n, s.neighbours.val[at_.val]? = some n ∧ asksNow n now = true := by
  rcases (wanted_effect Places.placesMem s now at_).mp run with ⟨len, none_⟩ | ⟨len, some_, oldest⟩ <;>
    cases Library.ok_inj ((places_neighbours_len_eq s).symm.trans len)
  · exact .inl ⟨rfl, .inl none_⟩
  · refine oldest.found.imp (fun ⟨is, all⟩ => ⟨is, .inr fun n mem => ?_⟩) fun ⟨below, _, row⟩ => ⟨below, some_, ?_⟩
    · obtain ⟨i, below, is⟩ := place_of_mem mem
      cases all i below with
      | waits asRef read waits => cases is.symm.trans (neighbour_read asRef read); exact waits
    · cases row with
      | asks asRef read asks => exact ⟨_, neighbour_read asRef read, asks⟩

/-- The request of the place that is answered goes at `now`. -/
theorem places_wanted_row {n : Neighbour} {count : Usize} (run : Link.wanted Places.placesMem s now = ok at_)
    (len : Link.neighbours_len Places.placesMem s = ok count) (some_ : at_ ≠ count)
    (row : s.neighbours.val[at_.val]? = some n) : s.addresses_len ≠ 0#usize ∧ asksNow n now = true := by
  cases Library.ok_inj ((places_neighbours_len_eq s).symm.trans len)
  obtain ⟨-, addressed, _, is, asks⟩ := (places_wanted run).resolve_left fun none_ => some_ none_.1
  cases row.symm.trans is
  exact ⟨addressed, asks⟩

theorem places_wanted_ok (s : PlacesLink) (now : U64) : ∃ at_, Link.wanted Places.placesMem s now = ok at_ := by
  by_cases none_ : s.addresses_len = 0#usize
  · exact ⟨_, (wanted_effect Places.placesMem s now _).mpr (.unaddressed (places_neighbours_len_eq s) none_)⟩
  · obtain ⟨at_, oldest⟩ := Oldest.exists (row := WantedRow Places.placesMem s now) (count := 8#usize) fun i below => by
      have read : Slice.index_usize s.neighbours.to_slice i = ok _ :=
        row_read.mpr (List.getElem?_eq_getElem (by rw [s.neighbours.property]; exact below))
      have asRef := LinkLayerState.array_as_ref_eq s.neighbours
      cases asks : asksNow (s.neighbours.val[i.val]'(by rw [s.neighbours.property]; exact below)) now with
      | false => exact ⟨_, .waits asRef read asks⟩
      | true => exact ⟨_, .asks asRef read asks⟩
    exact ⟨at_, (wanted_effect Places.placesMem s now at_).mpr (.scan (places_neighbours_len_eq s) none_ oldest)⟩

/-- No solicitation goes at `now`, or the one of the place `at_` does. -/
theorem places_ready_ns (run : discovery.Link.ready_ns Places.placesMem s now = ok at_) :
    at_ = 8#usize ∧ (nd.Nd.assigned_source Places.placesMem s.nd = ok 0#u128 ∨ ∀ n ∈ s.nd.cache.val, ¬ nsReadyPred s now n) ∨
      at_.val < 8 ∧ (∃ src, nd.Nd.assigned_source Places.placesMem s.nd = ok src ∧ src ≠ 0#u128) ∧
        ∃ n, s.nd.cache.val[at_.val]? = some n ∧ nsReadyPred s now n := by
  rcases (ready_ns_effect Places.placesMem s now at_).mp run with ⟨len, none_⟩ | ⟨len, source, some_, asRef, oldest⟩ <;>
    cases Library.ok_inj ((places_cache_len_eq s.nd).symm.trans len)
  · exact .inl ⟨rfl, .inl none_⟩
  · cases Library.ok_inj ((LinkLayerState.array_as_ref_eq s.nd.cache).symm.trans asRef)
    refine oldest.found.imp (fun ⟨is, all⟩ => ⟨is, .inr fun n mem => ?_⟩) fun ⟨below, _, row⟩ =>
      ⟨below, ⟨_, source, some_⟩, ?_⟩
    · obtain ⟨i, below, is⟩ := place_of_mem mem
      cases all i below with
      | waits read waits => cases is.symm.trans (row_read.mp read); exact waits
    · cases row with
      | asks read asks => exact ⟨_, row_read.mp read, asks⟩

theorem places_ready_ns_le (run : discovery.Link.ready_ns Places.placesMem s now = ok at_) : at_.val ≤ 8 := by
  rcases places_ready_ns run with ⟨rfl, -⟩ | ⟨below, -⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt below

theorem places_ready_ns_of_source {src : U128} (source : nd.Nd.assigned_source Places.placesMem s.nd = ok src) :
    ∃ at_, discovery.Link.ready_ns Places.placesMem s now = ok at_ := by
  by_cases none_ : src = 0#u128
  · exact ⟨_, (ready_ns_effect Places.placesMem s now _).mpr (.unassigned (places_cache_len_eq s.nd) (none_ ▸ source))⟩
  · obtain ⟨at_, oldest⟩ := Oldest.exists (row := ReadyNsRow s now s.nd.cache.to_slice) (count := 8#usize) fun i below => by
      have read : Slice.index_usize s.nd.cache.to_slice i = ok _ :=
        row_read.mpr (List.getElem?_eq_getElem (by rw [s.nd.cache.property]; exact below))
      by_cases asks : nsReadyPred s now (s.nd.cache.val[i.val]'(by rw [s.nd.cache.property]; exact below))
      · exact ⟨_, .asks read asks⟩
      · exact ⟨_, .waits read asks⟩
    exact ⟨at_, (ready_ns_effect Places.placesMem s now at_).mpr
      (.scan (places_cache_len_eq s.nd) source none_ (LinkLayerState.array_as_ref_eq _) oldest)⟩

/-- The solicitation of the place that is answered goes at `now`. -/
theorem places_ready_ns_row (run : discovery.Link.ready_ns Places.placesMem s now = ok at_) (some_ : at_ < 8#usize) :
    (∃ src, nd.Nd.assigned_source Places.placesMem s.nd = ok src ∧ src ≠ 0#u128) ∧
      ∃ n, s.nd.cache.val[at_.val]? = some n ∧ nsReadyPred s now n :=
  ((places_ready_ns run).resolve_left fun none_ => Nat.lt_irrefl _ (none_.1 ▸ some_)).2

/-- When no place is answered and the link has an address, no neighbor that wants a solicitation may be solicited at `now`. -/
theorem places_ready_ns_none {src : U128} {n : nd.Neighbour6} (run : discovery.Link.ready_ns Places.placesMem s now = ok at_)
    (none_ : ¬ at_ < 8#usize) (source : nd.Nd.assigned_source Places.placesMem s.nd = ok src) (assigned : src ≠ 0#u128)
    (mem : n ∈ s.nd.cache.val) (used : n.address ≠ 0#u128) (wants : n.want_ns ≠ .Nothing) :
    when_elapsed n.ns_spaced_from now s.nd.retrans_ms = ok false := by
  have waits := ((places_ready_ns run).resolve_right fun some_ => none_ some_.1).2.resolve_left (fun zero =>
    assigned (Library.ok_inj (source.symm.trans zero))) n mem
  rw [LinkLayerState.when_elapsed_spec]
  cases spaced : n.ns_spaced_from <;> simp_all [nsReadyPred]

/-- The search reads only the state of Neighbor Discovery. -/
theorem places_ready_ns_same {t : PlacesLink} (same : t.nd = s.nd)
    (run : discovery.Link.ready_ns Places.placesMem s now = ok at_) :
    discovery.Link.ready_ns Places.placesMem t now = ok at_ := by
  have asks : nsReadyPred t now = nsReadyPred s now := by funext n; unfold nsReadyPred; rw [same]
  have row : ReadyNsRow t now = ReadyNsRow s now := by
    funext cache i o
    refine propext ⟨?_, ?_⟩ <;> rintro (⟨read, waits⟩ | ⟨read, goes⟩)
    · exact .waits read (asks ▸ waits)
    · exact same ▸ .asks read (asks ▸ goes)
    · exact .waits read (asks ▸ waits)
    · exact same ▸ .asks read (asks ▸ goes)
  refine (ready_ns_effect Places.placesMem t now at_).mpr ?_
  rcases (ready_ns_effect Places.placesMem s now at_).mp run with ⟨len, none_⟩ | ⟨len, source, some_, asRef, oldest⟩
  · exact .unassigned (same ▸ len) (same ▸ none_)
  · exact .scan (same ▸ len) (same ▸ source) some_ (same ▸ asRef) (row ▸ oldest)

end RouterProofs.Effect.Interface

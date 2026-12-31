import RouterProofs.Top.BridgePlacesLink
import LinkLayer.Effect.Header
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved

/-! # Router `RouterLink` poll-path link totality, invariant, and settling lemmas

Supplies router-`RouterLink` link totality, `PlacesLinkInv` preservation, and
`owed_up_len = 0` / settling helpers for `Link::{resolving,resolution_failed,
header,destination_for_send,resolve4,want,wrap,pull}`, `nd::Nd::default_router`,
and `Used::{neighbor,may_ask}` feeding `Top/BridgePollInv`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `Used::neighbor`, `Used::may_ask`, and `nd::Nd::default_router` on `RouterLink` -/

/-- `Used::neighbor` is total on `RouterLink`. -/
theorem places_used_neighbor_ok {D : Type} (self : interface.Used D)
    (address : fictionet_core.addresses.Address) :
    ∃ n, interface.Used.neighbor self address = ok n ∧ n.address = address :=
  Effect.Interface.used_neighbor_ok self address (places_nd_resolved_ok self.link.nd)

/-- `Used::may_ask` is total on `RouterLink` under `PlacesLinkInv`. -/
theorem places_used_may_ask_ok {D : Type} (self : interface.Used D)
    (hop : fictionet_core.addresses.Address) (hinv : PlacesLinkInv self.link) :
    ∃ b, interface.Used.may_ask self hop = ok b :=
  Effect.Interface.used_may_ask_ok self hop
    (places_nd_assigned_source_ok self.link.nd hinv.own_len_le)

private theorem places_reachable_router_loop_zero (n : PNd)
    (hempty : ∀ j < 2, (n.routers.val[j]?).map (·.address) = some 0#u128) :
    ∀ (k : Nat) (at_ : Usize), 2 - at_.val = k → at_.val ≤ 2 →
      nd.Nd.reachable_router_loop Effect.Places.placesMem n 2#usize at_ = ok 0#u128 := by
  have h2 : n.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, n.routers.property]
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < 2#usize := by scalar_tac
    rw [nd.Nd.reachable_router_loop.eq_1, ite_eq_right hnot]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < 2#usize := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice at_ (by rw [h2]; omega))
    have hr0 : r.address = 0#u128 := by
      have hget := hempty at_.val (by omega)
      have hidx : n.routers.val[at_.val]? = some r := by
        have hlen : at_.val < n.routers.val.length := by rw [n.routers.property]; omega
        rw [List.getElem?_eq_getElem hlen]
        simpa [Array.val_to_slice] using congrArg some hrv.symm
      rw [hidx] at hget
      exact Option.some.inj hget
    obtain ⟨o, ho⟩ := places_nd_resolved_ok n 0#u128
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    rw [nd.Nd.reachable_router_loop.eq_1, ite_eq_left hlt]
    change (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref n.routers
      let r ← Slice.index_usize sl at_
      let o ← nd.Nd.resolved Effect.Places.placesMem n r.address
      if (r.address != 0#u128) && core.option.Option.is_some o then ok r.address
      else do
        let at1 ← at_ + 1#usize
        nd.Nd.reachable_router_loop Effect.Places.placesMem n 2#usize at1) = ok 0#u128
    simp only [LinkLayerState.array_as_ref_eq, hr, hr0, ho, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
    exact ih nxt (by scalar_tac) (by scalar_tac)

private theorem places_any_router_loop_zero (n : PNd)
    (hempty : ∀ j < 2, (n.routers.val[j]?).map (·.address) = some 0#u128)
    (hnext : n.router_next.val < 2) :
    ∀ (k : Nat) (step : Usize), 2 - step.val = k → step.val ≤ 2 →
      nd.Nd.any_router_loop n.router_next n.routers.to_slice 2#usize step = ok 0#u128 := by
  have h2 : n.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, n.routers.property]
  intro k
  induction k with
  | zero =>
    intro step hk hle
    have hnot : ¬ step < 2#usize := by scalar_tac
    rw [nd.Nd.any_router_loop.eq_1, ite_eq_right hnot]
  | succ k ih =>
    intro step hk hle
    have hlt : step < 2#usize := by scalar_tac
    obtain ⟨at0, hat0, hat0v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := n.router_next) (y := step) (by scalar_tac))
    obtain ⟨at1, hat1, hat1lt⟩ : ∃ at1 : Usize,
        (if at0 ≥ 2#usize then at0 - 2#usize else ok at0) = ok at1 ∧ at1.val < 2 := by
      by_cases hge : at0 ≥ 2#usize
      · obtain ⟨d, hd, hdv⟩ := Library.sub_ok at0 2#usize (by scalar_tac)
        exact ⟨d, by simp [hge, hd], by scalar_tac⟩
      · exact ⟨at0, by simp [hge], by scalar_tac⟩
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice at1 (by rw [h2]; exact hat1lt))
    have hr0 : r.address = 0#u128 := by
      have hget := hempty at1.val hat1lt
      have hidx : n.routers.val[at1.val]? = some r := by
        have hlen : at1.val < n.routers.val.length := by rw [n.routers.property]; exact hat1lt
        rw [List.getElem?_eq_getElem hlen]
        simpa [Array.val_to_slice] using congrArg some hrv.symm
      rw [hidx] at hget
      exact Option.some.inj hget
    obtain ⟨s1, hs1, hs1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := step) (y := 1#usize) (by scalar_tac))
    rw [nd.Nd.any_router_loop.eq_1, ite_eq_left hlt, hat0, Std.bind_ok, hat1, Std.bind_ok,
      hr, Std.bind_ok, hr0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs1, Std.bind_ok]
    exact ih s1 (by scalar_tac) (by scalar_tac)

/-- On any `PlacesLinkInv` link (`routers_empty` + `router_next < 2`), `nd::Nd::default_router`
always returns `0#u128`. -/
theorem places_default_router_zero (s : PLink) (hinv : PlacesLinkInv s) :
    nd.Nd.default_router Effect.Places.placesMem s.nd = ok 0#u128 := by
  unfold nd.Nd.default_router nd.Nd.reachable_router nd.Nd.any_router
  have hlen : Slice.len s.nd.routers.to_slice = 2#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.routers.property])
  have hrr : nd.Nd.reachable_router_loop Effect.Places.placesMem s.nd 2#usize 0#usize = ok 0#u128 :=
    places_reachable_router_loop_zero s.nd hinv.routers_empty 2 0#usize rfl (by decide)
  have har : nd.Nd.any_router_loop s.nd.router_next s.nd.routers.to_slice 2#usize 0#usize = ok 0#u128 :=
    places_any_router_loop_zero s.nd hinv.routers_empty hinv.router_next_lt 2 0#usize rfl (by decide)
  change (do
    let r ← (do
      let cnt ← nd.Nd.routers_len Effect.Places.placesMem s.nd
      nd.Nd.reachable_router_loop Effect.Places.placesMem s.nd cnt 0#usize)
    if r != 0#u128 then ok r
    else do
      let routers ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers
      nd.Nd.any_router_loop s.nd.router_next routers (Slice.len routers) 0#usize) = ok 0#u128
  simp only [Effect.Interface.places_routers_len_eq, hrr, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, LinkLayerState.array_as_ref_eq, hlen, har, Std.bind_ok]

/-! ## 2. `Link::{place_of,resolving,resolution_failed}` totality -/

private theorem neighbour_matches_ok (n : Neighbour) (addr : U32) :
    ∃ b, neighbour_matches n addr = ok b := by
  unfold neighbour_matches; cases n.kept <;> exact ⟨_, by simp only [Std.bind_ok]; rfl⟩

private theorem places_place_of_loop0_ok (used : Usize) (addr : U32) (nbs : Slice Neighbour)
    (hused : used.val ≤ nbs.length) :
    ∀ (k : Nat) (at_ : Usize), used.val - at_.val = k → at_.val ≤ used.val →
      ∃ idx, Link.place_of_loop0 used addr nbs at_ = ok idx := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < used := by scalar_tac
    exact ⟨Slice.len nbs, by rw [Link.place_of_loop0.eq_1, ite_eq_right hnot]⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < used := by scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
    obtain ⟨b, hb⟩ := neighbour_matches_ok n addr
    rw [Link.place_of_loop0.eq_1, ite_eq_left hlt, hn, Std.bind_ok, hb, Std.bind_ok]
    cases b with
    | true => exact ⟨at_, rfl⟩
    | false =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)

private theorem places_place_of_loop1_ok (used : Usize) (addr : U32) (nbs : Slice Neighbour)
    (hused : used.val ≤ nbs.length) :
    ∀ (k : Nat) (at_ : Usize), used.val - at_.val = k → at_.val ≤ used.val →
      ∃ idx, Link.place_of_loop1 used addr nbs at_ = ok idx := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < used := by scalar_tac
    exact ⟨Slice.len nbs, by rw [Link.place_of_loop1.eq_1, ite_eq_right hnot]⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < used := by scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
    obtain ⟨b, hb⟩ := neighbour_matches_ok n addr
    rw [Link.place_of_loop1.eq_1, ite_eq_left hlt, hn, Std.bind_ok, hb, Std.bind_ok]
    cases b with
    | true => exact ⟨at_, rfl⟩
    | false =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)

theorem places_place_of_ok (s : PLink) (addr : U32) (hused : s.neighbours_used.val ≤ 8) :
    ∃ idx, Link.place_of Effect.Places.placesMem s addr = ok idx := by
  unfold Link.place_of
  have h8 : s.neighbours.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  change ∃ idx, (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    if s.neighbour_hint.until != 0#u64 then
      if s.neighbour_hint.address = addr then ok s.neighbour_hint.at
      else Link.place_of_loop0 s.neighbours_used addr nbs 0#usize
    else Link.place_of_loop1 s.neighbours_used addr nbs 0#usize) = ok idx
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  split
  · split
    · exact ⟨s.neighbour_hint.at, rfl⟩
    · exact places_place_of_loop0_ok s.neighbours_used addr s.neighbours.to_slice (by omega)
        s.neighbours_used.val 0#usize (by scalar_tac) (by scalar_tac)
  · exact places_place_of_loop1_ok s.neighbours_used addr s.neighbours.to_slice (by omega)
      s.neighbours_used.val 0#usize (by scalar_tac) (by scalar_tac)

private theorem places_nd_place_loop_ok (addr : U128) (cache : Slice nd.Neighbour6) :
    ∀ (m : Nat) (j : Usize), cache.length - j.val = m → j.val ≤ cache.length →
      ∃ idx, nd.Nd.place_loop addr cache j = ok idx ∧ idx.val ≤ cache.length := by
  intro m
  induction m with
  | zero =>
    intro j hj hle
    have hnot : ¬ j < Slice.len cache := by scalar_tac
    exact ⟨Slice.len cache, by rw [nd.Nd.place_loop.eq_1, ite_eq_right hnot], by simp⟩
  | succ m ih =>
    intro j hj hle
    have hlt : j < Slice.len cache := by scalar_tac
    obtain ⟨en, hen, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cache j (by omega))
    by_cases heq : en.address = addr
    · exact ⟨j, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, hen, Std.bind_ok,
        ite_eq_left heq], hle⟩
    · obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, hidx, hidxle⟩ := ih nxt (by scalar_tac) (by scalar_tac)
      exact ⟨idx, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, hen, Std.bind_ok,
        ite_eq_right heq, hnxt, Std.bind_ok]; exact hidx, hidxle⟩

theorem places_nd_place_ok (n : PNd) (addr : U128) :
    ∃ idx, nd.Nd.place Effect.Places.placesMem n addr = ok idx ∧
      idx.val ≤ n.cache.to_slice.length := by
  unfold nd.Nd.place
  change ∃ idx, (do
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref n.cache
    if addr = 0#u128 then ok (Slice.len cache)
    else nd.Nd.place_loop addr cache 0#usize) = ok idx ∧ idx.val ≤ n.cache.to_slice.length
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  by_cases h0 : addr = 0#u128
  · exact ⟨Slice.len n.cache.to_slice, by simp [h0], by simp⟩
  · simp only [h0, ↓reduceIte]
    exact places_nd_place_loop_ok addr n.cache.to_slice n.cache.to_slice.length 0#usize
      (by scalar_tac) (by scalar_tac)

/-- `Link::resolving` is total on `RouterLink` when `neighbours_used ≤ 8`. -/
theorem places_resolving_ok (s : PLink) (hop : fictionet_core.addresses.Address)
    (hused : s.neighbours_used.val ≤ 8) :
    ∃ b, Link.resolving Effect.Places.placesMem s hop = ok b := by
  unfold Link.resolving
  cases hop with
  | V4 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨at_, hat⟩ := places_place_of_ok s (core.num.U32.from_be_bytes a) hused
    simp only [hat, Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
    by_cases hge : at_ ≥ 8#usize
    · exact ⟨false, by simp [hge]⟩
    · have hlt : at_.val < s.neighbours.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s.neighbours.property]; scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ hlt)
      obtain ⟨bp, hbp⟩ : ∃ bp, pending n.kept = ok bp := by unfold pending; cases n.kept <;> exact ⟨_, rfl⟩
      simp only [hge, ↓reduceIte]
      change ∃ b, (do
        let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
        let n ← Slice.index_usize sl at_
        let b ← pending n.kept
        let b1 ← match n.want with | Want.No => ok false | Want.Yes => ok true
        ok (b && b1)) = ok b
      simp only [LinkLayerState.array_as_ref_eq, hn, hbp, Std.bind_ok]
      cases n.want <;> exact ⟨_, by simp only [Std.bind_ok]; rfl⟩
  | V6 a =>
    simp only [lift, Std.bind_ok]
    unfold nd.Nd.entry
    obtain ⟨idx, hidx, hidxle⟩ := places_nd_place_ok s.nd (core.num.U128.from_be_bytes a)
    simp only [hidx, LinkLayerState.array_as_ref_eq, Std.bind_ok]
    by_cases heq : idx = Slice.len s.nd.cache.to_slice
    · simp only [heq, ↓reduceIte, Std.bind_ok]; exact ⟨false, rfl⟩
    · have hlt : idx.val < s.nd.cache.to_slice.length := by
        have hne : idx.val ≠ s.nd.cache.to_slice.length := fun h =>
          heq (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact h))
        omega
      obtain ⟨en, hen, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice idx hlt)
      simp only [heq, ↓reduceIte, hen, Std.bind_ok]
      cases en.failed with
      | true => exact ⟨false, by simp only [↓reduceIte, Std.bind_ok]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        cases en.entry.reach <;> exact ⟨_, rfl⟩

private theorem places_failed4_loop_ok (now : U64) (addr : U32) (nbs : Slice Neighbour) :
    ∀ (k : Nat) (at_ : Usize), nbs.length - at_.val = k → at_.val ≤ nbs.length →
      ∃ b, Link.failed4_loop now addr nbs at_ = ok b := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < Slice.len nbs := by scalar_tac
    exact ⟨false, by rw [Link.failed4_loop.eq_1, ite_eq_right hnot]⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len nbs := by scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    rw [Link.failed4_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
    by_cases heq : n.failed.address = addr
    · simp only [heq, ↓reduceIte]
      by_cases hnow : now < n.failed.until
      · exact ⟨true, by simp [hnow]⟩
      · simp only [hnow, ↓reduceIte, hnxt, Std.bind_ok]; exact ih nxt (by scalar_tac) (by scalar_tac)
    · simp only [heq, ↓reduceIte, hnxt, Std.bind_ok]; exact ih nxt (by scalar_tac) (by scalar_tac)

/-- `Link::resolution_failed` is total on `RouterLink`. -/
theorem places_resolution_failed_ok (s : PLink) (hop : fictionet_core.addresses.Address) :
    ∃ b, Link.resolution_failed Effect.Places.placesMem s hop = ok b := by
  unfold Link.resolution_failed
  cases hop with
  | V4 a =>
    unfold Link.failed4
    simp only [lift, Std.bind_ok]
    change ∃ b, (do
      let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
      Link.failed4_loop s.now (core.num.U32.from_be_bytes a) nbs 0#usize) = ok b
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    exact places_failed4_loop_ok s.now (core.num.U32.from_be_bytes a) s.neighbours.to_slice
      s.neighbours.to_slice.length 0#usize (by scalar_tac) (by scalar_tac)
  | V6 a =>
    obtain ⟨idx, hidx, _⟩ := places_nd_place_ok s.nd (core.num.U128.from_be_bytes a)
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice nd.Neighbour6)
        s.nd.cache.to_slice idx = ok s.nd.cache.val[idx.val]? := by
      change ok s.nd.cache.to_slice.val[idx.val]? = _
      rw [Array.val_to_slice]
    simp only [LinkLayerState.array_as_ref_eq, lift, hidx, hget, Std.bind_ok]
    cases s.nd.cache.val[idx.val]? with
    | none => exact ⟨false, rfl⟩
    | some _ =>
      simp only [core.option.Option.is_some_and,
        Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool.call_once]
      split <;> exact ⟨_, rfl⟩

/-! ## 3. `RouterLink` `Link` invariant, `owed_up_len = 0`, and `pull` rank helpers -/

private theorem places_ask_at_frame {s s' : PLink} {at_ : U64}
    (h : Link.ask_at Effect.Places.placesMem s at_ = ok s') :
    s' = { s with arp_due := s'.arp_due } := by
  unfold Link.ask_at at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; rfl
  · obtain rfl := Library.ok_inj h; rfl

/-- `Link::header` preserves `PlacesLinkInv`, `owed_up_len`, and `now`. -/
theorem places_header_inv_frame {s s' : PLink}
    {req : fictionet_interface_packets.Frame U32}
    {ans : fictionet_core.layer.Sending
      fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem s req = ok (ans, s')) :
    PlacesLinkInv s' ∧ s' = { s with neighbour_hint := s'.neighbour_hint } := by
  have hfr := LinkEffect.header_frame Effect.Places.placesMem h
  rw [hfr]
  exact ⟨{ hinv with own_len_le := hinv.own_len_le }, rfl⟩

/-- `Link::resolve4` preserves `PlacesLinkInv`, never decreases `owed_up_len`, and keeps `now` on `RouterLink`. -/
theorem places_resolve4_inv_owed_up {s s' : PLink} {now : U64} {addr : U32}
    (hinv : PlacesLinkInv s)
    (h : Link.resolve4 Effect.Places.placesMem s now addr = ok s') :
    PlacesLinkInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.now = s.now := by
  have hdue : ∀ {sMid : PLink}, LinkEffect.Resolve4Due Effect.Places.placesMem s now sMid →
      PlacesLinkInv sMid ∧ s.owed_up_len.val ≤ sMid.owed_up_len.val ∧ sMid.now = s.now := by
    intro sMid due
    cases due with
    | skip _ => exact ⟨hinv, le_refl _, rfl⟩
    | @fail sMid _ r =>
      have hinv1 := Effect.Interface.places_fail_due_arp_inv hinv r
      have hfr := LinkEffect.fail_due_arp_frame Effect.Places.placesMem r
      have hge : s.owed_up_len.val ≤ sMid.owed_up_len.val := by
        have hloop : ∀ (k : Nat) (a b : PLink) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
            Link.fail_due_arp_loop Effect.Places.placesMem a now at_ = ok b →
            a.owed_up_len.val ≤ b.owed_up_len.val := by
          intro k; induction k with
          | zero =>
            intro a b at_ hk hle hr
            have hge8 : ¬ at_ < 8#usize := by intro h; have : at_.val < 8 := h; omega
            rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
              ite_eq_right hge8] at hr
            obtain rfl := Library.ok_inj hr; exact le_refl _
          | succ k ih =>
            intro a b at_ hk hle hr
            have hlt8 : at_ < 8#usize := by change at_.val < 8; omega
            rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
              ite_eq_left hlt8] at hr
            obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨n, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨waits, hwaits, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨nxt, hstep, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
            have hat1v := Library.add_val hat1; have h1v : (1#usize).val = 1 := rfl
            have hnxt : a.owed_up_len.val ≤ nxt.owed_up_len.val := by
              by_cases hw : waits = true
              · rw [ite_eq_left hw] at hstep
                by_cases h3 : n.sent = ARP_ATTEMPTS
                · rw [ite_eq_left h3] at hstep
                  obtain ⟨b1, _, hstep⟩ := Library.bind_ok_inv hstep
                  by_cases hb1 : b1 = true
                  · rw [ite_eq_left hb1] at hstep
                    by_cases hover : now ≥ n.failed.until
                    · rw [ite_eq_left hover] at hstep
                      obtain ⟨cap, _, hstep⟩ := Library.bind_ok_inv hstep
                      obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                      simp only [Std.uncurry_apply_pair] at hstep
                      cases (LinkEffect.queue_up_effect Effect.Places.placesMem a _ cap went queued).mp hqu with
                      | full _ =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hstep; obtain rfl := Library.ok_inj hstep
                        exact le_refl _
                      | queued _ _ _ _ _ hcnt =>
                        simp only [↓reduceIte] at hstep
                        obtain ⟨⟨_, _⟩, _, hstep⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hstep
                        obtain ⟨⟨_, _⟩, _, hstep⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hstep
                        obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
                        obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
                        obtain rfl := Library.ok_inj hstep
                        dsimp only; omega
                    · rw [ite_eq_right hover] at hstep; obtain rfl := Library.ok_inj hstep; exact le_refl _
                  · rw [ite_eq_right hb1] at hstep; obtain rfl := Library.ok_inj hstep; exact le_refl _
                · rw [ite_eq_right h3] at hstep; obtain rfl := Library.ok_inj hstep; exact le_refl _
              · rw [ite_eq_right hw] at hstep; obtain rfl := Library.ok_inj hstep; exact le_refl _
            exact hnxt.trans (ih nxt b at1 (by omega) (by omega) hr)
        exact hloop 8 s sMid 0#usize rfl (by decide) r
      exact ⟨hinv1, hge, by rw [hfr]⟩
  cases (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s').mp h with
  | group _ => exact ⟨hinv, le_refl _, rfl⟩
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due =>
    obtain ⟨hinv1, hge1, hnow1⟩ := hdue due
    rw [places_ask_at_frame ask]
    exact ⟨{ hinv1 with own_len_le := hinv1.own_len_le }, hge1, hnow1⟩
  | @taken sMid _ _ _ p _ _ _ _ _ _ tail due =>
    obtain ⟨hinv1, hge1, hnow1⟩ := hdue due
    cases tail with
    | noCredit _ _ _ _ => exact ⟨hinv1, hge1, hnow1⟩
    | @write rows _ _ _ _ _ used1 _ _ _ asRef read _ nextUsed forget _ _ _ ask =>
      obtain rfl := Library.ok_inj ((LinkLayerState.array_as_ref_eq sMid.neighbours).symm.trans asRef)
      have hplt : p.val < 8 := by
        by_contra hge
        have hnone : sMid.neighbours.val[p.val]? = none :=
          List.getElem?_eq_none (by rw [sMid.neighbours.property]; scalar_tac)
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hnone] at read
      obtain ⟨u', hu', hu'v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      have hu_eq : used1 = u' := Library.ok_inj (nextUsed.symm.trans hu')
      have hgrown : (LinkEffect.grownUsed sMid.neighbours_used used1).val ≤ 8 := by
        unfold LinkEffect.grownUsed
        split
        · rw [hu_eq]; scalar_tac
        · exact hinv1.neighbours_used_le
      rw [LinkEffect.forget_neighbour_hint_eq] at forget
      obtain rfl := Library.ok_inj forget
      rw [places_ask_at_frame ask]
      exact ⟨{ hinv1 with neighbours_used_le := hgrown }, hge1, hnow1⟩

/-- `Link::want` preserves `PlacesLinkInv`, never decreases `owed_up_len`, and keeps `now ≤ s'.now` given `resolve6`
preservation. -/
theorem places_want_inv_owed_up {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s)
    (hres6 : ∀ l t a l', PlacesLinkInv l →
      discovery.Link.resolve6 Effect.Places.placesMem l t a = ok l' →
      PlacesLinkInv l' ∧ l'.owed_up_len = l.owed_up_len ∧ l'.now = l.now)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem s now req = ok s') :
    PlacesLinkInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s.now.val ≤ s'.now.val := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    exact ⟨{ hinv with own_len_le := hinv.own_len_le }, le_refl _, le_refl _⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have hs_eth : PlacesLinkInv { s with medium := .Ethernet } :=
      { hinv with own_len_le := hinv.own_len_le }
    have hs1inv : PlacesLinkInv s1 :=
      Effect.Interface.places_advance_inv hs_eth hadv
    have hadv_eq : s1 = LinkEffect.advancedLink { s with medium := .Ethernet } now := by
      rw [LinkEffect.advance_eq] at hadv; exact (Library.ok_inj hadv).symm
    have hs1now : s.now.val ≤ s1.now.val := by
      rw [hadv_eq]; unfold LinkEffect.advancedLink LinkEffect.advancedNow; dsimp only; split <;> scalar_tac
    have hs1up : s1.owed_up_len = s.owed_up_len := by rw [hadv_eq]; rfl
    cases hnh : req.next_hop with
    | V4 a =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      obtain ⟨hinv', hup', hnow'⟩ := places_resolve4_inv_owed_up hs1inv h
      exact ⟨hinv', by rw [← hs1up]; exact hup', by rw [hnow']; exact hs1now⟩
    | V6 a =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      obtain ⟨hinv', hup', hnow'⟩ := hres6 s1 s1.now (core.num.U128.from_be_bytes a) s' hs1inv h
      exact ⟨hinv', by rw [hup', hs1up], by rw [hnow']; exact hs1now⟩

/-- `Link::wrap` preserves `PlacesLinkInv`, `owed_up_len`, and `now ≤ s'.now` given `sending6`
preservation. -/
theorem places_wrap_inv_owed_up {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : PlacesLinkInv s)
    (hsending6 : ∀ l t hop dst l', PlacesLinkInv l →
      discovery.Link.sending6 Effect.Places.placesMem l t hop dst = ok l' →
      PlacesLinkInv l' ∧ l'.owed_up_len = l.owed_up_len ∧ l'.now = l.now)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem s now req out = ok (s', out')) :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s.now.val ≤ s'.now.val := by
  cases LinkEffect.wrap_to_run Effect.Places.placesMem h with
  | bare _ => exact ⟨hinv, rfl, le_refl _⟩
  | unknown _ hasked =>
    rw [LinkEffect.destination_for_send_frame hasked]
    exact ⟨{ hinv with own_len_le := hinv.own_len_le }, rfl, le_refl _⟩
  | @resolved _ next _ _ _ hasked hwrote =>
    have hfr := LinkEffect.destination_for_send_frame hasked
    have hnext : PlacesLinkInv next := by rw [hfr]; exact { hinv with own_len_le := hinv.own_len_le }
    cases LinkEffect.wrap_resolved_to_run Effect.Places.placesMem hwrote with
    | bare _ => rw [hfr]; exact ⟨{ hinv with own_len_le := hinv.own_len_le }, rfl, le_refl _⟩
    | v4 _ _ _ _ => rw [hfr]; exact ⟨{ hinv with own_len_le := hinv.own_len_le }, rfl, le_refl _⟩
    | v6 _ _ hwrap6 _ _ =>
      unfold Link.wrapping6 at hwrap6
      obtain ⟨s2, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
      obtain ⟨dst, _, hwrap6⟩ := Library.bind_ok_inv hwrap6
      have hs2inv := Effect.Interface.places_advance_inv hnext hadv
      rw [LinkEffect.advance_eq] at hadv
      obtain rfl := Library.ok_inj hadv
      obtain ⟨hinv', hup', hnow'⟩ := hsending6 _ _ _ dst s' hs2inv hwrap6
      have hnow_le : s.now.val ≤ (LinkEffect.advancedLink next (Machines.callNow now)).now.val := by
        change s.now.val ≤ (LinkEffect.advancedNow next.now (Machines.callNow now)).val
        rw [LinkEffect.advancedNow_val, congrArg Link.now hfr]
        exact Nat.le_max_right _ _
      exact ⟨hinv', by rw [hup']; change next.owed_up_len = s.owed_up_len; rw [hfr],
        by rw [hnow']; exact hnow_le⟩

/-- `Link::pull` preserves `PlacesLinkInv` on `RouterLink` given only `discovery::Link::timers`
preservation (discharging `owe_parameters` automatically via `places_default_router_zero`). -/
theorem places_pull_inv_of_timers {s s' : PLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hinv : PlacesLinkInv s)
    (htimers : ∀ l t l', PlacesLinkInv l →
      discovery.Link.timers Effect.Places.placesMem l t = ok l' → PlacesLinkInv l')
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (p, s')) :
    PlacesLinkInv s' :=
  Effect.Interface.places_pull_inv hinv htimers
    (fun l _ hl hroom howe => Effect.Interface.places_owe_parameters_inv hl hroom
      (fun _ hr => Library.ok_inj (hr.symm.trans (places_default_router_zero l hl))) howe) h

/-- On a `PlacesLinkInv` link where `timers` and `fail_due_arp` add no new upward notices at `now`,
any `Pulled.Up` pop strictly decreases `owed_up_len` (since `default_router = 0 = router_told`
so `retryAfterPop` never re-enqueues a parameters notice). -/
theorem places_pull_up_decreases_owed_up {s s' : PLink} {now : U64}
    {report : fictionet_interface_packets.ToIp (Slice U8)}
    (hinv : PlacesLinkInv s)
    (htimers : ∀ l t l', PlacesLinkInv l →
      discovery.Link.timers Effect.Places.placesMem l t = ok l' →
      PlacesLinkInv l' ∧ l'.owed_up_len.val ≤ l.owed_up_len.val)
    (hfail : ∀ l t l', PlacesLinkInv l →
      Link.fail_due_arp Effect.Places.placesMem l t = ok l' →
      l'.owed_up_len.val ≤ l.owed_up_len.val)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (.Up report, s')) :
    s'.owed_up_len.val < s.owed_up_len.val := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [Effect.Interface.places_pull_quiet s now hq] at h
    obtain ⟨hbad, _⟩ := Library.ok_pair_inj h
    cases hbad
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at h
    cases (LinkEffect.pull_owed_effect Effect.Places.placesMem s now (.Up report) s').mp h with
    | @up timed swept _ _ _ _ start len passes _ _ _ _ hcount hretry =>
      have h1 : PlacesLinkInv (LinkEffect.advancedLink s now) :=
        { hinv with own_len_le := hinv.own_len_le }
      have h2 : PlacesLinkInv timed ∧ timed.owed_up_len.val ≤ s.owed_up_len.val := by
        have ht := passes.timers
        split at ht
        · exact htimers (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now timed h1 ht
        · obtain rfl := Library.ok_inj ht; exact ⟨h1, le_refl _⟩
      have h3inv : PlacesLinkInv swept := by
        have ha := passes.arp
        split at ha
        · exact Effect.Interface.places_fail_due_arp_inv h2.1 ha
        · obtain rfl := Library.ok_inj ha; exact h2.1
      have h3up : swept.owed_up_len.val ≤ s.owed_up_len.val := by
        have ha := passes.arp
        split at ha
        · exact (hfail timed (LinkEffect.advancedLink s now).now swept h2.1 ha).trans h2.2
        · obtain rfl := Library.ok_inj ha; exact h2.2
      let popped : PLink := { swept with owed_up_start := start, owed_up_len := len }
      have hpop_eq : s' = popped := by
        cases hmed : swept.medium with
        | Ip =>
          rw [LinkEffect.retryAfterPop_bare Effect.Places.placesMem (popped := popped) hmed rfl] at hretry
          exact (Library.ok_inj hretry).symm
        | Ethernet =>
          rw [LinkEffect.retryAfterPop_ethernet Effect.Places.placesMem (popped := popped) hmed rfl] at hretry
          split at hretry
          · rw [places_default_router_zero swept h3inv, Std.bind_ok, h3inv.router_told_zero] at hretry
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hretry
            exact (Library.ok_inj hretry).symm
          · exact (Library.ok_inj hretry).symm
      rw [hpop_eq]
      change len.val < s.owed_up_len.val
      omega

end RouterProofs.Top

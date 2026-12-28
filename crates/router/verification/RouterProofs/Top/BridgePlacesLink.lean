import RouterProofs.Top.BridgePlacesRing
import RouterProofs.Top.Settles
import LinkLayer.Effect.Header
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Nd.DrawFrom
import LinkLayer.Effect.Nd.DrawNonceFrom
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue.Scheduling

/-! # Router `Places` ND, address-call, and settling helpers

Discharges totality and `Effect.Interface.PlacesLinkInv` preservation for
`nd::Nd` queries, `discovery::Link::request`, and `Link::call` on address
operations (`Address4` and `Address`), together with settling helpers feeding
`Top/BridgePlaces` and `Top/Settles`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem u64_max_val_num : core.num.U64.MAX.val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

/-! ## 3. `nd::Nd` queries and `discovery::Link::request` totality on router `Places` -/

theorem places_nd_owned_ok (n : PNd) (hown : n.own_len.val ≤ 8) :
    ∃ s, nd.Nd.owned Effect.Places.placesMem n = ok s ∧ s.length = n.own_len.val := by
  unfold nd.Nd.owned
  change ∃ s, (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref n.own
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sl
      { «end» := n.own_len }) = ok s ∧ _
  have hl : n.own_len.val ≤ n.own.to_slice.length := by
    simp [Slice.length, Array.val_to_slice, n.own.property]; exact hown
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq,
    exists_eq_left']
  simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice, n.own.property]
  scalar_tac

private theorem assigned_source_loop_ok (owned : Slice nd.Own) :
    ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      ∃ a, nd.Nd.assigned_source_loop owned at_ = ok a := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < Slice.len owned := by scalar_tac
    exact ⟨0#u128, by rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right hnot]⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len owned := by scalar_tac
    obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned at_ (by omega))
    rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt, ho, Std.bind_ok]
    cases o.state with
    | Assigned => exact ⟨o.address, by simp only [Std.bind_ok, ↓reduceIte]⟩
    | Tentative | Duplicate =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)

theorem places_nd_assigned_source_ok (n : PNd) (hown : n.own_len.val ≤ 8) :
    ∃ a, nd.Nd.assigned_source Effect.Places.placesMem n = ok a := by
  unfold nd.Nd.assigned_source
  obtain ⟨owned, howned, _⟩ := places_nd_owned_ok n hown
  rw [howned, Std.bind_ok]
  exact assigned_source_loop_ok owned owned.length 0#usize (by scalar_tac) (by scalar_tac)

private theorem has_tentative_loop_ok (owned : Slice nd.Own) :
    ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      ∃ b, nd.Nd.has_tentative_loop owned at_ = ok b := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < Slice.len owned := by scalar_tac
    exact ⟨false, by rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_right hnot]⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len owned := by scalar_tac
    obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned at_ (by omega))
    rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho, Std.bind_ok]
    cases o.state with
    | Tentative => exact ⟨true, by simp only [Std.bind_ok, ↓reduceIte]⟩
    | Assigned | Duplicate =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)

theorem places_nd_has_tentative_ok (n : PNd) (hown : n.own_len.val ≤ 8) :
    ∃ b, nd.Nd.has_tentative Effect.Places.placesMem n = ok b := by
  unfold nd.Nd.has_tentative
  obtain ⟨owned, howned, _⟩ := places_nd_owned_ok n hown
  rw [howned, Std.bind_ok]
  exact has_tentative_loop_ok owned owned.length 0#usize (by scalar_tac) (by scalar_tac)

private theorem nd_place_loop_ok (address : U128) (cache : Slice nd.Neighbour6) :
    ∀ (k : Nat) (at_ : Usize), cache.length - at_.val = k → at_.val ≤ cache.length →
      ∃ idx, nd.Nd.place_loop address cache at_ = ok idx ∧ idx.val ≤ cache.length := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < Slice.len cache := by scalar_tac
    exact ⟨Slice.len cache, by rw [nd.Nd.place_loop.eq_1, ite_eq_right hnot], by simp⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len cache := by scalar_tac
    obtain ⟨en, hen, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache at_ (by omega))
    by_cases heq : en.address = address
    · exact ⟨at_, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, hen, Std.bind_ok,
        ite_eq_left heq], hle⟩
    · obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, hidx, hidxle⟩ := ih nxt (by scalar_tac) (by scalar_tac)
      exact ⟨idx, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, hen, Std.bind_ok,
        ite_eq_right heq, hnxt, Std.bind_ok]; exact hidx, hidxle⟩

theorem places_nd_resolved_ok (n : PNd) (address : U128) :
    ∃ hw, nd.Nd.resolved Effect.Places.placesMem n address = ok hw := by
  unfold nd.Nd.resolved nd.Nd.entry nd.Nd.place
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  obtain ⟨idx, hidx, hidxle⟩ : ∃ idx,
      (if address = 0#u128 then ok (Slice.len n.cache.to_slice)
       else nd.Nd.place_loop address n.cache.to_slice 0#usize) = ok idx ∧
      idx.val ≤ n.cache.to_slice.length := by
    by_cases h0 : address = 0#u128
    · exact ⟨Slice.len n.cache.to_slice, by simp [h0], by simp⟩
    · simp only [h0, ↓reduceIte]
      exact nd_place_loop_ok address n.cache.to_slice n.cache.to_slice.length 0#usize
        (by scalar_tac) (by scalar_tac)
  simp only [hidx, Std.bind_ok]
  by_cases heq : idx = Slice.len n.cache.to_slice
  · simp only [heq, ↓reduceIte, Std.bind_ok]; exact ⟨none, rfl⟩
  · have hlt : idx.val < n.cache.to_slice.length := by
      have hne : idx.val ≠ n.cache.to_slice.length := fun h =>
        heq (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact h))
      omega
    obtain ⟨en, hen, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec n.cache.to_slice idx hlt)
    simp only [heq, ↓reduceIte, hen, Std.bind_ok]
    cases en.failed with
    | true => exact ⟨none, by simp only [↓reduceIte, Std.bind_ok]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      cases en.entry.reach with
      | Incomplete => exact ⟨none, by simp only [Std.bind_ok, ↓reduceIte]⟩
      | Reachable | Stale | Delay | Probe =>
        exact ⟨some en.entry.link, by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]⟩

theorem places_own_place_ok (n : PNd) (address : U128) (hown : n.own_len.val ≤ 8) :
    ∃ idx, nd.Nd.own_place Effect.Places.placesMem n address = ok idx ∧ idx.val ≤ n.own_len.val := by
  unfold nd.Nd.own_place nd.own_place_in
  obtain ⟨owned, howned, hlen⟩ := places_nd_owned_ok n hown
  obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_in_loop_spec owned address
    owned.length 0#usize (by scalar_tac) (by scalar_tac)
  refine ⟨idx, by simp only [howned, Std.bind_ok, hpost.run], ?_⟩
  have hle : idx.val ≤ owned.val.length := hpost.idx_le
  simpa [Slice.length, hlen] using hle

private theorem active_at_ok (t : U64) : ∃ r, discovery.active_at t = ok r := by
  unfold discovery.active_at
  by_cases h : t = core.num.U64.MAX
  · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by have := u64_max_val_num; scalar_tac))
    exact ⟨r, by simp [h, hr]⟩
  · exact ⟨t, by simp [h]⟩

private theorem places_next_due_loop1_ok (s : PLink) (hown : s.nd.own_len.val ≤ 8) :
    ∀ (k : Nat) (due : U64) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      ∃ d, discovery.Link.next_due_loop1 Effect.Places.placesMem s.medium s.receive_limit
        s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
        s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint
        s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random
        s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled
        s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed
        s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices
        s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
        due s.nd.cache.to_slice place = ok d := by
  have h8 : s.nd.cache.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  have hns_bind : ∀ (s0 : PLink) (n0 : nd.Neighbour6) (g : U64 → Result U64) (k : U64 → Result U64),
      s0.nd.own_len.val ≤ 8 → (∀ r, ∃ d, Std.bind (g r) k = ok d) →
      ∃ d, Std.bind (Std.bind (discovery.Link.ns_due Effect.Places.placesMem s0 n0) g) k = ok d := by
    intro s0 n0 g k hown0 hf
    have hns : ∃ r, discovery.Link.ns_due Effect.Places.placesMem s0 n0 = ok r := by
      unfold discovery.Link.ns_due discovery.Link.ns_ready_at when_ready_at
      obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s0.nd hown0
      obtain ⟨tent, htent⟩ := places_nd_has_tentative_ok s0.nd hown0
      simp only [hsrc, htent, Std.bind_ok]
      split
      · exact ⟨core.num.U64.MAX, rfl⟩
      · cases n0.ns_spaced_from <;> (simp only [Std.bind_ok]; exact active_at_ok _)
    obtain ⟨r, hr⟩ := hns
    rw [hr, Std.bind_ok]
    exact hf r
  intro k
  induction k with
  | zero =>
    intro due place hk hle
    have hnot : ¬ place < Slice.len s.nd.cache.to_slice := by
      have := Slice.len_val s.nd.cache.to_slice
      simp only [Slice.length] at h8
      scalar_tac
    exact ⟨due, by rw [discovery.Link.next_due_loop1.eq_1, ite_eq_right hnot]⟩
  | succ k ih =>
    intro due place hk hle
    have hlt : place < Slice.len s.nd.cache.to_slice := by
      have := Slice.len_val s.nd.cache.to_slice
      simp only [Slice.length] at h8
      scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by omega))
    obtain ⟨p1, hp1, hp1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
    have hstep : ∀ d1, ∃ d, discovery.Link.next_due_loop1 Effect.Places.placesMem s.medium
        s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
        s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint
        s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random
        s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled
        s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed
        s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices
        s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
        d1 s.nd.cache.to_slice p1 = ok d :=
      fun d1 => ih d1 p1 (by scalar_tac) (by scalar_tac)
    rw [discovery.Link.next_due_loop1.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
    by_cases hnz : (n.address != 0#u128) = true
    · simp only [hnz, ↓reduceIte]
      set d2 : U64 := if n.deadline < due then n.deadline else due
      have hd2 : (if n.deadline < due then ok n.deadline else ok due) = ok d2 := by
        dsimp only [d2]; split <;> rfl
      simp only [hd2, Std.bind_ok]
      cases n.want_ns with
      | Nothing =>
        simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, hp1]
        exact hstep d2
      | Multicast | Unicast =>
        simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        apply hns_bind _ _ _ _ hown
        intro r
        split <;> (simp only [hp1, Std.bind_ok]; exact hstep _)
    · rw [ite_eq_right hnz, Std.bind_ok, hp1, Std.bind_ok]
      exact hstep due

theorem places_next_due_ok (s : PLink) (hown : s.nd.own_len.val ≤ 8) :
    ∃ d, discovery.Link.next_due Effect.Places.placesMem s = ok d := by
  unfold discovery.Link.next_due
  obtain ⟨owned, howned, _⟩ := places_nd_owned_ok s.nd hown
  obtain ⟨d0, hd0⟩ := LinkLayerNdCore.next_due_loop0_spec owned owned.val.length s.nd.solicit_at
    0#usize (by scalar_tac) (by scalar_tac)
  obtain ⟨d1, hd1⟩ := places_next_due_loop1_ok s hown 8 d0 0#usize rfl (by decide)
  have h2 : s.nd.routers.to_slice.val.length = 2 := by
    simp [Array.val_to_slice, s.nd.routers.property]
  obtain ⟨d2, hd2⟩ := LinkLayerNdCore.next_due_loop2_spec s.nd.routers.to_slice h2 2 d1 0#usize
    rfl (by decide)
  change ∃ d, (do
    let owned ← nd.Nd.owned Effect.Places.placesMem s.nd
    let due ← discovery.Link.next_due_loop0 s.nd.solicit_at owned 0#usize
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
    let due1 ← discovery.Link.next_due_loop1 Effect.Places.placesMem s.medium s.receive_limit
      s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
      s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint
      s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
      s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
      s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random
      s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled
      s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed
      s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices
      s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral due cache 0#usize
    let routers ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers
    discovery.Link.next_due_loop2 due1 routers 0#usize) = ok d
  exact ⟨d2, by simp only [howned, hd0.run, LinkLayerState.array_as_ref_eq, hd1, hd2.run, Std.bind_ok]⟩

private theorem places_withdraw_own_loop_ok (len : Usize) (hlen : len.val ≤ 8) :
    ∀ (k : Nat) (own : Std.Array nd.Own 8#usize) (at_ : Usize),
      at_.val < len.val → len.val - 1 - at_.val = k →
      ∃ out, discovery.Link.withdraw_own_loop Effect.Places.placesMem own len at_ = ok out := by
  intro k
  induction k with
  | zero =>
    intro own at_ hat hk
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hnot : ¬ nxt < len := by scalar_tac
    exact ⟨own, by rw [discovery.Link.withdraw_own_loop.eq_1, hnxt, Std.bind_ok, ite_eq_right hnot]⟩
  | succ k ih =>
    intro own at_ hat hk
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hlt : nxt < len := by scalar_tac
    have h8 : own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, own.property]
    obtain ⟨v, hv, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec own.to_slice nxt (by rw [h8]; scalar_tac))
    obtain ⟨s2, hs2, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec own.to_slice at_ v (by rw [h8]; omega))
    obtain ⟨out, hout⟩ := ih (LinkLayerState.arrayMutBack own s2) nxt (by scalar_tac) (by scalar_tac)
    refine ⟨out, ?_⟩
    rw [discovery.Link.withdraw_own_loop.eq_1, hnxt, Std.bind_ok, ite_eq_left hlt]
    change (do
      let s ← Array.Insts.CoreConvertAsRefSlice.as_ref own
      let next ← Slice.index_usize s nxt
      let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut own
      let s2 ← Slice.update s1 at_ next
      discovery.Link.withdraw_own_loop Effect.Places.placesMem (back s2) len nxt) = ok out
    simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, hv, hs2,
      Std.bind_ok, Std.uncurry_apply_pair]
    exact hout

theorem places_withdraw_own_ok_inv (s : PLink) (address : U128)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ s', discovery.Link.withdraw_own Effect.Places.placesMem s address = ok s' ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len = s.owed_len := by
  unfold discovery.Link.withdraw_own
  obtain ⟨at_, hat, hatle⟩ := places_own_place_ok s.nd address hinv.own_len_le
  simp only [hat, Std.bind_ok]
  by_cases heq : at_ = s.nd.own_len
  · exact ⟨s, by simp [heq], hinv, rfl⟩
  · simp only [heq, ↓reduceIte]
    have hlt : at_.val < s.nd.own_len.val := by
      have hne : at_.val ≠ s.nd.own_len.val := fun h => heq (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨t, ht⟩ := places_withdraw_own_loop_ok s.nd.own_len hinv.own_len_le
      (s.nd.own_len.val - 1 - at_.val) s.nd.own at_ hlt rfl
    obtain ⟨i, hi, hiv⟩ := Library.sub_ok s.nd.own_len 1#usize (by scalar_tac)
    have h8 : t.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, t.property]
    obtain ⟨s1, hs1, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec t.to_slice i nd.NO_OWN (by rw [h8]; have := hinv.own_len_le; scalar_tac))
    let t1 := LinkLayerState.arrayMutBack t s1
    let g1 := core.num.U64.wrapping_add s.nd.generation 1#u64
    have hown1 : i.val ≤ 8 := by have := hinv.own_len_le; scalar_tac
    obtain ⟨due, hdue⟩ := places_next_due_ok
      { s with nd := { s.nd with own := t1, own_len := i, generation := g1 } } hown1
    dsimp only [t1, g1] at hdue
    refine ⟨{ s with nd := { s.nd with own := t1, own_len := i, generation := g1 }, due := due },
      ?_, { hinv with own_len_le := hown1 }, rfl⟩
    simp only [ht, hi, LinkLayerState.array_as_mut_eq, hs1, lift, hdue, Std.bind_ok,
      Std.uncurry_apply_pair]
    rfl

theorem places_owe_up_ok_inv (s : PLink) (item : OwedUp)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ b s', Link.owe_up Effect.Places.placesMem s item = ok (b, s') ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len = s.owed_len := by
  have hlim : s.upward_notices.val ≤ 32 := by rw [hinv.upward_notices_eq]; decide
  by_cases hroom : s.owed_up_len.val < s.upward_notices.val
  · have hfits : s.owed_up_start.val + s.owed_up_len.val ≤ Usize.max := by
      have := hinv.owed_up_start_lt; have := hinv.owed_up_len_le; scalar_tac
    let pval := if 32 ≤ s.owed_up_start.val + s.owed_up_len.val
      then s.owed_up_start.val + s.owed_up_len.val - 32
      else s.owed_up_start.val + s.owed_up_len.val
    have hp32 : pval < 32 := by
      dsimp only [pval]; have := hinv.owed_up_start_lt; split <;> omega
    let place : Usize := UScalar.ofNatCore pval (by scalar_tac)
    have hplacev : place.val = pval := rfl
    have h32 : s.owed_up.to_slice.length = 32 := by
      simp [Slice.length, Array.val_to_slice, s.owed_up.property]
    obtain ⟨ring', hwrite, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s.owed_up.to_slice place item (by rw [h32, hplacev]; exact hp32))
    let len : Usize := UScalar.ofNatCore (s.owed_up_len.val + 1) (by scalar_tac)
    have hqu : Link.queue_up Effect.Places.placesMem s item s.upward_notices =
        ok (true, { s with
                    owed_up := LinkLayerState.arrayMutBack s.owed_up ring',
                    owed_up_len := len }) :=
      (LinkEffect.queue_up_effect Effect.Places.placesMem s item s.upward_notices true _).mpr
        (.queued hroom (Effect.Interface.places_up_capacity_eq s) hfits hplacev
          (LinkLayerState.array_as_mut_eq s.owed_up) hwrite rfl)
    exact ⟨true, _, (LinkEffect.owe_up_run Effect.Places.placesMem).mpr hqu,
      { hinv with owed_up_len_le := (show s.owed_up_len.val + 1 ≤ 32 by omega) }, rfl⟩
  · have hqu : Link.queue_up Effect.Places.placesMem s item s.upward_notices = ok (false, s) :=
      (LinkEffect.queue_up_effect Effect.Places.placesMem s item s.upward_notices false s).mpr
        (.full (Nat.le_of_not_lt hroom))
    exact ⟨false, s, (LinkEffect.owe_up_run Effect.Places.placesMem).mpr hqu, hinv, rfl⟩

theorem places_install6_ok_inv (s : PLink) (now : U64) (address : U128) (anycast : Bool)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ s', discovery.Link.install Effect.Places.placesMem s now address anycast = ok s' ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  have hbind_post : ∀ {α : Type _} {P : α → Prop} (m : Result α) (f : α → Result PLink),
      (∃ a, m = ok a ∧ P a) →
      (∀ a, P a → ∃ s', f a = ok s' ∧ Effect.Interface.PlacesLinkInv s' ∧
        s'.owed_len.val ≤ s.owed_len.val) →
      ∃ s', Std.bind m f = ok s' ∧ Effect.Interface.PlacesLinkInv s' ∧
        s'.owed_len.val ≤ s.owed_len.val := by
    intro α P m f hm hf
    obtain ⟨a, ha, hpa⟩ := hm
    rw [ha, Std.bind_ok]
    exact hf a hpa
  unfold discovery.Link.install
  have hdis : Link.ipv6_disabled Effect.Places.placesMem s =
      ok (decide (s.device_mtu < nd.MIN_LINK_MTU)) := rfl
  have hmcast : ∃ b1, nd.is_multicast address = ok b1 := by
    unfold nd.is_multicast
    have hsp : (address >>> 120#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨i, hi, _⟩ := LinkStationSend.ok_of_spec hsp
    exact ⟨i = 255#u128, by simp only [hi, Std.bind_ok]⟩
  obtain ⟨b1, hb1⟩ := hmcast
  simp only [hdis, hb1, Std.bind_ok]
  split
  · exact ⟨s, rfl, hinv, le_refl _⟩
  · obtain ⟨prev, hprev, hprevle⟩ := places_own_place_ok s.nd address hinv.own_len_le
    simp only [hprev, Std.bind_ok]
    refine hbind_post (P := fun _ => True) _ _ ?_ ?_
    · by_cases hlt : prev < s.nd.own_len
      · have h8 : s.nd.own.to_slice.length = 8 := by
          simp [Slice.length, Array.val_to_slice, s.nd.own.property]
        obtain ⟨old, hold, _⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.own.to_slice prev
            (by rw [h8]; have := hinv.own_len_le; scalar_tac))
        simp only [hlt, ↓reduceIte, LinkLayerState.array_as_ref_eq, hold, Std.bind_ok]
        cases old.state <;> exact ⟨_, by simp only [Std.bind_ok]; rfl, trivial⟩
      · exact ⟨false, by simp only [hlt, ↓reduceIte], trivial⟩
    · intro keep _
      obtain ⟨s1, hs1, hs1inv, hs1owed⟩ : ∃ s1,
          (if keep then ok s else discovery.Link.drop_owed_na Effect.Places.placesMem s address) = ok s1 ∧
          Effect.Interface.PlacesLinkInv s1 ∧ s1.owed_len.val ≤ s.owed_len.val := by
        cases keep with
        | true => exact ⟨s, rfl, hinv, le_refl _⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact places_drop_owed_na_ok_inv s address hinv
      obtain ⟨s2, hs2, hs2inv, hs2owed⟩ := places_withdraw_own_ok_inv s1 address hs1inv
      have hcap : nd.Nd.own_capacity Effect.Places.placesMem s2.nd = ok 8#usize := by
        unfold nd.Nd.own_capacity
        simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
        exact congrArg ok (UScalar.eq_of_val_eq
          (by simp [Slice.len, Array.val_to_slice, s2.nd.own.property]))
      simp only [hs1, hs2, hcap, Std.bind_ok]
      by_cases hfull : s2.nd.own_len = 8#usize
      · exact ⟨s2, by simp [hfull], hs2inv, by rw [hs2owed]; exact hs1owed⟩
      · simp only [hfull, ↓reduceIte]
        have hlt8 : s2.nd.own_len.val < 8 := by
          have hle := hs2inv.own_len_le
          have hne : s2.nd.own_len.val ≠ 8 := fun h => hfull (UScalar.eq_of_val_eq h)
          omega
        refine hbind_post (P := fun _ => True) _ _ ?_ ?_
        · cases s2.medium <;> exact ⟨_, rfl, trivial⟩
        · rintro ⟨m, eth⟩ _
          simp only [Std.uncurry_apply_pair]
          refine hbind_post (P := fun _ => True) _ _ ?_ ?_
          · cases s2.nd.enabled <;> exact ⟨_, rfl, trivial⟩
          · rintro ⟨e, ben⟩ _
            simp only [Std.uncurry_apply_pair]
            refine hbind_post (P := fun s3 => Effect.Interface.PlacesLinkInv s3 ∧
                s3.nd.own_len = s2.nd.own_len ∧ s3.owed_len = s2.owed_len) _ _ ?_ ?_
            · by_cases hcond : (eth && ben) = true
              · rw [ite_eq_left hcond]
                obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
                  (U64.sub_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
                    (by unfold nd.MAX_RTR_SOLICITATION_DELAY_MS; decide))
                have hi1val : i1.val = 999 := by
                  have h1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS.val = 1000 := by
                    unfold nd.MAX_RTR_SOLICITATION_DELAY_MS; decide
                  scalar_tac
                obtain ⟨i2, rnd', hdraw, hdrawRun⟩ := LinkEffect.Nd.draw_spec Effect.Places.placesMem
                  { s2.nd with enabled := nd.Enabled.Yes, enabled_at := now } i1 hs2inv.random_ok
                dsimp only at hdraw
                have hi2le : i2.val ≤ i1.val := hdrawRun.le (by scalar_tac)
                obtain ⟨delay, hdelay, _⟩ := LinkStationSend.ok_of_spec
                  (U64.add_spec (x := 1#u64) (y := i2) (by
                    have hmv : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
                    scalar_tac))
                obtain ⟨i4, hi4⟩ := active_at_ok (core.num.U64.saturating_add now delay)
                simp only [hi1, hdraw, hdelay, lift, hi4, Std.bind_ok, Std.uncurry_apply_pair]
                unfold Link.schedule
                split <;> exact ⟨_, rfl, { hs2inv with random_ok := hdrawRun.ok }, rfl, rfl⟩
              · rw [ite_eq_right hcond]
                exact ⟨_, rfl, { hs2inv with own_len_le := hs2inv.own_len_le }, rfl, rfl⟩
            · rintro s3 ⟨hs3inv, hs3own, hs3owed⟩
              obtain ⟨own, s4, hnew, hs4inv, hs4own, hs4owed⟩ : ∃ own s4,
                  discovery.Link.new_own Effect.Places.placesMem s3 now address anycast = ok (own, s4) ∧
                  Effect.Interface.PlacesLinkInv s4 ∧ s4.nd.own_len = s3.nd.own_len ∧
                  s4.owed_len = s3.owed_len := by
                unfold discovery.Link.new_own nd.needs_dad
                cases s3.medium with
                | Ethernet =>
                  simp only [Std.bind_ok, Std.uncurry_apply_pair]
                  split
                  · obtain ⟨at_, hat_⟩ := active_at_ok now
                    obtain ⟨nonce, non', hnonce, hnonceRun⟩ :=
                      LinkEffect.Nd.draw_nonce_spec Effect.Places.placesMem s3.nd hs3inv.nonces_ok
                    simp only [hat_, hnonce, Std.bind_ok, Std.uncurry_apply_pair]
                    unfold Link.schedule
                    split <;> (
                      simp only [Std.bind_ok]
                      exact ⟨_, _, rfl, { hs3inv with nonces_ok := hnonceRun.ok }, rfl, rfl⟩)
                  · exact ⟨_, _, rfl, { hs3inv with own_len_le := hs3inv.own_len_le }, rfl, rfl⟩
                | Ip =>
                  simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, _, rfl, { hs3inv with own_len_le := hs3inv.own_len_le }, rfl, rfl⟩
              simp only [hnew, Std.bind_ok, Std.uncurry_apply_pair]
              refine hbind_post (P := fun _ => True) _ _ ?_ ?_
              · cases own.state <;> exact ⟨_, rfl, trivial⟩
              · rintro ⟨os, anow⟩ _
                simp only [Std.uncurry_apply_pair]
                have h8 : s4.nd.own.to_slice.length = 8 := by
                  simp [Slice.length, Array.val_to_slice, s4.nd.own.property]
                have h4lt : s4.nd.own_len.val < 8 := by rw [hs4own, hs3own]; exact hlt8
                obtain ⟨⟨_, put⟩, hidx, _, _⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_mut_usize_spec s4.nd.own.to_slice s4.nd.own_len (by rw [h8]; exact h4lt))
                obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
                  (Usize.add_spec (x := s4.nd.own_len) (y := 1#usize) (by scalar_tac))
                have hown1 : i1.val ≤ 8 := by scalar_tac
                simp only [LinkLayerState.array_as_mut_eq, hidx, hi1, lift, Std.bind_ok,
                  Std.uncurry_apply_pair]
                cases anow with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, rfl, { hs4inv with own_len_le := hown1 },
                    by rw [hs4owed, hs3owed, hs2owed]; exact hs1owed⟩
                | true =>
                  simp only [↓reduceIte]
                  set d3 : U64 := if eth then 0#u64 else s4.due
                  have hd3 : (if eth then ok 0#u64 else ok s4.due) = ok d3 := by
                    dsimp only [d3]; split <;> rfl
                  simp only [hd3, Std.bind_ok]
                  have howe_bind : ∀ (t0 : PLink) (item : OwedUp), Effect.Interface.PlacesLinkInv t0 →
                      t0.owed_len = s4.owed_len →
                      ∃ s', Std.bind (Link.owe_up Effect.Places.placesMem t0 item)
                          (Std.uncurry fun _ s5 => ok s5) = ok s' ∧
                        Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
                    intro t0 item ht0 ht0o
                    obtain ⟨_, s5, hs5, hs5inv, hs5owed⟩ := places_owe_up_ok_inv t0 item ht0
                    exact ⟨s5, by simp only [hs5, Std.bind_ok, Std.uncurry_apply_pair], hs5inv,
                      by rw [hs5owed, ht0o, hs4owed, hs3owed, hs2owed]; exact hs1owed⟩
                  exact howe_bind _ _ { hs4inv with own_len_le := hown1 } rfl

theorem places_request_ok_inv (s : PLink) (now : U64)
    (req : fictionet_interface_packets.AddressRequest)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ s', discovery.Link.request Effect.Places.placesMem s now req = ok s' ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.request
  cases req with
  | Install address anycast preferred valid =>
    dsimp only
    split
    · exact ⟨s, rfl, hinv, le_refl _⟩
    · exact places_install6_ok_inv s now address anycast hinv
  | Withdraw address =>
    unfold discovery.Link.withdraw
    obtain ⟨s1, hs1, hs1inv, hs1owed⟩ := places_drop_owed_na_ok_inv s address hinv
    obtain ⟨s2, hs2, hs2inv, hs2owed⟩ := places_withdraw_own_ok_inv s1 address hs1inv
    exact ⟨s2, by simp only [hs1, hs2, Std.bind_ok], hs2inv, by rw [hs2owed]; exact hs1owed⟩

/-- `Link::call` on address requests (`Address4` and `Address`) is total on router `Places`
and preserves `Effect.Interface.PlacesLinkInv` without increasing `owed_len`. -/
theorem places_call_address_ok_inv (s : PLink) (now : U64)
    (call : fictionet_interface_packets.LinkCall)
    (hinv : Effect.Interface.PlacesLinkInv s)
    (haddr : (∃ r, call = .Address4 r) ∨ (∃ r, call = .Address r)) :
    ∃ ans s', Link.call Effect.Places.placesMem s now call = ok (ans, s') ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold Link.call
  rw [LinkEffect.advance_eq, Std.bind_ok]
  have hadv : Effect.Interface.PlacesLinkInv (LinkEffect.advancedLink s now) :=
    { hinv with own_len_le := hinv.own_len_le }
  rcases haddr with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨s2, hs2, hs2inv, hs2owed⟩ := places_address4_ok_inv _ r hadv
    exact ⟨.Done, s2, by simp only [hs2, Std.bind_ok], hs2inv, hs2owed⟩
  · obtain ⟨s2, hs2, hs2inv, hs2owed⟩ :=
      places_request_ok_inv _ (LinkEffect.advancedLink s now).now r hadv
    exact ⟨.Done, s2, by simp only [hs2, Std.bind_ok], hs2inv, hs2owed⟩

theorem places_call_address_inv {s s' : PLink} {now : U64}
    {call : fictionet_interface_packets.LinkCall} {ans : fictionet_interface_packets.LinkAnswer}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (haddr : (∃ r, call = .Address4 r) ∨ (∃ r, call = .Address r))
    (hrun : Link.call Effect.Places.placesMem s now call = ok (ans, s')) :
    Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨_, _, hok, hinv', howed⟩ := places_call_address_ok_inv s now call hinv haddr
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hok)
  exact ⟨hinv', howed⟩

end RouterProofs.Top

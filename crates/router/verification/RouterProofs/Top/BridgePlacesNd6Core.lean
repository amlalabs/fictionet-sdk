import RouterProofs.Top.BridgePlacesPoll
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.SweepOwed
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Discovery.DropOwedNaTo
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Discovery.FinishApply6
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Effect.Discovery.RemoveRouter
import LinkLayer.Effect.Discovery.PassRouter
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Effect.Nd.DropRouter

/-! # Core `RouterLink` IPv6 Neighbor Discovery invariant lemmas

Proves `PlacesLinkInv` and `now` preservation across `Link::pop_owed`,
`drop_owed_na_to`, `expire_anycast_owed`, `resolve_owed_na`, `finish_apply6`,
`routers_changed`, `remove_router`, `pass_router`, `forget6`, `give_up_place`,
`fail_resolution6`, `apply6`, `neighbour_timer`, `dad_timer`, `unsendable6`,
`timers`, `prune_owed`, `resolve6_now`, and `resolve6` on `RouterLink`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Ring, sweep, and `finish_apply6` invariant preservation -/

private theorem places_owed_slice_len (s : PLink) : s.owed.to_slice.len = 8#usize :=
  UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])

private theorem places_queue_up_inv_now {s s' : PLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (hinv : PlacesLinkInv s) (hlim : limit.val ≤ 32)
    (h : Link.queue_up Effect.Places.placesMem s item limit = ok (b, s')) :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  refine ⟨Effect.Interface.places_queue_up_inv hinv hlim h, ?_⟩
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s item limit b s').mp h <;> rfl

private theorem places_owe_up_inv_now {s s' : PLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s)
    (h : Link.owe_up Effect.Places.placesMem s item = ok (b, s')) :
    PlacesLinkInv s' ∧ s'.now = s.now :=
  places_queue_up_inv_now hinv (by rw [hinv.upward_notices_eq]; decide)
    ((LinkEffect.owe_up_run Effect.Places.placesMem).mp h)

theorem placesLinkInv_copy {s s' : PLink} (h : PlacesLinkInv s)
    (h1 : s'.device_mtu = s.device_mtu := by rfl)
    (h2 : s'.unreachable_ms = s.unreachable_ms := by rfl)
    (h3 : s'.addresses_len = s.addresses_len := by rfl)
    (h4 : s'.broadcasts_capacity = s.broadcasts_capacity := by rfl)
    (h5 : s'.broadcasts_len = s.broadcasts_len := by rfl)
    (h6 : s'.neighbours_used = s.neighbours_used := by rfl)
    (h7 : s'.owed_start = s.owed_start := by rfl)
    (h8 : s'.owed_len = s.owed_len := by rfl)
    (h9 : s'.owed_up_start = s.owed_up_start := by rfl)
    (h10 : s'.owed_up_len = s.owed_up_len := by rfl)
    (h11 : s'.upward_notices = s.upward_notices := by rfl)
    (h12 : s'.nd.own_len = s.nd.own_len := by rfl)
    (h13 : s'.nd.router_next = s.nd.router_next := by rfl)
    (h14 : s'.nd.dest_next = s.nd.dest_next := by rfl)
    (h15 : s'.nd.retrans_ms = s.nd.retrans_ms := by rfl)
    (h16 : s'.nd.routers = s.nd.routers := by rfl)
    (h17 : s'.nd.router_told = s.nd.router_told := by rfl)
    (h18 : s'.nd.random = s.nd.random := by rfl)
    (h19 : s'.nd.nonces = s.nd.nonces := by rfl) :
    PlacesLinkInv s' :=
  { device_mtu_min := h1 ▸ h.device_mtu_min
    device_mtu_max := h1 ▸ h.device_mtu_max
    unreachable_pos := h2 ▸ h.unreachable_pos
    addresses_len_le := h3 ▸ h.addresses_len_le
    broadcasts_cap_eq := h4 ▸ h.broadcasts_cap_eq
    broadcasts_len_le := h5 ▸ h.broadcasts_len_le
    neighbours_used_le := h6 ▸ h.neighbours_used_le
    owed_start_lt := h7 ▸ h.owed_start_lt
    owed_len_le := h8 ▸ h.owed_len_le
    owed_up_start_lt := h9 ▸ h.owed_up_start_lt
    owed_up_len_le := h10 ▸ h.owed_up_len_le
    upward_notices_eq := h11 ▸ h.upward_notices_eq
    own_len_le := h12 ▸ h.own_len_le
    router_next_lt := h13 ▸ h.router_next_lt
    dest_next_lt := h14 ▸ h.dest_next_lt
    retrans_pos := h15 ▸ h.retrans_pos
    routers_empty := h16 ▸ h.routers_empty
    router_told_zero := h17 ▸ h.router_told_zero
    random_ok := h18 ▸ h.random_ok
    nonces_ok := h19 ▸ h.nonces_ok }

private theorem placesLinkInv_of_keeps_cache_due {s s' : PLink}
    (hinv : PlacesLinkInv s) (hk : LinkRecord.Keeps [.ndCache, .due] s s') :
    PlacesLinkInv s' :=
  placesLinkInv_copy hinv hk.device_mtu hk.unreachable_ms hk.addresses_len hk.broadcasts_capacity
    hk.broadcasts_len hk.neighbours_used hk.owed_start hk.owed_len hk.owed_up_start hk.owed_up_len
    hk.upward_notices hk.nd_own_len hk.nd_router_next hk.nd_dest_next hk.nd_retrans_ms
    hk.nd_routers hk.nd_router_told hk.nd_random hk.nd_nonces

theorem places_pop_owed_inv {s s' : PLink} {offset : Usize} {item : Owed}
    (hinv : PlacesLinkInv s)
    (h : Link.pop_owed Effect.Places.placesMem s offset = ok (item, s')) :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  cases (LinkEffect.pop_owed_effect Effect.Places.placesMem s offset item s').mp h with
  | @first _ _ start _ _ read _ _ next count =>
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok _ at read
    rw [LinkLayerState.array_as_ref_eq] at read
    obtain rfl := Library.ok_inj read
    rw [places_owed_slice_len] at next
    have hstart : start.val < 8 := by
      unfold after at next
      obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
      split at next
      · obtain rfl := Library.ok_inj next; scalar_tac
      · obtain rfl := Library.ok_inj next; decide
    exact ⟨{ hinv with owed_start_lt := hstart, owed_len_le := (by dsimp only; have := hinv.owed_len_le; omega) },
      rfl, rfl⟩
  | later _ _ _ _ _ _ count =>
    exact ⟨{ hinv with owed_len_le := (by dsimp only; have := hinv.owed_len_le; omega) }, rfl, rfl⟩

private theorem places_sweep_owed_inv {gone : PLink → Owed → Result Bool} {size : Usize}
    {s s' : PLink} {k : Usize}
    (hinv : PlacesLinkInv s)
    (h : LinkEffect.SweepOwed Effect.Places.placesMem gone size s k s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  induction h with
  | past => exact ⟨hinv, rfl, rfl⟩
  | keep _ _ _ _ ih => exact ih hinv
  | drop _ _ pop _ ih =>
    obtain ⟨h1, hup1, hnow1⟩ := places_pop_owed_inv hinv pop
    obtain ⟨h2, hup2, hnow2⟩ := ih h1
    exact ⟨h2, hup2.trans hup1, hnow2.trans hnow1⟩

theorem places_drop_owed_na_to_inv {s s' : PLink} {dst : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.drop_owed_na_to Effect.Places.placesMem s dst = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  obtain ⟨_, _, sweep⟩ := (LinkEffect.drop_owed_na_to_effect Effect.Places.placesMem s dst s').mp h
  exact places_sweep_owed_inv hinv sweep

theorem places_expire_anycast_owed_inv {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.expire_anycast_owed Effect.Places.placesMem s now = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  obtain ⟨_, _, sweep⟩ := (LinkEffect.expire_anycast_owed_effect Effect.Places.placesMem s now s').mp h
  exact places_sweep_owed_inv hinv sweep

private theorem places_resolve_owed_inv {now : U64} {dst : U128} {link : Std.Array U8 6#usize}
    {size : Usize} {s s' : PLink} {k : Usize}
    (hinv : PlacesLinkInv s)
    (h : LinkEffect.ResolveOwed Effect.Places.placesMem now dst link size s k s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  induction h with
  | past => exact ⟨hinv, rfl, rfl⟩
  | other _ _ _ _ ih => exact ih hinv
  | drop _ _ _ pop _ ih =>
    obtain ⟨h1, hup1, hnow1⟩ := places_pop_owed_inv hinv pop
    obtain ⟨h2, hup2, hnow2⟩ := ih h1
    exact ⟨h2, hup2.trans hup1, hnow2.trans hnow1⟩
  | write _ _ _ _ _ _ _ _ ih => exact ih (placesLinkInv_copy hinv)

theorem places_resolve_owed_na_inv {s s' : PLink} {now : U64} {dst : U128} {en : nd.Entry}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.resolve_owed_na Effect.Places.placesMem s now dst en = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  rcases (LinkEffect.resolve_owed_na_effect Effect.Places.placesMem s now dst en s').mp h with
    ⟨_, rfl⟩ | ⟨_, _, _, pass⟩
  · exact ⟨hinv, rfl, rfl⟩
  · exact places_resolve_owed_inv hinv pass

theorem places_finish_apply6_inv {s s' : PLink} {now : U64} {at_ : Usize} {place : nd.Neighbour6}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.finish_apply6 Effect.Places.placesMem s now at_ place = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  obtain ⟨mid, hmid, hres⟩ := LinkEffect.finish_apply6_settles Effect.Places.placesMem h
  obtain ⟨h1, hup1, hnow1⟩ := places_resolve_owed_na_inv (placesLinkInv_of_keeps_cache_due hinv hmid) hres
  exact ⟨h1, hup1.trans hmid.owed_up_len, hnow1.trans hmid.now⟩

/-! ## 2. Router-list helpers, `give_up_place`, `fail_resolution6`, and `apply6` -/

theorem places_routers_changed_inv {s s' : PLink} {count : U64}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.routers_changed Effect.Places.placesMem s count = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  cases (LinkEffect.routers_changed_effect Effect.Places.placesMem s count s').mp h with
  | same => exact ⟨placesLinkInv_copy hinv, rfl, rfl⟩
  | moved chosen other _ =>
    have hzero := places_default_router_zero (LinkEffect.newGeneration s count) (placesLinkInv_copy hinv)
    have h0 : _ = 0#u128 := Library.ok_inj (chosen.symm.trans hzero)
    exact absurd (h0.trans hinv.router_told_zero.symm) other

private theorem places_remove_router_loop_empty (router : U128) :
    ∀ (k : Nat) (rows rows' : Slice nd.Router6) (rem rem' : U64) (at_ : Usize),
      rows.length - at_.val = k → at_.val ≤ rows.length →
      (∀ j < rows.length, (rows.val[j]?).map (·.address) = some 0#u128) →
      discovery.Link.remove_router_loop router rows rem at_ = ok (rows', rem') →
      rows'.length = rows.length ∧
        ∀ j < rows'.length, (rows'.val[j]?).map (·.address) = some 0#u128 := by
  intro k
  induction k with
  | zero =>
    intro rows rows' rem rem' at_ hk hle hemp hrun
    have hnot : ¬ at_ < Slice.len rows := by scalar_tac
    rw [discovery.Link.remove_router_loop.eq_1, ite_eq_right hnot] at hrun
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj hrun
    exact ⟨rfl, hemp⟩
  | succ k ih =>
    intro rows rows' rem rem' at_ hk hle hemp hrun
    have hlt : at_ < Slice.len rows := by scalar_tac
    rw [discovery.Link.remove_router_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨s1, hupd, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨rem1, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨s1', hupd', hs1'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec rows at_ nd.NO_ROUTER6 (by omega))
      obtain rfl := Library.ok_inj (hupd.symm.trans hupd')
      have hs1_len : s1.length = rows.length := by
        rw [hs1'v]; simp [Slice.length, Slice.set_val_eq, List.length_set]
      have hno0 : nd.NO_ROUTER6.address = 0#u128 := by simp [LinkEffect.no_router6_eq]
      have hemp1 : ∀ j < s1.length, (s1.val[j]?).map (·.address) = some 0#u128 := by
        intro j hj
        rw [hs1'v, Slice.set_val_eq]
        by_cases hje : at_.val = j
        · subst hje; rw [List.getElem?_set_self (by rw [← Slice.length]; omega)]; simp [hno0]
        · rw [List.getElem?_set_ne hje]; exact hemp j (by omega)
      have hat1v := Library.add_val hat1; have h1 : (1#usize).val = 1 := rfl
      obtain ⟨hlen', hemp'⟩ := ih s1 rows' rem1 rem' at1 (by omega) (by omega) hemp1 hrun
      exact ⟨hlen'.trans hs1_len, hemp'⟩
    · obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have h1 : (1#usize).val = 1 := rfl
      exact ih rows rows' rem rem' at1 (by omega) (by omega) hemp hrun

theorem places_remove_router_inv {s s' : PLink} {router : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.remove_router Effect.Places.placesMem s router = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  cases (LinkEffect.remove_router_effect Effect.Places.placesMem s router s').mp h with
  | none => exact ⟨hinv, rfl, rfl⟩
  | @removed _ rows' _ _ n _ _ read clear dropped changed =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.routers = ok _ at read
    rw [LinkLayerState.array_as_mut_eq] at read
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj read
    have hlen2 : s.nd.routers.to_slice.length = 2 := by
      simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
    obtain ⟨hlen', hemp'⟩ := places_remove_router_loop_empty router 2 s.nd.routers.to_slice rows' 0#u64 _
      0#usize (by scalar_tac) (by scalar_tac)
      (fun j hj => by simpa [Array.val_to_slice] using hinv.routers_empty j (by omega)) clear
    have hback_val : (LinkLayerState.arrayMutBack s.nd.routers rows').val = rows'.val :=
      LinkLayerState.arrayMutBack_val s.nd.routers rows' (by rw [← Slice.length, hlen', hlen2]; rfl)
    have hmid_inv : PlacesLinkInv { s with nd := n } := by
      rw [LinkEffect.drop_router_frame Effect.Places.placesMem dropped]
      exact { hinv with
                routers_empty := fun j hj => by rw [hback_val]; exact hemp' j (by omega) }
    obtain ⟨hinv', hup', hnow'⟩ := places_routers_changed_inv hmid_inv
      ((LinkEffect.routers_changed_effect Effect.Places.placesMem _ _ _).mpr changed)
    exact ⟨hinv', hup', hnow'⟩

theorem places_pass_router_inv {s s' : PLink} {router : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.pass_router Effect.Places.placesMem s router = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  cases (LinkEffect.pass_router_effect Effect.Places.placesMem s router s').mp h with
  | absent => exact ⟨hinv, rfl, rfl⟩
  | @passed _ _ next _ size _ _ listed after changed =>
    rw [Effect.Interface.places_routers_len_eq] at size
    obtain rfl := Library.ok_inj size
    have h2 : (2#usize).val = 2 := rfl
    have hnext : next.val < 2 := by rw [after]; split <;> omega
    have hmid : PlacesLinkInv { s with nd := { s.nd with router_next := next } } :=
      { hinv with router_next_lt := hnext }
    obtain ⟨hinv', hup', hnow'⟩ := places_routers_changed_inv hmid
      ((LinkEffect.routers_changed_effect Effect.Places.placesMem _ _ _).mpr changed)
    exact ⟨hinv', hup', hnow'⟩

theorem places_note_ns_evicted_inv {s s' : PLink} {evicted : nd.Neighbour6}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.note_ns_evicted Effect.Places.placesMem s evicted = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  exact ⟨placesLinkInv_copy hinv, rfl, rfl⟩

theorem places_forget6_inv {s s' : PLink} {at_ : Usize}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  unfold discovery.Link.forget6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  obtain ⟨h1, hup1, hnow1⟩ := places_note_ns_evicted_inv hinv hnote
  exact ⟨placesLinkInv_copy h1, hup1, hnow1⟩

theorem places_give_up_place_inv {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.give_up_place Effect.Places.placesMem s evicted = ok (b, s')) :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s evicted b s').mp h with
  | idle => exact ⟨hinv, rfl⟩
  | resolving _ _ hcap hq =>
    rw [Effect.Interface.places_up_capacity_eq] at hcap
    obtain rfl := Library.ok_inj hcap
    exact places_queue_up_inv_now hinv (by decide) hq

theorem places_no_source_place_inv {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.no_source_place Effect.Places.placesMem s evicted = ok (b, s')) :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  cases (LinkEffect.no_source_place_effect Effect.Places.placesMem s evicted b s').mp h with
  | idle => exact ⟨hinv, rfl⟩
  | resolving _ _ hcap hq =>
    rw [Effect.Interface.places_up_capacity_eq] at hcap
    obtain rfl := Library.ok_inj hcap
    exact places_queue_up_inv_now hinv (by decide) hq

theorem places_fail_resolution6_inv {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.fail_resolution6 Effect.Places.placesMem s now address = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨cap, hcap, h⟩ := Library.bind_ok_inv h
  rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
  obtain ⟨⟨b, s1⟩, hq, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨h1, hnow1⟩ := places_queue_up_inv_now hinv (by decide) hq
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h; exact ⟨h1, hnow1⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := Library.bind_ok_inv h
    obtain ⟨h2, _, hnow2⟩ := places_drop_owed_na_to_inv h1 hdrop
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s3, h3run, hpass⟩ := Library.bind_ok_inv h
    have h3 : PlacesLinkInv s3 ∧ s3.now = s2.now := by
      split at h3run
      · obtain ⟨_, _, h3run⟩ := Library.bind_ok_inv h3run
        obtain ⟨_, _, h3run⟩ := Library.bind_ok_inv h3run
        obtain ⟨⟨_, _⟩, _, h3run⟩ := Library.bind_ok_inv h3run; simp only [Std.uncurry_apply_pair] at h3run
        obtain ⟨⟨_, _⟩, _, h3run⟩ := Library.bind_ok_inv h3run; simp only [Std.uncurry_apply_pair] at h3run
        have hk := (LinkEffect.schedule_keeps_parts Effect.Places.placesMem h3run).mono (cs₂ := [.ndCache, .due])
        exact ⟨placesLinkInv_of_keeps_cache_due (placesLinkInv_copy h2) hk, hk.now⟩
      · obtain rfl := Library.ok_inj h3run; exact ⟨h2, rfl⟩
    obtain ⟨h4, _, hnow4⟩ := places_pass_router_inv h3.1 hpass
    exact ⟨h4, hnow4.trans (h3.2.trans (hnow2.trans hnow1))⟩

theorem places_apply6_inv {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.apply6 Effect.Places.placesMem s now address after actions confirmed = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  have hrt : ∀ {s1}, LinkEffect.Apply6Routers Effect.Places.placesMem s address actions.routers s1 →
      PlacesLinkInv s1 ∧ s1.now = s.now := by
    intro s1 hr
    cases hr with
    | keep => exact ⟨hinv, rfl⟩
    | remove _ run => obtain ⟨h1, _, hnow1⟩ := places_remove_router_inv hinv run; exact ⟨h1, hnow1⟩
  cases LinkEffect.apply6_to_run Effect.Places.placesMem s now address after actions confirmed s' h with
  | unreachable routers _ fail =>
    obtain ⟨h1, hnow1⟩ := hrt routers
    obtain ⟨h2, hnow2⟩ := places_fail_resolution6_inv h1 fail
    exact ⟨h2, hnow2.trans hnow1⟩
  | kept settle rest =>
    obtain ⟨h1, hnow1⟩ := hrt settle.routers
    cases rest with
    | forget _ hfg =>
      obtain ⟨h2, _, hnow2⟩ := places_forget6_inv h1 hfg; exact ⟨h2, hnow2.trans hnow1⟩
    | absent _ | full _ _ _ => exact ⟨h1, hnow1⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      obtain ⟨h2, hnow2⟩ := places_give_up_place_inv h1 hgive; exact ⟨h2, hnow2.trans hnow1⟩
    | fresh _ _ _ _ place | update _ place =>
      rcases place with ⟨_, _, evict, _, _, _, finish⟩
      cases evict with
      | keep =>
        obtain ⟨h3, _, hnow3⟩ := places_finish_apply6_inv h1 finish
        exact ⟨h3, hnow3.trans hnow1⟩
      | note _ _ hgive hnote =>
        obtain ⟨ha, hnowa⟩ := places_give_up_place_inv h1 hgive
        obtain ⟨hb, _, hnowb⟩ := places_note_ns_evicted_inv ha hnote
        obtain ⟨h3, _, hnow3⟩ := places_finish_apply6_inv hb finish
        exact ⟨h3, hnow3.trans (hnowb.trans (hnowa.trans hnow1))⟩

/-! ## 3. `neighbour_timer`, `dad_timer`, `unsendable6`, `timers`, `prune_owed`, and `resolve6` -/

theorem places_neighbour_timer_inv {s s' : PLink} {now : U64} {row : nd.Neighbour6}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  rcases LinkEffect.neighbour_timer_applies h with rfl | ⟨_, _, _, hfg⟩ | ⟨_, _, _, happ⟩
  · exact ⟨hinv, rfl⟩
  · obtain ⟨h1, _, hnow1⟩ := places_forget6_inv hinv hfg; exact ⟨h1, hnow1⟩
  · exact places_apply6_inv hinv happ

theorem places_dad_timer_inv {s s' : PLink} {now : U64} {at_ : Usize}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now ∧ s'.nd.own_len = s.nd.own_len := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h; exact ⟨hinv, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain rfl := Library.ok_inj h
    obtain ⟨h1, hnow1⟩ := places_owe_up_inv_now (placesLinkInv_copy hinv) howe
    have hlen1 : s1.nd.own_len = s.nd.own_len := by
      cases (LinkEffect.queue_up_effect Effect.Places.placesMem _ _ _ _ _).mp
        ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe) <;> rfl
    exact ⟨h1, hnow1, hlen1⟩

/-- Row `row` wants a solicitation with no usable source and its unsendable deadline elapsed. -/
structure PlacesUnsendable (s : PLink) (now : U64) (row : nd.Neighbour6) : Prop where
  wants : row.want_ns ≠ .Nothing
  source : nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128
  spaced : discovery.Link.ns_ready Effect.Places.placesMem s row.ns_spaced_from now = ok true
  due : nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false ∨
    (nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true ∧
      LinkLayerState.unsendableBaseVal row + LinkLayerState.unsendableWaitVal s.nd.retrans_ms.val ≤ now.val)

/-- Effect relation for `discovery::Link::unsendable6` on `PLink`. -/
inductive PlacesUnsendable6Run (s : PLink) (now : U64) (place : Usize) (row : nd.Neighbour6) : PLink → Prop
  | stays (sendable : ¬ PlacesUnsendable s now row) : PlacesUnsendable6Run s now place row s
  | full (unsendable : PlacesUnsendable s now row)
      (refused : discovery.Link.no_source_place Effect.Places.placesMem s row = ok (false, s)) :
      PlacesUnsendable6Run s now place row s
  | ends {told s' : PLink} (unsendable : PlacesUnsendable s now row)
      (giveUp : discovery.Link.no_source_place Effect.Places.placesMem s row = ok (true, told))
      (forget : discovery.Link.forget6 Effect.Places.placesMem told place = ok s') :
      PlacesUnsendable6Run s now place row s'

theorem places_unsendable6_run {s s' : PLink} {now : U64} {place : Usize}
    (h : discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s') :
    ∃ row, s.nd.cache.val[place.val]? = some row ∧ PlacesUnsendable6Run s now place row s' := by
  unfold discovery.Link.unsendable6 at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨row, hrow, h⟩ := Library.bind_ok_inv h
  have hlt : place.val < s.nd.cache.to_slice.length := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hrow
    cases hg : s.nd.cache.to_slice.val[place.val]? with
    | none => rw [hg] at hrow; simp at hrow
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨row', hrow', hrow'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlt)
  obtain rfl := Library.ok_inj (hrow.symm.trans hrow')
  have hrow_get : s.nd.cache.val[place.val]? = some row := by
    have hl : place.val < s.nd.cache.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
    rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrow'v.symm
  refine ⟨row, hrow_get, ?_⟩
  obtain ⟨wait, hwait, hwaitv⟩ := LinkEffect.unsendable_wait_spec s.nd.retrans_ms
  rw [hwait, Std.bind_ok] at h
  obtain ⟨tests, htests, h⟩ := Library.bind_ok_inv h
  obtain ⟨due, hdue, h⟩ := Library.bind_ok_inv h
  obtain ⟨nothing, hread, h⟩ := Library.bind_ok_inv h
  have hsame : nothing = true ↔ row.want_ns = .Nothing := by
    cases hw : row.want_ns <;> rw [hw] at hread <;> obtain rfl := Library.ok_inj hread <;> simp
  obtain ⟨src, hsrc, h⟩ := Library.bind_ok_inv h
  have hdue_iff : due = true ↔
      discovery.Link.ns_ready Effect.Places.placesMem s row.ns_spaced_from now = ok true ∧
      (tests = false ∨ (tests = true ∧
        LinkLayerState.unsendableBaseVal row + LinkLayerState.unsendableWaitVal s.nd.retrans_ms.val ≤ now.val)) := by
    cases tests with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdue
      constructor
      · intro ht; subst ht; exact ⟨hdue, .inl rfl⟩
      · rintro ⟨hr', _⟩; exact Library.ok_inj (hdue.symm.trans hr')
    | true =>
      simp only [↓reduceIte] at hdue
      obtain ⟨base, hbase, hbasev⟩ := LinkEffect.unsendable_base_spec row
      rw [hbase, Std.bind_ok] at hdue
      obtain ⟨b1, hb1, hdue⟩ := Library.bind_ok_inv hdue
      obtain ⟨b2, hb2, hdue⟩ := Library.bind_ok_inv hdue
      obtain rfl := Library.ok_inj hdue
      rw [LinkLayerState.elapsed_spec] at hb1
      have hb1v : b1 = decide (base.val + wait.val ≤ now.val) := (Library.ok_inj hb1).symm
      constructor
      · intro ht
        rw [Bool.and_eq_true] at ht
        have h1 : base.val + wait.val ≤ now.val := of_decide_eq_true (hb1v ▸ ht.1)
        exact ⟨ht.2 ▸ hb2, .inr ⟨rfl, by rw [← hbasev, ← hwaitv]; exact h1⟩⟩
      · rintro ⟨hr', hcase⟩
        rcases hcase with hf | ⟨-, hle⟩
        · cases hf
        · have h2 : b2 = true := Library.ok_inj (hb2.symm.trans hr')
          have h1 : b1 = true := by rw [hb1v, decide_eq_true (by rw [hbasev, hwaitv]; exact hle)]
          simp [h1, h2]
  split at h
  · rename_i hends
    obtain ⟨⟨hnb, rfl⟩, hdt⟩ : ((¬ nothing = true) ∧ src = 0#u128) ∧ due = true := by simpa using hends
    have hwants : row.want_ns ≠ .Nothing := fun hw => hnb (hsame.mpr hw)
    obtain ⟨hsp, htor⟩ := hdue_iff.mp hdt
    have huns : PlacesUnsendable s now row :=
      ⟨hwants, hsrc, hsp, htor.imp
        (fun (ht : tests = false) => by subst ht; exact htests)
        (fun ⟨(ht : tests = true), hle⟩ => ⟨by subst ht; exact htests, hle⟩)⟩
    obtain ⟨⟨b3, s1⟩, hgive, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases b3 with
    | true => simp only [↓reduceIte] at h; exact .ends huns hgive h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := Library.ok_inj h
      have hs1_eq : s1 = s := by
        cases (LinkEffect.no_source_place_effect Effect.Places.placesMem s row false s1).mp hgive with
        | resolving _ _ _ hqu =>
          cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ _ false s1).mp hqu with
          | full => rfl
      subst hs1_eq; exact .full huns hgive
  · rename_i hstays
    obtain rfl := Library.ok_inj h
    refine .stays fun ⟨hwants, hsrc', hsp', hdue'⟩ => hstays ?_
    obtain rfl := Library.ok_inj (hsrc.symm.trans hsrc')
    have hnf : nothing = false := Bool.eq_false_iff.mpr fun ht => hwants (hsame.mp ht)
    have hdt : due = true := hdue_iff.mpr ⟨hsp', hdue'.imp
      (fun ht => Library.ok_inj (htests.symm.trans ht))
      (fun ⟨ht, hle⟩ => ⟨Library.ok_inj (htests.symm.trans ht), hle⟩)⟩
    simp [hnf, hdt]

theorem places_unsendable_tentative_at_spec (s : PLink) (n : nd.Neighbour6) :
    ∃ r, discovery.Link.unsendable_tentative_at Effect.Places.placesMem s n = ok r ∧
      r.val = min U64.max (LinkLayerState.unsendableTentativeAt s.nd.retrans_ms.val n) := by
  unfold discovery.Link.unsendable_tentative_at discovery.Link.ns_ready_at
  obtain ⟨w, hw, hwv⟩ := LinkEffect.unsendable_wait_spec s.nd.retrans_ms
  obtain ⟨b, hb, hbv⟩ := LinkEffect.unsendable_base_spec n
  obtain ⟨r0, hr0, hr0v⟩ := LinkLayerState.when_ready_at_spec n.ns_spaced_from s.nd.retrans_ms
  simp only [hw, hb, lift, hr0, Std.bind_ok]
  have hsat : (core.num.U64.saturating_add b w).val =
      min U64.max (LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal s.nd.retrans_ms.val) := by
    rw [Library.u64_saturating_add_val, hbv, hwv]
  have hr0_eq : r0.val = min U64.max (LinkLayerState.whenReady n.ns_spaced_from s.nd.retrans_ms.val) := by
    cases hsp : n.ns_spaced_from with
    | Never => rw [hsp] at hr0v; simp [LinkLayerState.whenReady, hr0v]
    | At t0 => rw [hsp] at hr0v; simp [LinkLayerState.whenReady, hr0v]
  unfold LinkLayerState.unsendableTentativeAt
  by_cases hgt : core.num.U64.saturating_add b w > r0
  · refine ⟨core.num.U64.saturating_add b w, by simp [hgt], ?_⟩
    have hgtv : r0.val < (core.num.U64.saturating_add b w).val := hgt
    omega
  · refine ⟨r0, by simp [hgt], ?_⟩
    have hle : (core.num.U64.saturating_add b w).val ≤ r0.val := by scalar_tac
    omega

theorem places_unsendable6_inv {s s' : PLink} {now : U64} {place : Usize}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  obtain ⟨_, _, hrun⟩ := places_unsendable6_run h
  cases hrun with
  | stays _ | full _ _ => exact ⟨hinv, rfl⟩
  | ends _ hgive hforget =>
    obtain ⟨h1, hnow1⟩ := places_no_source_place_inv hinv hgive
    obtain ⟨h2, _, hnow2⟩ := places_forget6_inv h1 hforget
    exact ⟨h2, hnow2.trans hnow1⟩

private theorem places_timers_loop0_inv (now : U64) :
    ∀ (k : Nat) (s : PLink) (at_ : Usize) (res),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      PlacesLinkInv s →
      discovery.Link.timers_loop0 Effect.Places.placesMem s now at_ = ok res →
      PlacesLinkInv (LinkEffect.linkOfRow49 res) ∧
        (LinkEffect.linkOfRow49 (M := memory.RouterLink) res).now = s.now := by
  intro k
  induction k with
  | zero =>
    intro s at_ res hk hle hinv hrun
    have hnot : ¬ at_ < s.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun; exact ⟨placesLinkInv_copy hinv, rfl⟩
  | succ k ih =>
    intro s at_ res hk hle hinv hrun
    have hlt : at_ < s.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have h1 : PlacesLinkInv s1 ∧ s1.now = s.now ∧ s1.nd.own_len = s.nd.own_len := by
      split at hs1
      · exact places_dad_timer_inv hinv hs1
      · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, rfl, rfl⟩
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    obtain ⟨hres, hres_now⟩ := ih s1 at1 res (by rw [h1.2.2]; omega) (by rw [h1.2.2]; omega) h1.1 hrun
    exact ⟨hres, hres_now.trans h1.2.1⟩

private theorem places_timers_loop1_inv (now : U64) :
    ∀ (k : Nat) (s : PLink) (place : Usize) (res),
      8 - place.val = k → place.val ≤ 8 →
      PlacesLinkInv s →
      discovery.Link.timers_loop1 Effect.Places.placesMem s now place = ok res →
      PlacesLinkInv (LinkEffect.linkOfRow res) ∧ (LinkEffect.linkOfRow res).now = s.now := by
  intro k
  induction k with
  | zero =>
    intro s place res hk hle hinv hrun
    have hnot : ¬ place < 8#usize := by scalar_tac
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun; exact ⟨placesLinkInv_copy hinv, rfl⟩
  | succ k ih =>
    intro s place res hk hle hinv hrun
    have hlt : place < 8#usize := by scalar_tac
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_left hlt] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
    have h1 : PlacesLinkInv s1 ∧ s1.now = s.now := by
      split at hs1
      · obtain ⟨⟨_, _⟩, _, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
        obtain ⟨s2, hs2, hs1⟩ := Library.bind_ok_inv hs1
        have h2 : PlacesLinkInv s2 ∧ s2.now = s.now := by
          split at hs2
          · exact places_neighbour_timer_inv hinv hs2
          · obtain rfl := Library.ok_inj hs2; exact ⟨hinv, rfl⟩
        obtain ⟨h3, hnow3⟩ := places_unsendable6_inv h2.1 hs1
        exact ⟨h3, hnow3.trans h2.2⟩
      · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, rfl⟩
    have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
    obtain ⟨hres, hres_now⟩ := ih s1 pl1 res (by omega) (by omega) h1.1 hrun
    exact ⟨hres, hres_now.trans h1.2⟩

private theorem places_timers_loop2_inv (now : U64) :
    ∀ (k : Nat) (s : PLink) (r : Usize) (res),
      2 - r.val = k → r.val ≤ 2 →
      PlacesLinkInv s →
      discovery.Link.timers_loop2 Effect.Places.placesMem s now r = ok res →
      LinkEffect.linkOfRow res = s := by
  intro k
  induction k with
  | zero =>
    intro s r res hk hle _ hrun
    have hnot : ¬ r < 2#usize := by scalar_tac
    rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
      ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun; rfl
  | succ k ih =>
    intro s r res hk hle hinv hrun
    have hlt : r < 2#usize := by scalar_tac
    rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
      ite_eq_left hlt] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨rt, hrt, hrun⟩ := Library.bind_ok_inv hrun
    have hlen2 : r.val < s.nd.routers.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.routers.property]; omega
    obtain ⟨rt', hrt', hrt'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.routers.to_slice r hlen2)
    obtain rfl := Library.ok_inj (hrt.symm.trans hrt')
    have hrt0 : rt.address = 0#u128 := by
      have hget := hinv.routers_empty r.val (by omega)
      have hidx : s.nd.routers.val[r.val]? = some rt := by
        have hl : r.val < s.nd.routers.val.length := by rw [s.nd.routers.property]; omega
        rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrt'v.symm
      rw [hidx] at hget; exact Option.some.inj hget
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    simp only [hrt0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain rfl := Library.ok_inj hs1
    obtain ⟨r1, hr1, hrun⟩ := Library.bind_ok_inv hrun
    have hr1v := Library.add_val hr1; have hone : (1#usize).val = 1 := rfl
    exact ih s r1 res (by omega) (by omega) hinv hrun

/-- `discovery::Link::timers` preserves `PlacesLinkInv` and `now` on `RouterLink`. -/
theorem places_timers_inv {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.timers Effect.Places.placesMem s now = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  obtain ⟨own, cache, routers, _, hl0, hl1, hl2, _, rfl⟩ :=
    LinkEffect.timers_steps Effect.Places.placesMem h
  obtain ⟨h0, hnow0⟩ := places_timers_loop0_inv now s.nd.own_len.val s 0#usize own
    (by scalar_tac) (by scalar_tac) hinv hl0
  obtain ⟨h1, hnow1⟩ := places_timers_loop1_inv now 8 (LinkEffect.linkOfRow49 own) 0#usize cache
    (by decide) (by decide) h0 hl1
  have h2 := places_timers_loop2_inv now 2 (LinkEffect.linkOfRow cache) 0#usize routers
    (by decide) (by decide) h1 hl2
  rw [h2]; exact ⟨placesLinkInv_copy h1, hnow1.trans hnow0⟩

/-- `discovery::Link::prune_owed` preserves `PlacesLinkInv` and `now` on `RouterLink`. -/
theorem places_prune_owed_inv {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.prune_owed Effect.Places.placesMem s now = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  unfold discovery.Link.prune_owed at h
  obtain ⟨s1, hs1, hexp⟩ := Library.bind_ok_inv h
  have h1 : PlacesLinkInv s1 ∧ s1.now = s.now := by
    split at hs1
    · exact places_timers_inv hinv hs1
    · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, rfl⟩
  obtain ⟨h2, _, hnow2⟩ := places_expire_anycast_owed_inv h1.1 hexp
  exact ⟨h2, hnow2.trans h1.2⟩

/-- `discovery::Link::resolve6_now` preserves `PlacesLinkInv` and `now` on `RouterLink`. -/
theorem places_resolve6_now_inv {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.resolve6_now Effect.Places.placesMem s now address = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  cases (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now address s').mp h with
  | stays => exact ⟨hinv, rfl⟩
  | asks _ _ _ _ _ run => exact places_apply6_inv hinv run

/-- `discovery::Link::resolve6` preserves `PlacesLinkInv` and `now` on `RouterLink`. -/
theorem places_resolve6_inv {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.resolve6 Effect.Places.placesMem s now address = ok s') :
    PlacesLinkInv s' ∧ s'.now = s.now := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨hinv, rfl⟩
  · obtain ⟨s1, hs1, hnow⟩ := Library.bind_ok_inv h
    have h1 : PlacesLinkInv s1 ∧ s1.now = s.now := by
      split at hs1
      · exact places_timers_inv hinv hs1
      · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, rfl⟩
    obtain ⟨h2, hnow2⟩ := places_resolve6_now_inv h1.1 hnow
    exact ⟨h2, hnow2.trans h1.2⟩

end RouterProofs.Top

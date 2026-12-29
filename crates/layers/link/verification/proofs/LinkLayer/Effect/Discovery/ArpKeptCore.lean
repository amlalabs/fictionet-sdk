import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Effect.Discovery.DropOwedNaTo
import LinkLayer.Effect.Discovery.PassRouter
import LinkLayer.Effect.Discovery.RemoveRouter
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.OweUp
import LinkLayer.Lemmas.Nd.Core.DadTimerSpec
import LinkLayer.Lemmas.ResCap.Helpers

/-! # Neighbor Discovery's small steps keep the ARP table and a ready link

The owed and owed-up rings, `note_ns_evicted`, `dad_refused`, the router list, the dropping of owed Neighbor
Advertisements, `fail_resolution6`, `resolve_owed_na` and `finish_apply6`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerReady

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

theorem bind_triple_ok_elim {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {y : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok y) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok y := by
  obtain ⟨⟨a, b, c⟩, hm, hf⟩ := Library.bind_ok_inv h
  exact Exists.intro a (Exists.intro b (Exists.intro c ⟨hm, hf⟩))

theorem schedule_step_kept {s s' : lm.State} {at_ : U64}
    (h : Link.schedule lm.mem s at_ = ok s') : StepKept s s' := by
  have keep := schedule_keeps_parts lm.mem h
  refine .kept ?_
  simp only [keptParts, heldParts, settingParts, broadcastParts, timerParts, addressParts, readyParts, keep.device_mtu,
    keep.medium, keep.address, keep.addresses, keep.addresses_len, keep.arp_due, keep.broadcasts_capacity, keep.ipv4_broadcasts,
    keep.broadcasts_len, keep.neighbours, keep.neighbours_used, keep.neighbour_hint, keep.now, keep.nd,
    keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len, keep.upward_notices, keep.owed_up, tablePlaces]

/-- A pass over the frames owed takes some off. -/
theorem sweep_step_kept {gone : lm.State → Owed → Result Bool} {size : Usize} {s s' : lm.State} {k : Usize}
    (sweep : SweepOwed lm.mem gone size s k s') : StepKept s s' := by
  induction sweep with
  | past _ => exact .refl _
  | keep _ _ _ _ ih => exact ih
  | drop _ _ pop _ ih => exact (pop_owed_step_kept pop).trans ih

/-- The link the sweep over the addresses' tests ends with (`timers_loop0`). -/
abbrev linkOfFields43 (r : LinkTuple38 (lm := lm)) : lm.State :=
  let (medium, limit, mtu, address, addresses, addressesLen, broadcasts, capacity, broadcastsLen, neighbours, used,
    hint, keep, unreachable, own, ownLen, cache, routers, base, reachable, retrans, hop, linkMtu, dad,
    solicitations, solicitAt, random, nonces, generation, told, next, dests, enabled, enabledAt, rsDelay, lastRs,
    nsUnheld, destNext, owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, notices, now, due, arpDue,
    deferred, lastDeferral, priorDeferral) := r
  .mk medium limit mtu address addresses addressesLen broadcasts capacity broadcastsLen neighbours used hint keep
    unreachable
    (.mk own ownLen cache routers base reachable retrans hop linkMtu dad solicitations solicitAt random nonces
      generation told next dests enabled enabledAt rsDelay lastRs nsUnheld destNext)
    owed owedStart owedLen owedUp owedUpStart owedUpLen notices now due arpDue deferred lastDeferral priorDeferral

/-- Writing a row that keeps its address. -/
theorem write_row {own : Std.Array nd.Own 4#usize} {s : Slice nd.Own} {back : Slice nd.Own → Std.Array nd.Own 4#usize}
    {i : Usize} {x y : nd.Own} {put : nd.Own → Slice nd.Own}
    (asMut : lm.mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut own = ok (s, back))
    (read : s.index_mut_usize i = ok (x, put)) (same : y.address = x.address) :
    (back (put y)).val.map nd.Own.address = own.val.map nd.Own.address := by
  rw [mem_own_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨rfl, rfl⟩ := asMut
  obtain ⟨inside, here, written⟩ := array_index_mut_bounds own i x put read
  rw [written, List.map_set, same]
  refine List.ext_getElem? fun j => ?_
  by_cases at_ : i.val = j
  · subst at_
    rw [List.getElem?_set_self (by rw [List.length_map]; exact inside), List.getElem?_map, here]
    rfl
  · rw [List.getElem?_set_ne at_]

theorem up_capacity_places {s : lm.State} {places : Usize} (h : Link.up_capacity lm.mem s = ok places) :
    places.val ≤ s.owed_up.val.length := by
  rw [up_capacity_spec, ok.injEq] at h
  rw [← h, _root_.Link.Calls.LinkMemory.up_slice_len]

theorem owe_up_step_kept {s s' : lm.State} {item : OwedUp} {b : Bool}
    (h : Link.owe_up lm.mem s item = ok (b, s')) : StepKept s s' :=
  queue_up_step_kept ((owe_up_run lm.mem).mp h) fun ready => ready.enough_places.notices

theorem note_ns_evicted_step_kept {s s' : lm.State} {row : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted lm.mem s row = ok s') : StepKept s s' := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact .kept rfl

/-- A step that writes the Neighbor Cache and its timer alone. -/
theorem StepKept.of_cache {a b : lm.State} (kept : LinkRecord.Keeps [.ndCache, .due] a b)
    (rows : b.nd.cache.val.length = a.nd.cache.val.length) : StepKept a b :=
  .kept (by simp only [keptParts, heldParts, settingParts, broadcastParts, timerParts, addressParts, readyParts, kept.device_mtu,
    kept.medium, kept.address, kept.addresses, kept.addresses_len, kept.arp_due, kept.broadcasts_capacity, kept.ipv4_broadcasts, kept.broadcasts_len,
    kept.neighbours, kept.neighbours_used, kept.neighbour_hint, kept.now, kept.nd_own, kept.nd_own_len,
    kept.nd_dad_transmits, kept.nd_random, kept.nd_nonces, kept.nd_retrans_ms, kept.owed_start, kept.owed_len, kept.owed_up_start,
    kept.owed_up_len, kept.upward_notices, kept.owed_up, rows, tablePlaces])

/-- Writing a row of the IPv6 neighbour table. -/
theorem cache_write_step_kept {s : lm.State} {rows after : Slice nd.Neighbour6} {back : Slice nd.Neighbour6 → lm.Neighbours6}
    {i : Usize} {row : nd.Neighbour6}
    (asMut : lm.mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache = ok (rows, back))
    (write : rows.update i row = ok after) :
    StepKept s { s with nd := { s.nd with cache := back after } } := by
  rw [mem_cache_mut, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨rfl, rfl⟩ := asMut
  exact .of_cache (by frame_same) (by rw [(cache_update_bounds _ _ _ _ write).2, List.length_set])

theorem cache_row_step_kept {s : lm.State} {rows : Slice nd.Neighbour6} {back : Slice nd.Neighbour6 → lm.Neighbours6}
    {i : Usize} {old row : nd.Neighbour6} {put : nd.Neighbour6 → Slice nd.Neighbour6}
    (asMut : lm.mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache = ok (rows, back))
    (lent : rows.index_mut_usize i = ok (old, put)) :
    StepKept s { s with nd := { s.nd with cache := back (put row) } } := by
  rw [mem_cache_mut, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨rfl, rfl⟩ := asMut
  exact .of_cache (by frame_same) (by rw [(cache_index_mut_bounds _ _ _ _ lent).2.2, List.length_set])

theorem forget6_step_kept {s s' : lm.State} {at_ : Usize}
    (h : discovery.Link.forget6 lm.mem s at_ = ok s') : StepKept s s' := by
  unfold discovery.Link.forget6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, noted, h⟩ := bind_ok_elim h
  obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, write, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact (note_ns_evicted_step_kept noted).trans (cache_write_step_kept asMut write)

theorem dad_refused_step_kept {s s' : lm.State} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_refused lm.mem s now at_ = ok s') : StepKept s s' := by
  unfold discovery.Link.dad_refused at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, read, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact .rows (write_row asMut read rfl) rfl

theorem owe_parameters_step_kept {s s' : lm.State}
    (h : discovery.Link.owe_parameters lm.mem s = ok s') : StepKept s s' := by
  cases (owe_parameters_effect lm.mem s s').mp h with
  | full _ _ => exact .kept rfl
  | told _ queued => exact (owe_up_step_kept ((owe_up_effect lm.mem _ _ _ _).mpr queued)).before

theorem routers_changed_step_kept {s s' : lm.State} {count : U64}
    (h : discovery.Link.routers_changed lm.mem s count = ok s') : StepKept s s' := by
  cases (routers_changed_effect lm.mem s count s').mp h with
  | same _ => exact .kept rfl
  | moved _ _ told => exact (owe_parameters_step_kept ((owe_parameters_effect lm.mem _ _).mpr told)).after

theorem pass_router_step_kept {s s' : lm.State} {router : U128}
    (h : discovery.Link.pass_router lm.mem s router = ok s') : StepKept s s' := by
  cases (pass_router_effect lm.mem s router s').mp h with
  | absent _ _ _ => exact .refl s
  | passed _ _ _ _ _ changed => exact (routers_changed_step_kept ((routers_changed_effect lm.mem _ _ _).mpr changed)).after

theorem remove_router_step_kept {s s' : lm.State} {router : U128}
    (h : discovery.Link.remove_router lm.mem s router = ok s') : StepKept s s' := by
  cases (remove_router_effect lm.mem s router s').mp h with
  | none _ => exact .refl s
  | removed _ _ _ dropped changed =>
    exact (routers_changed_step_kept ((routers_changed_effect lm.mem _ _ _).mpr changed)).after
      (by rw [drop_router_frame lm.mem dropped]; rfl)

theorem drop_owed_na_step_kept {s s' : lm.State} {address : U128}
    (h : discovery.Link.drop_owed_na lm.mem s address = ok s') : StepKept s s' := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_na_effect lm.mem s address s').mp h
  exact sweep_step_kept sweep

theorem drop_owed_na_to_step_kept {s s' : lm.State} {destination : U128}
    (h : discovery.Link.drop_owed_na_to lm.mem s destination = ok s') : StepKept s s' := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_na_to_effect lm.mem s destination s').mp h
  exact sweep_step_kept sweep

theorem expire_anycast_owed_step_kept {s s' : lm.State} {now : U64}
    (h : discovery.Link.expire_anycast_owed lm.mem s now = ok s') : StepKept s s' := by
  obtain ⟨_, _, sweep⟩ := (expire_anycast_owed_effect lm.mem s now s').mp h
  exact sweep_step_kept sweep

theorem resolve_owed_na_step_kept {s s' : lm.State} {now : U64} {destination : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na lm.mem s now destination en = ok s') : StepKept s s' := by
  rcases (resolve_owed_na_effect lm.mem s now destination en s').mp h with ⟨_, rfl⟩ | ⟨-, _, -, pass⟩
  · exact .refl _
  · clear h
    generalize 0#usize = place at pass
    induction pass with
    | past _ => exact .refl _
    | other _ _ _ _ ih => exact ih
    | drop _ _ _ pop _ ih => exact (pop_owed_step_kept pop).trans ih
    | write _ _ _ _ _ _ _ _ ih => exact ih.after

theorem fail_resolution6_step_kept {s s' : lm.State} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 lm.mem s now address = ok s') : StepKept s s' := by
  rcases LinkLayerResCap.fail_resolution6_run h with rfl | ⟨_, _, _, _, -, queue, drop, keeps, rows, pass⟩
  · exact .refl _
  · have told := (queue_up_step_kept queue fun _ => (_root_.Link.Calls.LinkMemory.up_slice_len _).le).trans (drop_owed_na_to_step_kept drop)
    refine (told.trans (.of_cache keeps ?_)).trans (pass_router_step_kept pass)
    rw [(tablePlaces_eq.mp told.places).2.1]
    rcases rows with ⟨-, same⟩ | ⟨_, _, -, set⟩
    · rw [same]
    · rw [set, List.length_set]

theorem finish_apply6_step_kept {s s' : lm.State} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 lm.mem s now at_ place = ok s') :
    StepKept s s' := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, write, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : StepKept s1 s2 := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact .refl s1
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_step_kept hs2
  exact (((cache_write_step_kept asMut write).trans (schedule_step_kept hs1)).trans h2).trans (resolve_owed_na_step_kept h)

/-- Handing a notice up, with the report of the router it may leave room for, is such a step once the notice is
no longer counted. -/
theorem pop_owed_up_step_kept {s out : lm.State} {places start used : Usize}
    (capacity : Link.up_capacity lm.mem s = ok places) (next : after s.owed_up_start places = ok start)
    (retry : retryAfterPop lm.mem s { s with owed_up_start := start, owed_up_len := used } = ok out) :
    StepKept { s with owed_up_len := used } out := by
  have popped : StepKept { s with owed_up_len := used } { s with owed_up_start := start, owed_up_len := used } := by
    refine ⟨.refl _, fun ready => ?_, rfl⟩
    rw [up_capacity_spec, ok.injEq] at capacity
    subst capacity
    obtain ⟨_, ran, -, inside⟩ := up_next_spec s ready.owed_up_start
    obtain rfl := Library.ok_inj (next.symm.trans ran)
    exact { ready with owed_up_start := inside, enough_places := ready.enough_places.same rfl }
  refine popped.trans ?_
  have media : s.medium = .Ip ∨ s.medium = .Ethernet := by cases s.medium <;> simp
  rcases media with media | media
  · rw [retryAfterPop_bare lm.mem media (by rfl), ok.injEq] at retry
    rw [← retry]; exact .refl _
  · rw [retryAfterPop_ethernet lm.mem media (by rfl)] at retry
    split at retry
    · obtain ⟨_, -, retry⟩ := bind_ok_elim retry
      split at retry
      · exact owe_parameters_step_kept retry
      · rw [ok.injEq] at retry; rw [← retry]; exact .refl _
    · rw [ok.injEq] at retry; rw [← retry]; exact .refl _

end LinkLayerArp

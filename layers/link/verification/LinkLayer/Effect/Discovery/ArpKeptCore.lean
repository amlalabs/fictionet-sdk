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
import LinkLayer.Top.Deps.Now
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

theorem bind_triple_ok_elim {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {y : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok y) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok y := by
  obtain ⟨⟨a, b, c⟩, hm, hf⟩ := Library.bind_ok_inv h
  exact Exists.intro a (Exists.intro b (Exists.intro c ⟨hm, hf⟩))

theorem schedule_step_kept {s s' : ArrayLink} {at_ : U64}
    (h : Link.schedule Mem s at_ = ok s') : StepKept s s' := by
  have keep := schedule_keeps_parts Mem h
  refine .kept ?_
  simp only [keptParts, heldParts, settingParts, broadcastParts, addressParts, readyParts, keep.device_mtu,
    keep.addresses, keep.addresses_len,
    keep.broadcasts_capacity, keep.ipv4_broadcasts, keep.broadcasts_len, keep.neighbours,
    keep.neighbours_used, keep.neighbour_hint, keep.now, keep.nd, keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len, keep.upward_notices]

/-- A pass over the frames owed takes some off. -/
theorem sweep_step_kept {gone : ArrayLink → Owed → Result Bool} {size : Usize} {s s' : ArrayLink} {k : Usize}
    (sweep : SweepOwed Mem gone size s k s') : StepKept s s' := by
  induction sweep with
  | past _ => exact .refl _
  | keep _ _ _ _ ih => exact ih
  | drop _ _ pop _ ih => exact (pop_owed_step_kept pop).trans ih

/-- The link the sweep over the addresses' tests ends with (`timers_loop0`). -/
abbrev linkOfFields43 (r : LinkTuple38) : ArrayLink :=
  let (medium, limit, mtu, address, addresses, addressesLen, broadcasts, capacity, broadcastsLen, neighbours, used,
    hint, keep, unreachable, serial, own, ownLen, cache, routers, base, reachable, retrans, hop, linkMtu, dad,
    solicitations, solicitAt, random, nonces, generation, told, next, dests, enabled, enabledAt, rsDelay, lastRs,
    nsUnheld, destNext, owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, notices, now, due, arpDue,
    deferred, lastDeferral, priorDeferral) := r
  .mk medium limit mtu address addresses addressesLen broadcasts capacity broadcastsLen neighbours used hint keep
    unreachable serial
    (.mk own ownLen cache routers base reachable retrans hop linkMtu dad solicitations solicitAt random nonces
      generation told next dests enabled enabledAt rsDelay lastRs nsUnheld destNext)
    owed owedStart owedLen owedUp owedUpStart owedUpLen notices now due arpDue deferred lastDeferral priorDeferral

/-- Writing a row that keeps its address. -/
theorem write_row {own : Std.Array nd.Own 4#usize} {s : Slice nd.Own} {back : Slice nd.Own → Std.Array nd.Own 4#usize}
    {i : Usize} {x y : nd.Own} {put : nd.Own → Slice nd.Own}
    (asMut : Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut own = ok (s, back))
    (read : s.index_mut_usize i = ok (x, put)) (same : y.address = x.address) :
    (back (put y)).val.map nd.Own.address = own.val.map nd.Own.address := by
  rw [mem_own_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨rfl, rfl⟩ := asMut
  obtain ⟨inside, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds own i x put read
  rw [written, List.map_set, same]
  refine List.ext_getElem? fun j => ?_
  by_cases at_ : i.val = j
  · subst at_
    rw [List.getElem?_set_self (by rw [List.length_map]; exact inside), List.getElem?_map, here]
    rfl
  · rw [List.getElem?_set_ne at_]

theorem up_capacity_places {s : ArrayLink} {places : Usize} (h : Link.up_capacity Mem s = ok places) :
    places.val ≤ 32 := by
  rw [up_capacity_spec, ok.injEq] at h
  rw [← h]
  decide

theorem owe_up_step_kept {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : StepKept s s' :=
  queue_up_step_kept ((owe_up_run Mem).mp h) fun ready => ready.upward_notices.trans (by decide)

theorem note_ns_evicted_step_kept {s s' : ArrayLink} {row : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted Mem s row = ok s') : StepKept s s' := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact .kept rfl

theorem dad_refused_step_kept {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_refused Mem s now at_ = ok s') : StepKept s s' := by
  unfold discovery.Link.dad_refused at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, read, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact .rows (write_row asMut read rfl) rfl

theorem owe_parameters_step_kept {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') : StepKept s s' := by
  cases (owe_parameters_effect Mem s s').mp h with
  | full _ _ => exact .refl s
  | told _ queued => exact (owe_up_step_kept ((owe_up_effect Mem _ _ _ _).mpr queued)).before

theorem routers_changed_step_kept {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') : StepKept s s' := by
  cases (routers_changed_effect Mem s count s').mp h with
  | same _ => exact .kept rfl
  | moved _ _ told => exact (owe_parameters_step_kept ((owe_parameters_effect Mem _ _).mpr told)).after

theorem pass_router_step_kept {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') : StepKept s s' := by
  cases (pass_router_effect Mem s router s').mp h with
  | absent _ _ _ => exact .refl s
  | passed _ _ _ _ _ changed => exact (routers_changed_step_kept ((routers_changed_effect Mem _ _ _).mpr changed)).after

theorem remove_router_step_kept {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : StepKept s s' := by
  cases (remove_router_effect Mem s router s').mp h with
  | none _ => exact .refl s
  | removed _ _ _ dropped changed =>
    exact (routers_changed_step_kept ((routers_changed_effect Mem _ _ _).mpr changed)).after
      (by rw [drop_router_frame Mem dropped]; rfl)

theorem drop_owed_na_step_kept {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.drop_owed_na Mem s address = ok s') : StepKept s s' := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_na_effect Mem s address s').mp h
  exact sweep_step_kept sweep

theorem drop_owed_na_to_step_kept {s s' : ArrayLink} {destination : U128}
    (h : discovery.Link.drop_owed_na_to Mem s destination = ok s') : StepKept s s' := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_na_to_effect Mem s destination s').mp h
  exact sweep_step_kept sweep

theorem expire_anycast_owed_step_kept {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') : StepKept s s' := by
  obtain ⟨_, _, sweep⟩ := (expire_anycast_owed_effect Mem s now s').mp h
  exact sweep_step_kept sweep

theorem resolve_owed_na_step_kept {s s' : ArrayLink} {now : U64} {destination : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now destination en = ok s') : StepKept s s' := by
  rcases (resolve_owed_na_effect Mem s now destination en s').mp h with ⟨_, rfl⟩ | ⟨-, _, -, pass⟩
  · exact .refl _
  · clear h
    generalize 0#usize = place at pass
    induction pass with
    | past _ => exact .refl _
    | other _ _ _ _ ih => exact ih
    | drop _ _ _ pop _ ih => exact (pop_owed_step_kept pop).trans ih
    | write _ _ _ _ _ _ _ _ ih => exact ih.after

theorem fail_resolution6_step_kept {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : StepKept s s' := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨readNd, token, read, h⟩ := bind_pair_ok_elim h
  have sameNd : readNd = s.nd := by
    split at read
    · obtain ⟨_, -, read⟩ := bind_ok_elim read
      obtain ⟨_, -, read⟩ := bind_ok_elim read
      exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    · exact (Prod.mk.inj (Library.ok_inj read)).1.symm
  subst readNd
  obtain ⟨_, places, h⟩ := bind_ok_elim h
  obtain ⟨b, s1, hqu, h⟩ := bind_pair_ok_elim h
  have h1 := queue_up_step_kept hqu fun _ => up_capacity_places places
  cases b with
  | false => rw [ite_eq_right Bool.false_ne_true, ok.injEq] at h; rw [← h]; exact h1
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨s2, hdrop, h⟩ := bind_ok_elim h
    have h2 := h1.trans (drop_owed_na_to_step_kept hdrop)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s3, h3, hpass⟩ := bind_ok_elim h
    have h4 := pass_router_step_kept hpass
    split at h3
    · obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      exact (h2.trans (StepKept.after (schedule_step_kept h3))).trans h4
    · rw [ok.injEq] at h3; subst h3; exact h2.trans h4

theorem finish_apply6_step_kept {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ place = ok s') :
    StepKept s s' := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨n, _, picked, h⟩ := bind_pair_ok_elim h
  have same : n = s.nd := by
    split at picked
    · obtain ⟨_, -, picked⟩ := bind_ok_elim picked
      obtain ⟨_, _, -, picked⟩ := bind_pair_ok_elim picked
      obtain ⟨_, _, inner, picked⟩ := bind_pair_ok_elim picked
      rw [ok.injEq, Prod.mk.injEq] at picked
      rw [← picked.1]
      split at inner
      · obtain ⟨_, -, inner⟩ := bind_ok_elim inner
        obtain ⟨_, -, inner⟩ := bind_ok_elim inner
        rw [ok.injEq, Prod.mk.injEq] at inner; exact inner.1.symm
      · rw [ok.injEq, Prod.mk.injEq] at inner; exact inner.1.symm
    · rw [ok.injEq, Prod.mk.injEq] at picked; exact picked.1.symm
  subst same
  dsimp only at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : StepKept s s1 := StepKept.after (schedule_step_kept hs1)
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : StepKept s1 s2 := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact .kept rfl
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_step_kept hs2
  exact (h1.trans h2).trans (resolve_owed_na_step_kept h)

/-- Handing a notice up, with the report of the router it may leave room for, is such a step once the notice is
no longer counted. -/
theorem pop_owed_up_step_kept {s out : ArrayLink} {places start used : Usize}
    (capacity : Link.up_capacity Mem s = ok places) (next : after s.owed_up_start places = ok start)
    (retry : retryAfterPop Mem s { s with owed_up_start := start, owed_up_len := used } = ok out) :
    StepKept { s with owed_up_len := used } out := by
  have popped : StepKept { s with owed_up_len := used } { s with owed_up_start := start, owed_up_len := used } := by
    refine ⟨.refl _, fun ready => ?_⟩
    rw [up_capacity_spec, ok.injEq] at capacity
    subst capacity
    obtain ⟨_, ran, value⟩ := after_spec s.owed_up_start 32#usize ready.owed_up_start (by scalar_tac)
    obtain rfl := Library.ok_inj (next.symm.trans ran)
    exact { ready with
      owed_up_start := by change start.val < 32; rw [value]; exact Nat.mod_lt _ (by decide) }
  refine popped.trans ?_
  have media : s.medium = .Ip ∨ s.medium = .Ethernet := by cases s.medium <;> simp
  rcases media with media | media
  · rw [retryAfterPop_bare Mem media (by rfl), ok.injEq] at retry
    rw [← retry]; exact .refl _
  · rw [retryAfterPop_ethernet Mem media (by rfl)] at retry
    split at retry
    · obtain ⟨_, -, retry⟩ := bind_ok_elim retry
      split at retry
      · exact owe_parameters_step_kept retry
      · rw [ok.injEq] at retry; rw [← retry]; exact .refl _
    · rw [ok.injEq] at retry; rw [← retry]; exact .refl _

end LinkLayerArp

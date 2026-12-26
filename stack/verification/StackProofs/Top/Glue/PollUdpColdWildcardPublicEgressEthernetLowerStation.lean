import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.WrapResolved

/-! # Link's own address across a header write

Native `wrap_resolved` to an IPv6 next hop first runs Neighbor Discovery's
`sending6`, then writes the interface's own address as the frame's source. No
step of `sending6` changes that address, the medium or the device MTU, so the
source is the address Link had before the send. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The medium, the device MTU and the interface's own address are the same. -/
def StationKept (s s' : ArrayLink) : Prop :=
  s'.medium = s.medium ∧ s'.device_mtu = s.device_mtu ∧ s'.address = s.address

namespace StationKept

theorem refl (s : ArrayLink) : StationKept s s := ⟨rfl, rfl, rfl⟩

theorem trans {s1 s2 s3 : ArrayLink} (h1 : StationKept s1 s2) (h2 : StationKept s2 s3) : StationKept s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private theorem after {s1 s2 s3 : ArrayLink}
    (h2 : StationKept s2 s3) (h1 : StationKept s1 s2 := by exact ⟨rfl, rfl, rfl⟩) : StationKept s1 s3 :=
  h1.trans h2

end StationKept

private def stationOf (s : ArrayLink) : Medium × U32 × Std.Array U8 6#usize :=
  (s.medium, s.device_mtu, s.address)

private def stationOfFields (r : LinkLayerNdCore.LinkStateFields) : Medium × U32 × Std.Array U8 6#usize :=
  let (medium, _, mtu, address, _) := r
  (medium, mtu, address)

private theorem kept_of_stationOf {s s' : ArrayLink} (h : stationOf s' = stationOf s) : StationKept s s' := by
  have h1 := Prod.mk.inj h
  have h2 := Prod.mk.inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

private theorem stationOf_of_kept {s s' : ArrayLink} (h : StationKept s s') : stationOf s' = stationOf s := by
  unfold stationOf; rw [h.1, h.2.1, h.2.2]

private theorem pop_owed_station_kept {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) : StationKept s s' := by
  have keep := LinkEffect.pop_owed_keeps_parts Mem h
  exact ⟨keep.medium, keep.device_mtu, keep.address⟩

private theorem schedule_station_kept {s s' : ArrayLink} {at_ : U64}
    (h : Link.schedule Mem s at_ = ok s') : StationKept s s' := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

private theorem queue_up_station_kept {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) : StationKept s s' := by
  unfold Link.queue_up at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

private theorem owe_up_station_kept {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : StationKept s s' :=
  queue_up_station_kept h

private theorem note_ns_evicted_station_kept {s s' : ArrayLink} {row : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted Mem s row = ok s') : StationKept s s' := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem owe_parameters_station_kept {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') : StationKept s s' := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨accepted, _, owe, h⟩ := bind_pair_ok_elim h
  have kept := owe_up_station_kept owe
  cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h <;>
    rw [← h] <;> exact kept

private theorem routers_changed_station_kept {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') : StationKept s s' := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · have kept := owe_parameters_station_kept h
    exact kept
  · rw [ok.injEq] at h
    rw [← h]
    exact ⟨rfl, rfl, rfl⟩

private theorem pass_router_station_kept {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') : StationKept s s' := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_station_kept h
    exact kept

private theorem remove_router_station_kept {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : StationKept s s' := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_station_kept h
    exact kept

private theorem drop_owed_na_to_station_kept {s s' : ArrayLink} {destination : U128}
    (h : discovery.Link.drop_owed_na_to Mem s destination = ok s') : StationKept s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_to_loop Mem st destination size k = ok res →
      stationOfFields res = stationOf st := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → stationOfFields res = stationOf st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => stationOfFields res = stationOf st))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        exact (ih st1 k res hres).trans (stationOf_of_kept (pop_owed_station_kept hpop))
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact kept_of_stationOf ht

private theorem fail_resolution6_station_kept {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : StationKept s s' := by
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
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨b, s1, hqu, h⟩ := bind_pair_ok_elim h
  have h1 := queue_up_station_kept hqu
  cases b with
  | false => rw [ite_eq_right Bool.false_ne_true, ok.injEq] at h; rw [← h]; exact h1
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨s2, hdrop, h⟩ := bind_ok_elim h
    have h2 := h1.trans (drop_owed_na_to_station_kept hdrop)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s3, h3, hpass⟩ := bind_ok_elim h
    have h4 := pass_router_station_kept hpass
    split at h3
    · obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      exact (h2.trans (StationKept.after (schedule_station_kept h3))).trans h4
    · rw [ok.injEq] at h3; subst h3; exact h2.trans h4

private theorem resolve_owed_na_station_kept {s s' : ArrayLink} {now : U64}
    {destination : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now destination en = ok s') :
    StationKept s s' := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize)
      (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.resolve_owed_na_loop Mem st now destination link size k = ok res →
      stationOfFields res = stationOf st := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → stationOfFields res = stationOf st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => stationOfFields res = stationOf st))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      cases item with
      | Arp _ =>
        dsimp only at hres
        obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
      | Nd out =>
        dsimp only at hres
        split at hres
        · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
          split at hres
          · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
            exact (ih st1 k res hres).trans (stationOf_of_kept (pop_owed_station_kept hpop))
          · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            have hr := ih _ k1 res hres
            exact hr
        · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
          exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨sl, -, h⟩ := bind_ok_elim h
    obtain ⟨res, hlp, h⟩ := bind_ok_elim h
    have ht := hloop en.link (Slice.len sl) s 0#usize res hlp
    rw [← ok.injEq.mp h]
    exact kept_of_stationOf ht

private theorem finish_apply6_station_kept {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ place = ok s') :
    StationKept s s' := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h; dsimp only at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : StationKept s s1 := StationKept.after (schedule_station_kept hs1)
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : StationKept s1 s2 := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_station_kept hs2
  exact (h1.trans h2).trans (resolve_owed_na_station_kept h)

private theorem give_up_place_station_kept {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) : StationKept s s' := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | resolving _ _ _ queue => exact queue_up_station_kept queue
  | idle => exact ⟨rfl, rfl, rfl⟩

private theorem apply6_station_kept {s s' : ArrayLink} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now address after1 actions confirmed = ok s') :
    StationKept s s' := by
  have routersKeep {s1 : ArrayLink}
      (routers : LinkEffect.Apply6Routers Mem s address actions.routers s1) :
      StationKept s s1 := by
    cases routers with
    | keep => exact StationKept.refl s
    | remove _ run => exact remove_router_station_kept run
  have evictionKeeps {before after : ArrayLink} {fresh : Bool} {row : nd.Neighbour6}
      (eviction : LinkEffect.Apply6Evict Mem before fresh row after) :
      StationKept before after := by
    cases eviction with
    | keep => exact StationKept.refl before
    | note _ _ giveUp note =>
      exact (give_up_place_station_kept giveUp).trans (note_ns_evicted_station_kept note)
  cases (LinkEffect.apply6_effect Mem s now address after1 actions confirmed s').mp h with
  | unreachable routers _ fail =>
    exact (routersKeep routers).trans (fail_resolution6_station_kept fail)
  | kept settle rest =>
    have routerStep := routersKeep settle.routers
    cases rest with
    | absent _ | full _ _ _ | exhaustedFresh | exhaustedUpdate => exact routerStep
    | forget _ _ _ note _ _ =>
      have resetKeeps := note_ns_evicted_station_kept note
      exact routerStep.trans resetKeeps
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact routerStep.trans (give_up_place_station_kept giveUp)
    | fresh _ _ _ _ place | update _ place =>
      have finished := finish_apply6_station_kept place.finish
      rw [LinkEffect.resolution_for_state Mem place.allocation] at finished
      exact (routerStep.trans (evictionKeeps place.evict)).trans finished

private theorem neighbour_timer_station_kept {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : StationKept s s' := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_station_kept h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_kept h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_kept h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_kept h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_station_kept h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

/-- `sending6`, the Neighbor Discovery step of every IPv6 send, keeps the
station fields. -/
private theorem sending6_station_kept {s s' : ArrayLink} {now : U64} {address destination : U128}
    (h : discovery.Link.sending6 Mem s now address destination = ok s') :
    StationKept s s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : StationKept s s1 := by
      split at hs1
      · obtain ⟨_, -, hs1⟩ := bind_ok_elim hs1
        rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
      have h2 : StationKept s1 s2 := by
        split at hs2
        · exact neighbour_timer_station_kept hs2
        · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact (h1.trans h2).trans (apply6_station_kept h)
      · rw [ok.injEq] at h; rw [← h]; exact h1.trans h2

/-- Native `wrap_resolved` keeps the medium, the device MTU and the interface's
own address, for an IPv6 next hop included. -/
theorem link_wrap_resolved_keeps_station {link next : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (run : Link.wrap_resolved Mem link now rq mac out = ok (next, out')) : StationKept link next := by
  cases LinkEffect.wrap_resolved_to_run Mem run with
  | bare | v4 => exact .refl _
  | v6 _ _ wrapped =>
    unfold Link.wrapping6 at wrapped
    obtain ⟨advanced, advance, wrapped⟩ := Library.bind_ok_inv wrapped
    obtain ⟨_, _, wrapped⟩ := Library.bind_ok_inv wrapped
    rw [LinkEffect.advance_eq] at advance
    cases Library.ok_inj advance
    exact (sending6_station_kept wrapped).after

#print axioms link_wrap_resolved_keeps_station

end StackGlue.Poll

import RouterProofs.Top.BridgePlacesWireWork
import FictionetLayerLinkCounted.HEADER
import FictionetLayerLinkCounted.IPV6
import FictionetLayerLinkCounted.discovery_Link_expire_anycast_owed_loop
import FictionetLayerLinkCounted.discovery_Link_write_nd_ready
import FictionetLayerLinkCounted.discovery_Link_emit_dad
import FictionetLayerLinkCounted.discovery_Link_emit_ns
import FictionetLayerLinkCounted.Link_request_header
import FictionetLayerLinkCounted.Link_free_place
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_deferred
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_prepare
import LinkWork.Tables
import LinkWork.Loops.RingScan
import LinkWork.Loops.Select

/-! # Router `RouterLink` prepare/emit leaf work bounds

Provides concrete counted work bounds on `RouterLink` arenas for
`ready_dad`, `ready_ns`, `nd_ready_len`, `write_nd_ready`, `Link::emit`
(split by owed / ND / ARP-only paths), `expire_anycast_owed`, `request_header`,
and `deferred`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

section BoundedIntro
unseal _root_.Counted.Bounded
private theorem emit_bounded_of_run {α : Type _} {t : C α} {K : Nat}
    (h : ∀ r c, t.run = ok (r, c) → c ≤ K) : Bounded t K := h
end BoundedIntro

private theorem places_owned_len_le_e (n : PNd) (rows : Slice nd.Own)
    (h : nd.Nd.owned Effect.Places.placesMem n = ok rows) : (Slice.len rows).val ≤ 8 :=
  (Work.Interface.places_owned_success_bounds n rows h).2

private theorem places_nbs_ref_len_e (s : PLink) (rows : Slice Neighbour)
    (h : Effect.Places.placesMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref
      s.neighbours = ok rows) : (Slice.len rows).val ≤ 8 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at h
  rw [LinkLayerState.array_as_ref_eq] at h
  obtain rfl := Library.ok_inj h
  rw [Slice.len_val, Slice.length, Array.val_to_slice, s.neighbours.property]; decide

private theorem places_nbs_len_le_e (s : PLink) (cnt : Usize)
    (h : Link.neighbours_len Effect.Places.placesMem s = ok cnt) : cnt.val ≤ 8 := by
  rw [Effect.Interface.places_neighbours_len_eq] at h
  obtain rfl := Library.ok_inj h; decide

theorem places_ready_dad_work (s : PLink) (now : U64) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.ready_dad Effect.Places.placesMem s now) 40 := by
  have hcost : 1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost +
      8 * (1 + fictionet_layer_link.Counted.elapsed.cost +
        fictionet_layer_link.Counted.when_elapsed.cost)) ≤ 40 := by cost_norm; omega
  refine Bounded.mono ?_ hcost
  unfold fictionet_layer_link.Counted.discovery.Link.ready_dad
  apply Bounded.bind_tick
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_dep (fictionet_layer_link.Counted.nd.Nd.owned.bounded Effect.Places.placesMem s.nd)
  intro rows c run
  have hnat := (fictionet_layer_link.Counted.nd.Nd.owned.erase Effect.Places.placesMem s.nd rows).mpr
    ⟨c, run⟩
  have hlen := places_owned_len_le_e s.nd rows hnat
  exact (fictionet_layer_link.Counted.discovery.Link.ready_dad_loop_rounds_le now _ s.nd.retrans_ms
    rows 0#usize).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]
      exact Nat.mul_le_mul_right _ hlen)

theorem places_ready_ns_work (s : PLink) (now : U64) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.ready_ns Effect.Places.placesMem s now) 64 := by
  have hcl : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  have has := fictionet_layer_link.Counted.nd.Nd.assigned_source.work (N := 8)
    Effect.Places.placesMem s.nd (places_owned_len_le_e s.nd)
  have hcost : 1 + (2 + ((1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) + (1 +
      8 * (1 + fictionet_layer_link.Counted.discovery.Link.ns_ready.cost)))) ≤ 64 := by
    cost_norm; omega
  refine Bounded.mono ?_ hcost
  unfold fictionet_layer_link.Counted.discovery.Link.ready_ns
  apply Bounded.bind_tick
  apply Bounded.bind_dep hcl
  intro cnt c run
  have hnat := (fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd cnt).mpr
    ⟨c, run⟩
  rw [Effect.Interface.places_cache_len_eq] at hnat
  obtain rfl := Library.ok_inj hnat
  apply Bounded.bind has; intro _
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage; intro cache _
    exact (fictionet_layer_link.Counted.discovery.Link.ready_ns_loop_rounds_le Effect.Places.placesMem
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      now 8#usize cache 0#usize).mono (Nat.le_refl _)

theorem places_nd_ready_len_work (s : PLink) (now : U64) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.nd_ready_len Effect.Places.placesMem s now)
      140 := by
  have hdad := places_ready_dad_work s now
  have hns := places_ready_ns_work s now
  have hcl : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  have hrs : Bounded (fictionet_layer_link.Counted.discovery.Link.ready_rs Effect.Places.placesMem s now)
      (1 + fictionet_layer_link.Counted.elapsed.cost + fictionet_layer_link.Counted.when_elapsed.cost) := by
    unfold fictionet_layer_link.Counted.discovery.Link.ready_rs; bound_done_split
  have has := fictionet_layer_link.Counted.nd.Nd.assigned_source.work (N := 8)
    Effect.Places.placesMem s.nd (places_owned_len_le_e s.nd)
  have hcost : 1 + 40 + 1 + fictionet_layer_link.Counted.discovery.dad_probe.cost +
      fictionet_layer_link.Counted.ndwire.packet_len.cost + 64 + 2 +
      (1 + fictionet_layer_link.Counted.elapsed.cost + fictionet_layer_link.Counted.when_elapsed.cost) +
      (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) ≤ 140 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.nd_ready_len
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hdad (fun _ _ _ => ?_) (by omega)
  bound_ite
  · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro o _
    refine Bounded.bind_sub (fictionet_layer_link.Counted.discovery.dad_probe.bounded o)
      (fun no _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.ndwire.packet_len.bounded no)
      (fun _ _ _ => ?_) (by omega)
    exact (Bounded.liftT _).mono (Nat.zero_le _)
  · refine Bounded.bind_sub hns (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub hcl (fun _ _ _ => ?_) (by omega)
    bound_ite
    · apply Bounded.bind_lift; intro _ _
      apply Bounded.bind_lift; intro _ _
      exact (Bounded.liftT _).mono (Nat.zero_le _)
    · refine Bounded.bind_sub hrs (fun _ _ _ => ?_) (by omega)
      bound_ite
      · refine Bounded.bind_sub has (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_sub (K₁ := 0) (by bound_ite <;> exact Bounded.pure_le _ _)
          (fun _ _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        exact (Bounded.liftT _).mono (Nat.zero_le _)
      · exact Bounded.pure_le _ _

theorem places_write_nd_ready_work (s : PLink) (now : U64) (out : Slice U8) (hout : out.length ≤ 102) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.write_nd_ready Effect.Places.placesMem
      s now out) 2900 := by
  have hdue_w : ∀ l : PLink, Bounded (fictionet_layer_link.Counted.discovery.Link.next_due
      Effect.Places.placesMem l) 265 := fun l =>
    (Work.Interface.places_next_due_work l).mono (by unfold Work.Interface.placesDueCost; cost_norm; omega)
  have hdp : ∀ o, Bounded (fictionet_layer_link.Counted.discovery.dad_probe o) 4 := fun o =>
    (fictionet_layer_link.Counted.discovery.dad_probe.bounded o).mono (by cost_norm; omega)
  have hno : ∀ n, Bounded (fictionet_layer_link.Counted.ndwire.nonce_octets n) 4 := fun n =>
    (fictionet_layer_link.Counted.ndwire.nonce_octets.bounded n).mono (by cost_norm; omega)
  have haa : ∀ t, Bounded (fictionet_layer_link.Counted.discovery.active_at t) 4 := fun t =>
    (fictionet_layer_link.Counted.discovery.active_at.bounded t).mono (by cost_norm; omega)
  have hsn : ∀ a, Bounded (fictionet_layer_link.Counted.nd.solicited_node a) 4 := fun a =>
    (fictionet_layer_link.Counted.nd.solicited_node.bounded a).mono (by cost_norm; omega)
  have hgl : ∀ g, Bounded (fictionet_layer_link.Counted.nd.group_link g) 4 := fun g =>
    (fictionet_layer_link.Counted.nd.group_link.bounded g).mono (by cost_norm; omega)
  have hwi : ∀ w t, Bounded (fictionet_layer_link.Counted.when_is w t) 4 := fun w t =>
    (fictionet_layer_link.Counted.when_is.bounded w t).mono (by cost_norm; omega)
  have hdad := places_ready_dad_work s now
  have hns := places_ready_ns_work s now
  have hcl : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  have hrs : Bounded (fictionet_layer_link.Counted.discovery.Link.ready_rs Effect.Places.placesMem s now)
      8 := by
    have hc : 1 + fictionet_layer_link.Counted.elapsed.cost +
        fictionet_layer_link.Counted.when_elapsed.cost ≤ 8 := by cost_norm; omega
    refine Bounded.mono ?_ hc
    unfold fictionet_layer_link.Counted.discovery.Link.ready_rs; bound_done_split
  have has := fun l : PLink => (fictionet_layer_link.Counted.nd.Nd.assigned_source.work (N := 8)
    Effect.Places.placesMem l.nd (places_owned_len_le_e l.nd)).mono (by cost_norm; omega : _ ≤ 16)
  have hwh := Work.Interface.places_write_header_work out
  have hed : ∀ at_, Bounded (fictionet_layer_link.Counted.discovery.Link.emit_dad
      Effect.Places.placesMem s now at_ out) 2770 := by
    intro at_
    unfold fictionet_layer_link.Counted.discovery.Link.emit_dad
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro own _
    refine Bounded.bind_sub (hdp own) (fun msg _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hwh msg.to s.address IPV6) (fun out1 c1 h1 => ?_) (by omega)
    have ho1 : out1.length ≤ 102 := by rw [write_header_out_len h1]; exact hout
    refine Bounded.bind_sub (hno own.nonce) (fun a _ _ => ?_) (by omega)
    apply Bounded.bind_lift; rintro ⟨s1, _⟩ hs1; dsimp only
    refine Bounded.bind_sub (ndwire_write_places_work msg a s1 ((slice_mut_from_len_le hs1).trans ho1))
      (fun _ _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (haa _) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_storage_sub (fun pair _ => ?_) (by omega)
    rcases pair with ⟨_, _⟩; dsimp only
    apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
    apply Bounded.bind_lift; intro _ _
    exact (Bounded.bind (hdue_w _) fun _ => Bounded.pure _).mono (by omega)
  have hens : ∀ place, Bounded (fictionet_layer_link.Counted.discovery.Link.emit_ns
      Effect.Places.placesMem s now place out) 2770 := by
    intro place
    unfold fictionet_layer_link.Counted.discovery.Link.emit_ns
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro n _
    refine Bounded.bind_sub (has s) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := 8) (by
      cases n.want_ns
      · exact Bounded.pure_le _ _
      · exact (Bounded.bind (hsn n.address) fun g =>
          Bounded.bind (hgl g) fun _ => Bounded.pure _).mono (by omega)
      · exact Bounded.pure_le _ _) (fun triple _ _ => ?_) (by omega)
    rcases triple with ⟨e, _, to_⟩; dsimp only
    refine Bounded.bind_sub (hwh to_ s.address IPV6) (fun out1 c1 h1 => ?_) (by omega)
    have ho1 : out1.length ≤ 102 := by rw [write_header_out_len h1]; exact hout
    apply Bounded.bind_lift; rintro ⟨s1, _⟩ hs1; dsimp only
    refine Bounded.bind_sub (ndwire_write_places_work _ s.address s1 ((slice_mut_from_len_le hs1).trans ho1))
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := 4) (by
      cases e.reach with
      | Stale => exact Bounded.pure_le _ _
      | Incomplete | Reachable | Delay | Probe =>
        apply Bounded.bind_lift; intro _ _
        exact (Bounded.bind (haa _) fun _ => Bounded.pure _).mono (by omega))
      (fun pair _ _ => ?_) (by omega)
    rcases pair with ⟨_, _⟩; dsimp only
    refine Bounded.bind_storage_sub (fun pair _ => ?_) (by omega)
    rcases pair with ⟨_, _⟩; dsimp only
    apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
    apply Bounded.bind_lift; intro _ _
    exact (Bounded.bind (hdue_w _) fun _ => Bounded.pure _).mono (by omega)
  have hers : Bounded (fictionet_layer_link.Counted.discovery.Link.emit_rs
      Effect.Places.placesMem s now out) 2770 := by
    unfold fictionet_layer_link.Counted.discovery.Link.emit_rs
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (has s) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := 0) (by bound_ite <;> exact Bounded.pure_le _ _)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hgl nd.ALL_ROUTERS) (fun a _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hwh a s.address IPV6) (fun out1 c1 h1 => ?_) (by omega)
    have ho1 : out1.length ≤ 102 := by rw [write_header_out_len h1]; exact hout
    apply Bounded.bind_lift; rintro ⟨s1, _⟩ hs1; dsimp only
    refine Bounded.bind_sub (ndwire_write_places_work _ s.address s1 ((slice_mut_from_len_le hs1).trans ho1))
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hwi s.nd.last_rs now) (fun _ _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (K₁ := 4) (by
      bound_ite
      · apply Bounded.bind_lift; intro _ _
        exact (Bounded.bind (haa _) fun _ => Bounded.pure _).mono (by omega)
      · exact Bounded.pure_le _ _) (fun pair _ _ => ?_) (by omega)
    rcases pair with ⟨_, _⟩; dsimp only
    exact (Bounded.bind (hdue_w _) fun _ => Bounded.pure _).mono (by omega)
  unfold fictionet_layer_link.Counted.discovery.Link.write_nd_ready
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hdad (fun dad _ _ => ?_) (by omega)
  bound_ite
  · refine Bounded.bind_sub (hed dad) (fun pair _ _ => ?_) (by omega)
    rcases pair with ⟨_, _⟩; exact Bounded.pure_le _ _
  · refine Bounded.bind_sub hns (fun ns _ _ => ?_) (by omega)
    refine Bounded.bind_sub hcl (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine Bounded.bind_sub (hens ns) (fun pair _ _ => ?_) (by omega)
      rcases pair with ⟨_, _⟩; exact Bounded.pure_le _ _
    · refine Bounded.bind_sub hrs (fun _ _ _ => ?_) (by omega)
      bound_ite
      · refine Bounded.bind_sub hers (fun pair _ _ => ?_) (by omega)
        rcases pair with ⟨_, _⟩; exact Bounded.pure_le _ _
      · exact Bounded.pure_le _ _

/-- Work bound for `Link::emit` when `s.owed_len ≠ 0` (`owed_len ≤ 8`, `out.length ≤ 102`). -/
theorem places_emit_work_owed (s : PLink) (now : U64) (out : Slice U8)
    (hinv : Effect.Interface.PlacesLinkInv s) (hpos : s.owed_len ≠ 0#usize) (hout : out.length ≤ 102) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out) 2540 := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hpopC : fictionet_layer_link.Counted.popBound 8 ≤ 40 := by
    unfold fictionet_layer_link.Counted.popBound; omega
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem s now)
    (fun s1 c1 h1 => ?_) (by omega)
  have hs1eq : s1 = LinkEffect.advancedLink s now := by
    have hnat := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem s now s1).mpr
      ⟨c1, h1⟩
    rw [LinkEffect.advance_eq] at hnat; exact (Library.ok_inj hnat).symm
  have hne1 : ¬ s1.owed_len = 0#usize := by rw [hs1eq]; exact hpos
  have howed1 : s1.owed_len.val ≤ 8 := by rw [hs1eq]; exact hinv.owed_len_le
  rw [ite_eq_right hne1]
  refine Bounded.bind_sub
    ((fictionet_layer_link.Counted.Link.pop_owed_bounded Effect.Places.placesMem s1 0#usize howed1).mono
      hpopC) (fun pair _ _ => ?_) (by omega)
  rcases pair with ⟨owed, s2⟩
  cases owed with
  | Arp arp =>
    exact (Bounded.bind (places_write_arp_work s2 arp out hout) fun _ => Bounded.pure _).mono
      (by omega)
  | Nd msg =>
    refine Bounded.bind_sub (Work.Interface.places_write_header_work out msg.to s2.address IPV6)
      (fun out1 c2 h2 => ?_) (by omega)
    have ho1 : out1.length ≤ 102 := by rw [write_header_out_len h2]; exact hout
    apply Bounded.bind_lift; rintro ⟨sl, _⟩ hsl
    exact (Bounded.bind (ndwire_write_places_work msg s2.address sl ((slice_mut_from_len_le hsl).trans ho1))
      fun _ => Bounded.pure _).mono (by omega)

/-- Work bound for `Link::emit` when `s.owed_len = 0` (`out.length ≤ 102`).
When `write_nd_ready` emits an ND frame, `write_request` is skipped; when it does not,
only the light `ready_*` checks plus `write_request` run. -/
theorem places_emit_work_nd_ready (s : PLink) (now : U64) (out : Slice U8)
    (hzero : s.owed_len = 0#usize) (hout : out.length ≤ 102) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out) 2920 := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hcl : ∀ n : PNd, Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len
      Effect.Places.placesMem n) 2 := fun n => by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  have hrs : ∀ l : PLink, ∀ t, Bounded (fictionet_layer_link.Counted.discovery.Link.ready_rs
      Effect.Places.placesMem l t) 8 := fun l t => by
    have hc : 1 + fictionet_layer_link.Counted.elapsed.cost +
        fictionet_layer_link.Counted.when_elapsed.cost ≤ 8 := by cost_norm; omega
    refine Bounded.mono ?_ hc
    unfold fictionet_layer_link.Counted.discovery.Link.ready_rs; bound_done_split
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem s now)
    (fun s1 c1 h1 => ?_) (by omega)
  have hs1eq : s1 = LinkEffect.advancedLink s now := by
    have hnat := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem s now s1).mpr
      ⟨c1, h1⟩
    rw [LinkEffect.advance_eq] at hnat; exact (Library.ok_inj hnat).symm
  have hz1 : s1.owed_len = 0#usize := by rw [hs1eq]; exact hzero
  rw [ite_eq_left hz1]
  have hstep : ∀ triple c2,
      (fictionet_layer_link.Counted.discovery.Link.write_nd_ready Effect.Places.placesMem
        s1 s1.now out).run = ok (triple, c2) →
      (triple.1 = true ∧ c2 ≤ 2900) ∨ (triple.1 = false ∧ triple.2 = (s1, out) ∧ c2 ≤ 120) := by
    intro triple c2 h2
    have hc2 := (places_write_nd_ready_work s1 s1.now out hout).run_le h2
    rcases triple with ⟨wrote, s2, out1⟩
    cases wrote with
    | true => exact Or.inl ⟨rfl, hc2⟩
    | false =>
      right
      unfold fictionet_layer_link.Counted.discovery.Link.write_nd_ready at h2
      obtain ⟨_, ct, hr0, htick, h2, hce0⟩ := _root_.Counted.run_bind_inv_explicit h2
      have hct : ct ≤ 1 := Bounded.tick.run_le htick
      obtain ⟨dad, cd, hr1, hd, h2, hce1⟩ := _root_.Counted.run_bind_inv_explicit h2
      have hcd := (places_ready_dad_work s1 s1.now).run_le hd
      by_cases hdl : dad < s1.nd.own_len
      · rw [ite_eq_left hdl] at h2
        obtain ⟨_, _, _, _, hpure, _⟩ := _root_.Counted.run_bind_inv_explicit h2
        obtain ⟨heq, _⟩ := _root_.Counted.run_pure_value_ok hpure
        cases (Prod.mk.inj heq).1
      · rw [ite_eq_right hdl] at h2
        obtain ⟨ns, cn, hr2, hn, h2, hce2⟩ := _root_.Counted.run_bind_inv_explicit h2
        have hcn := (places_ready_ns_work s1 s1.now).run_le hn
        obtain ⟨cl, ccl, hr3, hcl_r, h2, hce3⟩ := _root_.Counted.run_bind_inv_explicit h2
        have hccl := (hcl s1.nd).run_le hcl_r
        by_cases hnl : ns < cl
        · rw [ite_eq_left hnl] at h2
          obtain ⟨_, _, _, _, hpure, _⟩ := _root_.Counted.run_bind_inv_explicit h2
          obtain ⟨heq, _⟩ := _root_.Counted.run_pure_value_ok hpure
          cases (Prod.mk.inj heq).1
        · rw [ite_eq_right hnl] at h2
          obtain ⟨b, cb, hr4, hb, h2, hce4⟩ := _root_.Counted.run_bind_inv_explicit h2
          have hcb := (hrs s1 s1.now).run_le hb
          cases b with
          | true =>
            simp only [↓reduceIte] at h2
            obtain ⟨_, _, _, _, hpure, _⟩ := _root_.Counted.run_bind_inv_explicit h2
            obtain ⟨heq, _⟩ := _root_.Counted.run_pure_value_ok hpure
            cases (Prod.mk.inj heq).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨heq, hcr⟩ := _root_.Counted.run_pure_value_ok h2
            exact ⟨rfl, (Prod.mk.inj heq).2, by omega⟩
  apply emit_bounded_of_run
  intro res c hrun
  obtain ⟨⟨wrote, s2, out1⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  rcases hstep (wrote, s2, out1) c2 h2 with ⟨rfl, hc2⟩ | ⟨rfl, hp, hc2⟩
  · simp only [↓reduceIte] at h3
    obtain ⟨_, hc3⟩ := _root_.Counted.run_pure_value_ok h3; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp.symm
    simp only [Bool.false_eq_true, ↓reduceIte] at h3
    have hc3 := (places_write_request_work s1 out hout).run_le h3; omega

/-- Tight work bound for `Link::emit` when `s.owed_len = 0` and no ND frame is ready
(only ARP `write_request` runs; `out.length ≤ 102`). -/
theorem places_emit_work_arp_only (s : PLink) (now : U64) (out : Slice U8)
    (hzero : s.owed_len = 0#usize) (hout : out.length ≤ 102)
    (hno_nd : ∀ s1, s1 = LinkEffect.advancedLink s now →
      discovery.Link.ready_dad Effect.Places.placesMem s1 s1.now = ok s1.nd.own_len ∧
      discovery.Link.ready_ns Effect.Places.placesMem s1 s1.now = ok 8#usize ∧
      discovery.Link.ready_rs Effect.Places.placesMem s1 s1.now = ok false) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out) 475 := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hcl : ∀ n : PNd, Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len
      Effect.Places.placesMem n) 2 := fun n => by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  have hrs : ∀ l : PLink, ∀ t, Bounded (fictionet_layer_link.Counted.discovery.Link.ready_rs
      Effect.Places.placesMem l t) 8 := fun l t => by
    have hc : 1 + fictionet_layer_link.Counted.elapsed.cost +
        fictionet_layer_link.Counted.when_elapsed.cost ≤ 8 := by cost_norm; omega
    refine Bounded.mono ?_ hc
    unfold fictionet_layer_link.Counted.discovery.Link.ready_rs; bound_done_split
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem s now)
    (fun s1 c1 h1 => ?_) (by omega)
  have hs1eq : s1 = LinkEffect.advancedLink s now := by
    have hnat := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem s now s1).mpr
      ⟨c1, h1⟩
    rw [LinkEffect.advance_eq] at hnat; exact (Library.ok_inj hnat).symm
  have hz1 : s1.owed_len = 0#usize := by rw [hs1eq]; exact hzero
  rw [ite_eq_left hz1]
  obtain ⟨hndad, hnns, hnrs⟩ := hno_nd s1 hs1eq
  have hwnr : Bounded (fictionet_layer_link.Counted.discovery.Link.write_nd_ready
      Effect.Places.placesMem s1 s1.now out) 120 := by
    unfold fictionet_layer_link.Counted.discovery.Link.write_nd_ready
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (places_ready_dad_work s1 s1.now) (fun dad cd hd => ?_) (by omega)
    have hdeq : dad = s1.nd.own_len := Library.ok_inj
      (((fictionet_layer_link.Counted.discovery.Link.ready_dad.erase Effect.Places.placesMem
        s1 s1.now dad).mpr ⟨cd, hd⟩).symm.trans hndad)
    rw [hdeq, ite_eq_right (by scalar_tac)]
    refine Bounded.bind_sub (places_ready_ns_work s1 s1.now) (fun ns cn hn => ?_) (by omega)
    have hneq : ns = 8#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.discovery.Link.ready_ns.erase Effect.Places.placesMem
        s1 s1.now ns).mpr ⟨cn, hn⟩).symm.trans hnns)
    refine Bounded.bind_sub (hcl s1.nd) (fun cl cc hc => ?_) (by omega)
    have hceq : cl = 8#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem
        s1.nd cl).mpr ⟨cc, hc⟩).symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    rw [hneq, hceq, ite_eq_right (by decide)]
    refine Bounded.bind_sub (hrs s1 s1.now) (fun b cb hb => ?_) (by omega)
    have hbeq : b = false := Library.ok_inj
      (((fictionet_layer_link.Counted.discovery.Link.ready_rs.erase Effect.Places.placesMem
        s1 s1.now b).mpr ⟨cb, hb⟩).symm.trans hnrs)
    rw [hbeq]; exact Bounded.pure_le _ _
  refine Bounded.bind_sub hwnr (fun triple c2 h2 => ?_) (by omega)
  rcases triple with ⟨wrote, s2, out1⟩
  have hres : wrote = false ∧ s2 = s1 ∧ out1 = out := by
    have hnat := (fictionet_layer_link.Counted.discovery.Link.write_nd_ready.erase
      Effect.Places.placesMem s1 s1.now out (wrote, s2, out1)).mpr ⟨c2, h2⟩
    unfold discovery.Link.write_nd_ready at hnat
    simp only [hndad, hnns, Effect.Interface.places_cache_len_eq, hnrs, Std.bind_ok,
      lt_irrefl, Bool.false_eq_true, ↓reduceIte] at hnat
    have heq := Library.ok_inj hnat
    exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj (Prod.mk.inj heq).2).1.symm,
      (Prod.mk.inj (Prod.mk.inj heq).2).2.symm⟩
  obtain ⟨rfl, hs2, hout1⟩ := hres
  rw [hs2, hout1]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact (places_write_request_work s1 out hout).mono (by omega)

theorem places_emit_expire_anycast_owed_work (s : PLink) (now : U64) (held : s.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed Effect.Places.placesMem
      s now) 285 := by
  unfold fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
  refine Bounded.bind_sub
    ((fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed_loop_rounds_le
      Effect.Places.placesMem s now (Slice.len rows) 0#usize held).mono (K' := 280) (by
        have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]
        have := Nat.mul_le_mul_right (11 + 3 * 8) held; omega))
    (fun row _ _ => ?_) (by omega)
  rcases row with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact Bounded.pure_le _ _

theorem places_request_header_work (s : PLink) :
    Bounded (fictionet_layer_link.Counted.Link.request_header Effect.Places.placesMem s) 360 := by
  have hfail := Work.Interface.places_fail_due_arp_work
  have hw := fun (l : PLink) (t : U64) => fictionet_layer_link.Counted.Link.wanted.work (N := 8)
    Effect.Places.placesMem l t (places_nbs_len_le_e l)
  have hna := Work.Interface.places_next_arp_work
  have hfp : ∀ (l : PLink) (t : U64), Bounded (fictionet_layer_link.Counted.Link.free_place
      Effect.Places.placesMem l t)
      (1 + ((1 + (1 + 8)) + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
          8 * (1 + fictionet_layer_link.Counted.Link.free.cost)))))) := fun l t => by
    have hfe := fictionet_layer_link.Counted.Link.first_empty.work (N := 8)
      Effect.Places.placesMem l (places_nbs_ref_len_e l)
    have hff := fictionet_layer_link.Counted.Link.first_free.work (N := 8)
      Effect.Places.placesMem l t (places_nbs_len_le_e l)
    unfold fictionet_layer_link.Counted.Link.free_place
    apply Bounded.bind_tick
    apply Bounded.bind hfe; intro _
    apply Bounded.bind (fictionet_layer_link.Counted.Link.neighbours_len.bounded
      Effect.Places.placesMem l); intro _
    bound_ite
    · exact Bounded.pure_le _ _
    · exact hff
  have hc : 1 + Work.Interface.placesFailDueArpCost +
      (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        8 * (2 + fictionet_layer_link.Counted.pending.cost +
          fictionet_layer_link.Counted.spaced.cost))) +
      fictionet_layer_link.Counted.Link.neighbours_len.cost +
      (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        8 * (2 + fictionet_layer_link.Counted.pending.cost +
          fictionet_layer_link.Counted.Link.ready_at.cost))) +
      (1 + ((1 + (1 + 8)) + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
          8 * (1 + fictionet_layer_link.Counted.Link.free.cost)))))) ≤ 360 := by
    unfold Work.Interface.placesFailDueArpCost; cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.request_header
  refine Bounded.bind_tick_sub ?_ (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (hfail s s.now) (fun s1 _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hw s1 s.now) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.neighbours_len.bounded
      Effect.Places.placesMem s1) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine Bounded.bind_sub (hna s1) (fun _ _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro _ _
      refine Bounded.bind_sub (hfp s1 s.now) (fun _ _ _ => ?_) (by omega)
      bound_ite <;> exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

theorem places_deferred_work (s : PLink) (now : U64) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
      Effect.Places.placesMem s now) 10 := by
  have hc : 1 + fictionet_layer_link.Counted.Link.advance.cost ≤ 10 := by cost_norm; omega
  refine Bounded.mono ?_ hc
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
  bound_done_split

/-- Every `ndwire.packet_len` value is at most `88`. -/
theorem ndwire_packet_len_le {out : ndwire.NdOut} {n : Usize}
    (h : ndwire.packet_len out = ok n) : n.val ≤ 88 := by
  unfold ndwire.packet_len at h
  obtain ⟨opt, hopt, h⟩ := Library.bind_ok_inv h
  obtain ⟨fl, hfl, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
  have hoptv : opt.val ≤ 8 := by
    cases ho : out.option <;> rw [ho] at hopt <;> obtain rfl := Library.ok_inj hopt <;> decide
  have hflv : fl.val ≤ 40 := by
    unfold ndwire.fixed_len at hfl
    cases hh : out.header <;> rw [hh] at hfl <;> obtain rfl := Library.ok_inj hfl <;> decide
  have hs1v : s1.val = ndwire.IPV6_HEADER.val + fl.val := Library.add_val hs1
  have hnv : n.val = s1.val + opt.val := Library.add_val h
  have h40 : ndwire.IPV6_HEADER.val = 40 := by unfold ndwire.IPV6_HEADER; decide
  omega

/-- Every `Link::owed_len_of` value is at most `102`. -/
theorem places_owed_len_of_le {o : Owed} {n : Usize}
    (h : Link.owed_len_of Effect.Places.placesMem o = ok n) : n.val ≤ 102 := by
  unfold Link.owed_len_of at h
  cases o with
  | Arp _ =>
    obtain rfl := Library.ok_inj h; unfold MIN_FRAME; decide
  | Nd out =>
    obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
    have hiv := ndwire_packet_len_le hi
    have hnv : n.val = HEADER.val + i.val := Library.add_val h
    have h14 : HEADER.val = 14 := by unfold HEADER; decide
    omega

/-- Every `discovery::Link::nd_ready_len` value is at most `102`. -/
theorem places_nd_ready_len_le {s : PLink} {now : U64} {n : Usize}
    (h : discovery.Link.nd_ready_len Effect.Places.placesMem s now = ok n) : n.val ≤ 102 := by
  unfold discovery.Link.nd_ready_len at h
  obtain ⟨dad, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨no, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
    have hiv := ndwire_packet_len_le hi
    have hnv : n.val = HEADER.val + i.val := Library.add_val h
    have h14 : HEADER.val = 14 := by unfold HEADER; decide
    omega
  · obtain ⟨ns, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨cl, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨i2, hi2, h⟩ := Library.bind_ok_inv h
      obtain ⟨i3, hi3, h⟩ := Library.bind_ok_inv h
      have h14 : HEADER.val = 14 := by unfold HEADER; decide
      have h40 : ndwire.IPV6_HEADER.val = 40 := by unfold ndwire.IPV6_HEADER; decide
      have h2 := Library.add_val hi2
      have h3 := Library.add_val hi3
      have h4 := Library.add_val h
      have h24 : (24#usize : Usize).val = 24 := rfl
      have h8 : (8#usize : Usize).val = 8 := rfl
      omega
    · obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨opt, hopt, h⟩ := Library.bind_ok_inv h
        obtain ⟨i3, hi3, h⟩ := Library.bind_ok_inv h
        obtain ⟨i4, hi4, h⟩ := Library.bind_ok_inv h
        have hoptv : opt.val ≤ 8 := by
          split at hopt <;> (obtain rfl := Library.ok_inj hopt; decide)
        have h14 : HEADER.val = 14 := by unfold HEADER; decide
        have h40 : ndwire.IPV6_HEADER.val = 40 := by unfold ndwire.IPV6_HEADER; decide
        have h3 := Library.add_val hi3
        have h4 := Library.add_val hi4
        have h5 := Library.add_val h
        have h8 : (8#usize : Usize).val = 8 := rfl
        omega
      · obtain rfl := Library.ok_inj h; decide

/-- Every header length returned by `Link::request_header` is at most `102`. -/
theorem places_request_header_len_le {s s' : PLink}
    {own : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (h : Link.request_header Effect.Places.placesMem s = ok (some own, s')) :
    own.len.val ≤ 102 := by
  unfold Link.request_header at h
  split at h
  · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h <;> (obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb)
    · obtain ⟨ho, _⟩ := Library.ok_pair_inj h
      obtain rfl := Option.some.inj ho
      unfold MIN_FRAME; decide

/-- Every header length returned by `Link::prepare` is at most `102`. -/
theorem places_prepare_header_len_le {s s' : PLink} {now : U64}
    {own : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s now = ok (some own, s')) :
    own.len.val ≤ 102 := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
        · obtain ⟨ho, _⟩ := Library.ok_pair_inj h
          obtain rfl := Option.some.inj ho
          exact places_nd_ready_len_le hlen
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
        · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
          · exact places_request_header_len_le h
    · split at h
      · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
        · exact places_request_header_len_le h
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨hb, _⟩ := Library.ok_pair_inj h; cases hb
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
      obtain ⟨ho, _⟩ := Library.ok_pair_inj h
      obtain rfl := Option.some.inj ho
      exact places_owed_len_of_le hi

end RouterProofs.Top

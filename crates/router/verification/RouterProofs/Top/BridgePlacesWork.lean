import RouterProofs.Top.BridgePlacesLink
import FictionetLayerLinkCounted.Link_new
import FictionetLayerLinkCounted.Link_call
import FictionetLayerLinkCounted.Link_address4
import FictionetLayerLinkCounted.discovery_Link_request
import FictionetLayerLinkCounted.discovery_Link_install
import FictionetLayerLinkCounted.discovery_Link_withdraw_own_loop
import FictionetLayerLinkCounted.Link_owe_up
import FictionetLayerLinkCounted.Link_queue_up
import FictionetLayerLinkCounted.Link_up_capacity
import LinkWork.AddressCalls
import LinkWork.AddressWithdraw
import LinkWork.BroadcastCalls
import LinkWork.Deadline
import LinkWork.Loops.DropOwedNa
import LinkWork.Loops.OwnPlacement
import LinkWork.Loops.ShiftTable

/-! # Router `Places` link counted work bounds for port setup and address updates

Proves constant counted work bounds for `nd::Nd::new`, `Link::new`,
`Link::address4`, `discovery::Link::request`, `Link::call` (address operations),
and `Link::set_ipv4_broadcasts` on router `Places` arenas. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

noncomputable def placesNdNewCost : Nat :=
  1 + (fictionet_core.Counted.entropy.NdSource.into_stream.cost +
    fictionet_layer_link.Counted.nd.sample_from.cost + 1 +
    fictionet_core.Counted.entropy.DadSource.into_stream.cost + 10 + 10 + 4 + 10)

theorem places_nd_new_work (source : fictionet_core.entropy.NdSource)
    (dad : fictionet_core.entropy.DadSource) (own : Std.Array nd.Own 8#usize)
    (cache : Std.Array nd.Neighbour6 8#usize) (routers : Std.Array nd.Router6 2#usize)
    (dests : Std.Array nd.Dest6 8#usize) (mtu : U32) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.new Effect.Places.placesMem source dad
      own cache routers dests mtu) placesNdNewCost := by
  unfold fictionet_layer_link.Counted.nd.Nd.new placesNdNewCost
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_core.Counted.entropy.NdSource.into_stream.bounded source)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.sample_from.bounded _ nd.REACHABLE_TIME_MS)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  refine Bounded.bind_sub (K₁ := 0)
    (Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _))
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_core.Counted.entropy.DadSource.into_stream.bounded dad)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun p h => ?_) (by omega)
  rcases p with ⟨s1, back1⟩; dsimp only
  change Array.Insts.CoreConvertAsMutSlice.as_mut own = ok (s1, back1) at h
  rw [LinkLayerState.array_as_mut_eq] at h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  refine Bounded.bind_sub ((Bounded.fill nd.Own.Insts.CoreCloneClone _ _).mono (K' := 9)
    (by simp only [Slice.length, Array.val_to_slice, own.property]; scalar_tac))
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun p h => ?_) (by omega)
  rcases p with ⟨s3, back3⟩; dsimp only
  change Array.Insts.CoreConvertAsMutSlice.as_mut cache = ok (s3, back3) at h
  rw [LinkLayerState.array_as_mut_eq] at h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  refine Bounded.bind_sub ((Bounded.fill nd.Neighbour6.Insts.CoreCloneClone _ _).mono (K' := 9)
    (by simp only [Slice.length, Array.val_to_slice, cache.property]; scalar_tac))
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun p h => ?_) (by omega)
  rcases p with ⟨s5, back5⟩; dsimp only
  change Array.Insts.CoreConvertAsMutSlice.as_mut routers = ok (s5, back5) at h
  rw [LinkLayerState.array_as_mut_eq] at h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  refine Bounded.bind_sub ((Bounded.fill nd.Router6.Insts.CoreCloneClone _ _).mono (K' := 3)
    (by simp only [Slice.length, Array.val_to_slice, routers.property]; scalar_tac))
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun p h => ?_) (by omega)
  rcases p with ⟨s7, back7⟩; dsimp only
  change Array.Insts.CoreConvertAsMutSlice.as_mut dests = ok (s7, back7) at h
  rw [LinkLayerState.array_as_mut_eq] at h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  refine (Bounded.bind (K₁ := 9) (K₂ := 0)
    ((Bounded.fill nd.Dest6.Insts.CoreCloneClone _ _).mono (K' := 9)
      (by simp only [Slice.length, Array.val_to_slice, dests.property]; scalar_tac))
    fun _ => Bounded.pure _).mono ?_
  omega

noncomputable def placesLinkNewCost : Nat :=
  1 + (fictionet_layer_link.Counted.memory.layout.cost +
    fictionet_layer_link.Counted.memory.Arenas.fit.cost +
    fictionet_layer_link.Counted.MAX_DEVICE_MTU.cost +
    fictionet_layer_link.Counted.station_allowed.cost +
    placesNdNewCost + 10 + 34)

theorem places_link_new_work (cfg : memory.Config) (arenas : Effect.Interface.PlacesArenas)
    (med : Medium) (addr : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) :
    Bounded (fictionet_layer_link.Counted.Link.new Effect.Places.placesMem cfg arenas med addr
      sources mtu) placesLinkNewCost := by
  unfold fictionet_layer_link.Counted.Link.new placesLinkNewCost
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.memory.layout.bounded cfg)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.memory.Arenas.fit.bounded
    Effect.Places.placesMem arenas _) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub fictionet_layer_link.Counted.MAX_DEVICE_MTU.bounded
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (fictionet_layer_link.Counted.station_allowed.bounded med addr)
      (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine Bounded.bind_sub (places_nd_new_work sources.nd sources.dad arenas.own
        arenas.neighbours6 arenas.routers6 arenas.destinations6 mtu) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_storage_sub (fun p h => ?_) (by omega)
      rcases p with ⟨s, back⟩; dsimp only
      change Array.Insts.CoreConvertAsMutSlice.as_mut arenas.neighbours = ok (s, back) at h
      rw [LinkLayerState.array_as_mut_eq] at h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      refine Bounded.bind_sub ((Bounded.fill Neighbour.Insts.CoreCloneClone _ _).mono (K' := 9)
        (by simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property]; scalar_tac))
        (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_storage_sub (fun p h => ?_) (by omega)
      rcases p with ⟨s2, back2⟩; dsimp only
      change Array.Insts.CoreConvertAsMutSlice.as_mut arenas.owed_up = ok (s2, back2) at h
      rw [LinkLayerState.array_as_mut_eq] at h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      refine (Bounded.bind (K₁ := 33) (K₂ := 0)
        ((Bounded.fill OwedUp.Insts.CoreCloneClone _ _).mono (K' := 33)
          (by simp only [Slice.length, Array.val_to_slice, arenas.owed_up.property]; scalar_tac))
        fun _ => Bounded.pure _).mono ?_
      omega
    · exact Bounded.pure_le _ _

private theorem places_rearm_arp_work_cur (s : PLink) :
    Bounded (fictionet_layer_link.Counted.Link.rearm_arp Effect.Places.placesMem s)
      (fictionet_layer_link.Counted.Link.rearmWork 8) := by
  apply fictionet_layer_link.Counted.Link.rearm_arp.work (N := 8)
  intro count run
  rw [Effect.Interface.places_neighbours_len_eq] at run
  obtain rfl := Library.ok_inj run; decide

private theorem places_place4_work_cur (s : PLink) (addr : U32) :
    Bounded (fictionet_layer_link.Counted.Link.place4 Effect.Places.placesMem s addr) 6 := by
  unfold fictionet_layer_link.Counted.Link.place4
  apply (Bounded.bind_tick (K := 5))
  apply (Bounded.bind_storage (K := 4))
  intro rows run
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.addresses = ok rows at run
  rw [LinkLayerState.array_as_ref_eq] at run; obtain rfl := Library.ok_inj run
  apply (fictionet_layer_link.Counted.Link.place4_loop_storage_rounds_le s.addresses_len addr
    s.addresses.to_slice 0#usize).mono
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, s.addresses.property]; decide

noncomputable def placesAddr4Cost : Nat :=
  fictionet_layer_link.Counted.Link.withdraw4Work 8

private theorem places_address4_work_cur (s : PLink)
    (req : fictionet_interface_packets.Address4Request) (held : s.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.Link.address4 Effect.Places.placesMem s req)
      placesAddr4Cost := by
  cases req with
  | Install address =>
    let D := fictionet_layer_link.Counted.Link.rearmWork 8
    have hle : 1 + (6 + (1 + D)) ≤ placesAddr4Cost := by
      unfold placesAddr4Cost fictionet_layer_link.Counted.Link.withdraw4Work; dsimp only [D]; omega
    refine Bounded.mono ?_ hle
    unfold fictionet_layer_link.Counted.Link.address4
    apply Bounded.bind_tick
    apply (Bounded.bind (K₂ := 1 + D) (places_place4_work_cur s address))
    intro at_
    apply Bounded.bind_storage
    rintro ⟨places, back⟩ read
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.addresses = ok (places, back) at read
    rw [LinkLayerState.array_as_mut_eq] at read
    obtain rfl := (Library.ok_pair_inj read).1
    dsimp only
    bound_ite
    · refine Bounded.mono ?_ (show 5 ≤ D by
        dsimp only [D]; unfold fictionet_layer_link.Counted.Link.rearmWork; omega)
      apply (Bounded.bind (K₂ := 0)
        (fictionet_layer_link.Counted.close_up_configured_work s.addresses at_ s.addresses_len))
      intro _; apply Bounded.bind_lift; intro _ _; apply Bounded.bind_lift; intro _ _
      exact Bounded.pure_le _ _
    · bound_ite
      · apply Bounded.bind_lift; intro pl _; apply Bounded.bind_lift; intro len _
        exact places_rearm_arp_work_cur { s with addresses := back pl, addresses_len := len }
      · exact Bounded.pure_le _ _
  | Withdraw address =>
    unfold placesAddr4Cost fictionet_layer_link.Counted.Link.withdraw4Work
      fictionet_layer_link.Counted.Link.address4
    apply Bounded.bind_tick
    unfold fictionet_layer_link.Counted.Link.withdraw4
    apply Bounded.bind_tick
    have hdrop : Bounded (fictionet_layer_link.Counted.Link.drop_owed_arp Effect.Places.placesMem
        s address) (2 + 8 * (9 + 3 * 8)) := by
      unfold fictionet_layer_link.Counted.Link.drop_owed_arp
      rw [show 2 + 8 * (9 + 3 * 8) = 1 + (1 + 8 * (9 + 3 * 8)) by omega]
      apply Bounded.bind_tick; apply Bounded.bind_storage; intro rows _
      exact Bounded.bind (K₂ := 0)
        ((fictionet_layer_link.Counted.Link.drop_owed_arp_loop_rounds_le Effect.Places.placesMem
          s address (Slice.len rows) 0#usize held).mono
          (Nat.mul_le_mul_right _ (by omega))) fun _ => Bounded.pure_le _ _
    apply Bounded.bind hdrop; intro left
    apply Bounded.bind (places_place4_work_cur left address); intro at_
    bound_ite
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_storage
      rintro ⟨places, back⟩ read
      change Array.Insts.CoreConvertAsMutSlice.as_mut left.addresses = ok (places, back) at read
      rw [LinkLayerState.array_as_mut_eq] at read
      obtain rfl := (Library.ok_pair_inj read).1
      dsimp only
      apply Bounded.bind
        (fictionet_layer_link.Counted.close_up_configured_work left.addresses at_ left.addresses_len)
      intro _; apply Bounded.bind_lift; intro len _; apply Bounded.bind_lift; intro pl _
      exact places_rearm_arp_work_cur { left with addresses := back pl, addresses_len := len }

private theorem places_owned_len_le (n : PNd) (rows : Slice nd.Own)
    (run : nd.Nd.owned Effect.Places.placesMem n = ok rows) :
    n.own_len.val ≤ 8 ∧ (Slice.len rows).val ≤ 8 := by
  unfold nd.Nd.owned at run
  change (do
    let s ← Array.Insts.CoreConvertAsRefSlice.as_ref n.own
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) s
      { «end» := n.own_len }) = ok rows at run
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at run
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at run
  split at run
  · rename_i hlen
    obtain rfl := Result.ok_injective run
    have h8 : n.own.to_slice.length = 8 := by
      simp [Slice.length, Array.val_to_slice, n.own.property]
    refine ⟨by omega, ?_⟩
    simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice_length,
      Array.val_to_slice, n.own.property]; scalar_tac
  · simp at run

private theorem places_own_place_work_cur (n : PNd) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.own_place Effect.Places.placesMem n addr) 12 := by
  have howned : Bounded (fictionet_layer_link.Counted.nd.Nd.owned Effect.Places.placesMem n) 2 := by
    unfold fictionet_layer_link.Counted.nd.Nd.owned; bound_done
  unfold fictionet_layer_link.Counted.nd.Nd.own_place
  apply (Bounded.bind_tick (K := 11))
  apply (Bounded.bind_dep (K₂ := 9) howned)
  intro s c run
  have hnat := (fictionet_layer_link.Counted.nd.Nd.owned.erase Effect.Places.placesMem n s).mpr ⟨c, run⟩
  have hlen := (places_owned_len_le n s hnat).2
  unfold fictionet_layer_link.Counted.nd.own_place_in
  apply (Bounded.bind_tick (K := 8))
  exact (fictionet_layer_link.Counted.nd.own_place_in_loop_rounds_le s addr 0#usize).mono
    (by scalar_tac)

noncomputable def placesDueCostCur : Nat :=
  1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + (8 + 2 +
    8 * (4 + 2 * fictionet_layer_link.Counted.nd.Nd.owned.cost + 2 * 8 +
      fictionet_layer_link.Counted.discovery.Link.ns_ready_at.cost +
      fictionet_layer_link.Counted.discovery.active_at.cost) + 2))

private theorem places_next_due_work_cur (s : PLink) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.next_due Effect.Places.placesMem s)
      placesDueCostCur := by
  unfold placesDueCostCur
  apply fictionet_layer_link.Counted.discovery.Link.next_due.work (O := 8) (N := 8) (R := 2)
  · intro rows run; exact (places_owned_len_le s.nd rows run).2
  · intro cache read
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok cache at read
    rw [LinkLayerState.array_as_ref_eq] at read; obtain rfl := Library.ok_inj read
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
  · intro routers read
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok routers at read
    rw [LinkLayerState.array_as_ref_eq] at read; obtain rfl := Library.ok_inj read
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.routers.property]; scalar_tac

private theorem places_withdraw_own_work_cur (s : PLink) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.withdraw_own Effect.Places.placesMem s addr)
      (1 + (12 + (24 + (1 + placesDueCostCur)))) := by
  unfold fictionet_layer_link.Counted.discovery.Link.withdraw_own
  apply Bounded.bind_tick
  apply Bounded.bind_dep (places_own_place_work_cur s.nd addr)
  intro at_ c run
  have hnat := (fictionet_layer_link.Counted.nd.Nd.own_place.erase Effect.Places.placesMem s.nd addr at_).mpr ⟨c, run⟩
  have hown : s.nd.own_len.val ≤ 8 := by
    unfold nd.Nd.own_place at hnat
    obtain ⟨rows, hrows, _⟩ := Library.bind_ok_inv hnat
    exact (places_owned_len_le s.nd rows hrows).1
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind ((fictionet_layer_link.Counted.discovery.Link.withdraw_own_loop_rounds_le
      Effect.Places.placesMem s.nd.own s.nd.own_len at_).mono (by omega))
    intro _; apply Bounded.bind_lift; intro _ _; apply Bounded.bind_storage; rintro ⟨_, _⟩ _
    apply Bounded.bind_lift; intro _ _; apply Bounded.bind_lift; intro _ _
    exact Bounded.bind (K₂ := 0) (places_next_due_work_cur _) fun _ => Bounded.pure _

noncomputable def placesDropNaCost : Nat := 2 + 8 * (9 + 3 * 8)

private theorem places_drop_na_work_cur (s : PLink) (addr : U128) (held : s.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.drop_owed_na Effect.Places.placesMem s addr)
      placesDropNaCost := by
  unfold fictionet_layer_link.Counted.discovery.Link.drop_owed_na placesDropNaCost
  rw [show 2 + 8 * (9 + 3 * 8) = 1 + (1 + 8 * (9 + 3 * 8)) by omega]
  apply Bounded.bind_tick; apply Bounded.bind_storage; intro rows _
  exact Bounded.bind (K₂ := 0)
    ((fictionet_layer_link.Counted.discovery.Link.drop_owed_na_loop_rounds_le
      Effect.Places.placesMem s addr (Slice.len rows) 0#usize held).mono
      (Nat.mul_le_mul_right _ (by omega))) fun _ => Bounded.pure_le _ _

noncomputable def placesReq6Cost : Nat :=
  1 + (1 + (fictionet_layer_link.Counted.Link.ipv6_disabled.cost +
    (fictionet_layer_link.Counted.nd.is_multicast.cost + (12 + (1 +
      (placesDropNaCost + ((1 + (12 + (24 + (1 + placesDueCostCur)))) +
        (fictionet_layer_link.Counted.nd.Nd.own_capacity.cost +
          (fictionet_layer_link.Counted.nd.Nd.draw.cost +
            fictionet_layer_link.Counted.discovery.active_at.cost +
            fictionet_layer_link.Counted.Link.schedule.cost +
            fictionet_layer_link.Counted.discovery.Link.new_own.cost + 1 + 5)))))))))

private theorem places_request_work_cur (s : PLink) (now : U64)
    (req : fictionet_interface_packets.AddressRequest) (held : s.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.request Effect.Places.placesMem s now req)
      placesReq6Cost := by
  have howe : ∀ (l : PLink) item,
      Bounded (fictionet_layer_link.Counted.Link.owe_up Effect.Places.placesMem l item) 5 := fun l item => by
    have hcap : Bounded (fictionet_layer_link.Counted.Link.up_capacity Effect.Places.placesMem l) 2 := by
      unfold fictionet_layer_link.Counted.Link.up_capacity; bound_done
    have hqu : Bounded (fictionet_layer_link.Counted.Link.queue_up Effect.Places.placesMem l item
        l.upward_notices) 4 := by
      unfold fictionet_layer_link.Counted.Link.queue_up; bound_done
    unfold fictionet_layer_link.Counted.Link.owe_up; bound_done
  unfold fictionet_layer_link.Counted.discovery.Link.request placesReq6Cost
  apply Bounded.bind_tick
  cases req with
  | Install address anycast _ _ =>
    dsimp only
    bound_ite
    · exact Bounded.pure_le _ _
    · unfold fictionet_layer_link.Counted.discovery.Link.install
      apply Bounded.bind_tick
      apply Bounded.bind (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded
        Effect.Places.placesMem s)
      intro _; apply Bounded.bind (fictionet_layer_link.Counted.nd.is_multicast.bounded address)
      intro _
      bound_ite
      · exact Bounded.pure_le _ _
      · apply Bounded.bind (places_own_place_work_cur s.nd address); intro _
        apply Bounded.bind (K₁ := 1)
        · bound_ite
          · change Bounded _ (1 + 0); apply Bounded.bind_storage; intro _ _; bound_done_split
          · exact Bounded.pure_le _ _
        intro _
        apply Bounded.bind (Bounded.ite_same (fun _ => Bounded.pure_le s _)
          (fun _ => places_drop_na_work_cur s address held))
        intro next
        apply Bounded.bind (places_withdraw_own_work_cur next address); intro updated
        apply Bounded.bind (fictionet_layer_link.Counted.nd.Nd.own_capacity.bounded
          Effect.Places.placesMem updated.nd)
        intro _; bound_done_split
  | Withdraw address =>
    unfold fictionet_layer_link.Counted.discovery.Link.withdraw
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (places_drop_na_work_cur s address held) (fun next _ _ => ?_) (by omega)
    exact (places_withdraw_own_work_cur next address).mono (by omega)

noncomputable def placesCallAddressCost : Nat :=
  1 + (fictionet_layer_link.Counted.Link.advance.cost + max placesAddr4Cost placesReq6Cost)

theorem places_call_address_work_cur (s : PLink) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (held : s.owed_len.val ≤ 8)
    (haddr : (∃ r, call = .Address4 r) ∨ (∃ r, call = .Address r)) :
    Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem s now call)
      placesCallAddressCost := by
  unfold fictionet_layer_link.Counted.Link.call placesCallAddressCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_link.Counted.Link.advance.bounded
    Effect.Places.placesMem s now)
  intro next c run
  have hnat := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem
    s now next).mpr ⟨c, run⟩
  rw [LinkEffect.advance_eq] at hnat
  obtain rfl := Library.ok_inj hnat
  rcases haddr with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · dsimp only
    refine (Bounded.bind (K₂ := 0)
      (places_address4_work_cur (LinkEffect.advancedLink s now) r held)
      fun _ => Bounded.pure _).mono ?_
    omega
  · dsimp only
    refine (Bounded.bind (K₂ := 0)
      (places_request_work_cur (LinkEffect.advancedLink s now) _ r held)
      fun _ => Bounded.pure _).mono ?_
    omega

noncomputable def placesSetBroadcastsCost : Nat :=
  1 + (1 + (4 + (8 * (12 + fictionet_layer_link.Counted.spaced.cost +
    fictionet_layer_link.Counted.emptied.cost + 2 * 4) + ((2 + 8) +
    fictionet_layer_link.Counted.Link.rearmWork 8))))

theorem places_set_ipv4_broadcasts_work (s : PLink) (bcasts : Slice U32)
    (hb : bcasts.length ≤ 4) (hused : s.neighbours_used.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts Effect.Places.placesMem s bcasts)
      placesSetBroadcastsCost := by
  apply fictionet_layer_link.Counted.Link.set_ipv4_broadcasts.work (B := 4) (N := 8)
  · simpa [Slice.len_val] using hb
  · exact hused
  · intro s' count h
    rw [Effect.Interface.places_neighbours_len_eq] at h
    obtain rfl := Library.ok_inj h; decide

end RouterProofs.Top

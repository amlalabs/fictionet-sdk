import RouterProofs.Effect.Interface.PlacesPull
import RouterProofs.Work.Interface.SourceAndNeighbor
import FictionetLayerLinkCounted.Link_call
import FictionetLayerLinkCounted.Link_pull_owed
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple_pull
import FictionetLayerLinkCounted.Link_address4
import FictionetLayerLinkCounted.Link_fail_due_arp_loop
import FictionetLayerLinkCounted.Link_up_capacity
import FictionetLayerLinkCounted.Link_queue_up
import FictionetLayerLinkCounted.Link_owe_up
import FictionetLayerLinkCounted.discovery_Link_report
import FictionetLayerLinkCounted.discovery_Link_withdraw_own_loop
import FictionetLayerLinkCounted.discovery_Link_install
import FictionetLayerLinkCounted.discovery_Link_new_own
import FictionetLayerLinkCounted.discovery_Link_request
import FictionetLayerLinkCounted.discovery_Link_confirm6
import FictionetLayerLinkCounted.discovery_Link_parameters
import FictionetLayerLinkCounted.discovery_Link_owe_parameters
import FictionetLayerLinkCounted.nd_Nd_default_router
import FictionetLayerLinkCounted.nd_Nd_reachable_router_loop
import LinkWork.AddressCalls
import LinkWork.AddressWithdraw
import LinkWork.Deadline
import LinkWork.RouterSearch
import LinkWork.Loops.OwnPlacement
import LinkWork.Loops.ShiftTable
import LinkWork.Loops.DropOwedNa
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Counted work bounds for `Link::call` and `Link::pull` on `RouterLink`

Adapts the `LinkWork` `ConfiguredCall` / `AddressCalls` / `AddressSixCalls` /
`AddressSixInstall` / `ArpMaintenance` bounds to `RouterLink`
(`Own = [nd::Own; 8]`, `Neighbours = 8`, `Routers = 2`, `Addresses = 4`,
`Owed = 8`, `OwedUp = 32`). -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Link state parameterized by `RouterLink`. -/
abbrev PlacesLinkWork :=
  Link memory.RouterLink (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- ND state parameterized by `RouterLink`. -/
abbrev PlacesNdWork :=
  nd.Nd memory.RouterLink (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

theorem places_up_capacity_work (self : PlacesLinkWork) :
    Bounded (fictionet_layer_link.Counted.Link.up_capacity Effect.Places.placesMem self) 2 := by
  unfold fictionet_layer_link.Counted.Link.up_capacity
  bound_done

theorem places_queue_up_work (self : PlacesLinkWork) (item : OwedUp) (limit : Usize) :
    Bounded (fictionet_layer_link.Counted.Link.queue_up Effect.Places.placesMem self item limit) 5 := by
  unfold fictionet_layer_link.Counted.Link.queue_up
  have cap := places_up_capacity_work self
  bound_done

theorem places_owe_up_work (self : PlacesLinkWork) (item : OwedUp) :
    Bounded (fictionet_layer_link.Counted.Link.owe_up Effect.Places.placesMem self item) 6 := by
  unfold fictionet_layer_link.Counted.Link.owe_up
  have queue := places_queue_up_work self item self.upward_notices
  bound_done

theorem places_place4_work (self : PlacesLinkWork) (address : U32) :
    Bounded (fictionet_layer_link.Counted.Link.place4 Effect.Places.placesMem self address) 6 := by
  unfold fictionet_layer_link.Counted.Link.place4
  apply (Bounded.bind_tick (K := 5))
  apply (Bounded.bind_storage (K := 4))
  intro rows run
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.addresses = ok rows at run
  rw [LinkLayerState.array_as_ref_eq] at run
  have eq := Library.ok_inj run
  subst rows
  apply (fictionet_layer_link.Counted.Link.place4_loop_storage_rounds_le self.addresses_len address
    self.addresses.to_slice 0#usize).mono
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.addresses.property]
  decide

theorem places_next_arp_work (self : PlacesLinkWork) :
    Bounded (fictionet_layer_link.Counted.Link.next_arp Effect.Places.placesMem self)
      (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        8 * (2 + fictionet_layer_link.Counted.pending.cost +
          fictionet_layer_link.Counted.Link.ready_at.cost))) := by
  apply fictionet_layer_link.Counted.Link.next_arp.work (N := 8)
  intro count run
  rw [Effect.Interface.places_neighbours_len_eq] at run
  have eq := Library.ok_inj run
  subst count
  decide

theorem places_rearm_arp_work (self : PlacesLinkWork) :
    Bounded (fictionet_layer_link.Counted.Link.rearm_arp Effect.Places.placesMem self)
      (fictionet_layer_link.Counted.Link.rearmWork 8) := by
  apply fictionet_layer_link.Counted.Link.rearm_arp.work (N := 8)
  intro count run
  rw [Effect.Interface.places_neighbours_len_eq] at run
  have eq := Library.ok_inj run
  subst count
  decide

private noncomputable def placesIpv4Work (N : Nat) : Nat :=
  fictionet_layer_link.Counted.Link.withdraw4Work N 8

theorem places_install4_work (self : PlacesLinkWork) (address : U32) :
    Bounded (fictionet_layer_link.Counted.Link.address4 Effect.Places.placesMem self
      (.Install address))
      (8 + fictionet_layer_link.Counted.Link.rearmWork 8) := by
  let D := fictionet_layer_link.Counted.Link.rearmWork 8
  change Bounded (fictionet_layer_link.Counted.Link.address4 Effect.Places.placesMem self
    (.Install address)) (1 + (6 + (1 + D)))
  unfold fictionet_layer_link.Counted.Link.address4
  apply Bounded.bind_tick
  apply (Bounded.bind (K₂ := 1 + D) (places_place4_work self address))
  intro at_
  apply Bounded.bind_storage
  rintro ⟨places, back⟩ read
  change Array.Insts.CoreConvertAsMutSlice.as_mut self.addresses = ok (places, back) at read
  rw [LinkLayerState.array_as_mut_eq] at read
  obtain rfl := (Library.ok_pair_inj read).1
  dsimp only
  bound_ite
  · refine Bounded.mono ?_ (show 5 ≤ D by
      dsimp only [D]; unfold fictionet_layer_link.Counted.Link.rearmWork; omega)
    apply (Bounded.bind (K₂ := 0)
      (fictionet_layer_link.Counted.close_up_configured_work self.addresses at_ self.addresses_len))
    intro _; apply Bounded.bind_lift; intro _ _; apply Bounded.bind_lift; intro _ _
    exact Bounded.pure_le _ _
  · bound_ite
    · apply Bounded.bind_lift
      intro places' _
      apply Bounded.bind_lift
      intro len _
      exact places_rearm_arp_work
        { self with addresses := back places', addresses_len := len }
    · exact Bounded.pure_le _ _

theorem places_withdraw4_work (self : PlacesLinkWork) (address : U32) (N : Nat)
    (held : self.owed_len.val ≤ N) :
    Bounded (fictionet_layer_link.Counted.Link.address4 Effect.Places.placesMem self
      (.Withdraw address)) (placesIpv4Work N) := by
  unfold placesIpv4Work fictionet_layer_link.Counted.Link.withdraw4Work
    fictionet_layer_link.Counted.Link.address4
  apply Bounded.bind_tick
  unfold fictionet_layer_link.Counted.Link.withdraw4
  apply Bounded.bind_tick
  have hdrop : Bounded (fictionet_layer_link.Counted.Link.drop_owed_arp Effect.Places.placesMem
      self address) (2 + N * (9 + 3 * N)) := by
    unfold fictionet_layer_link.Counted.Link.drop_owed_arp
    rw [show 2 + N * (9 + 3 * N) = 1 + (1 + N * (9 + 3 * N)) by omega]
    apply Bounded.bind_tick; apply Bounded.bind_storage; intro rows _
    exact Bounded.bind (K₂ := 0)
      ((fictionet_layer_link.Counted.Link.drop_owed_arp_loop_rounds_le Effect.Places.placesMem
        self address (Slice.len rows) 0#usize held).mono
        (Nat.mul_le_mul_right _ (by omega))) fun _ => Bounded.pure_le _ _
  apply Bounded.bind hdrop
  intro left
  apply Bounded.bind (places_place4_work left address)
  intro at_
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
    intro _
    apply Bounded.bind_lift
    intro len _
    apply Bounded.bind_lift
    intro places' _
    exact places_rearm_arp_work
      { left with addresses := back places', addresses_len := len }

theorem places_address4_work (self : PlacesLinkWork)
    (request : fictionet_interface_packets.Address4Request) (N : Nat)
    (held : self.owed_len.val ≤ N) :
    Bounded (fictionet_layer_link.Counted.Link.address4 Effect.Places.placesMem self request)
      (placesIpv4Work N) := by
  cases request with
  | Install address =>
    apply (places_install4_work self address).mono
    unfold placesIpv4Work fictionet_layer_link.Counted.Link.withdraw4Work
    omega
  | Withdraw address => exact places_withdraw4_work self address N held

theorem places_owned_success_bounds (self : PlacesNdWork) :
    ∀ rows, fictionet_layer_link.nd.Nd.owned Effect.Places.placesMem self = ok rows →
      self.own_len.val ≤ 8 ∧ (Slice.len rows).val ≤ 8 := by
  intro rows run
  unfold fictionet_layer_link.nd.Nd.owned at run
  change (do
    let s ← Array.Insts.CoreConvertAsRefSlice.as_ref self.own
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) s
      { «end» := self.own_len }) = ok rows at run
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at run
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at run
  split at run
  · rename_i hlen
    have heq := Result.ok_injective run
    subst heq
    have h8 : self.own.to_slice.length = 8 := by
      simp [Slice.length, Array.val_to_slice, self.own.property]
    refine ⟨by omega, ?_⟩
    simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
      self.own.property]
    scalar_tac
  · simp at run

theorem places_own_place_work (self : PlacesNdWork) (address : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.own_place Effect.Places.placesMem self address) 12 := by
  have ownedCost : Bounded (fictionet_layer_link.Counted.nd.Nd.owned Effect.Places.placesMem self) 2 := by
    unfold fictionet_layer_link.Counted.nd.Nd.owned
    bound_done
  unfold fictionet_layer_link.Counted.nd.Nd.own_place
  apply (Bounded.bind_tick (K := 11))
  apply (Bounded.bind_dep (K₂ := 9) ownedCost)
  intro s c run
  have native := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_link.Counted.nd.Nd.owned.down Effect.Places.placesMem self)) (s, c) run
  have hlen := (places_owned_success_bounds self s native).2
  unfold fictionet_layer_link.Counted.nd.own_place_in
  apply (Bounded.bind_tick (K := 8))
  apply (fictionet_layer_link.Counted.nd.own_place_in_loop_rounds_le s address 0#usize).mono
  scalar_tac

theorem places_own_place_success_len_le (self : PlacesNdWork) (address : U128) (at_ : Usize)
    (run : fictionet_layer_link.nd.Nd.own_place Effect.Places.placesMem self address = ok at_) :
    self.own_len.val ≤ 8 := by
  unfold fictionet_layer_link.nd.Nd.own_place at run
  obtain ⟨rows, read, _⟩ := Library.bind_ok_inv run
  exact (places_owned_success_bounds self rows read).1

theorem places_report_work (link : PlacesLinkWork) (address : U128) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.report Effect.Places.placesMem link address)
      14 := by
  have placeCost := places_own_place_work link.nd address
  unfold fictionet_layer_link.Counted.discovery.Link.report
  bound_done

noncomputable def placesDueCost : Nat :=
  1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + (8 + 2 +
    8 * (5 + 2 * fictionet_layer_link.Counted.nd.Nd.owned.cost + 2 * 8 +
      fictionet_layer_link.Counted.discovery.unsendable_wait.cost +
      fictionet_layer_link.Counted.discovery.unsendable_base.cost +
      fictionet_layer_link.Counted.discovery.Link.ns_ready_at.cost +
      fictionet_layer_link.Counted.discovery.active_at.cost) + 2))

theorem places_next_due_work (self : PlacesLinkWork) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.next_due Effect.Places.placesMem self)
      placesDueCost := by
  unfold placesDueCost
  apply fictionet_layer_link.Counted.discovery.Link.next_due.work (O := 8) (N := 8) (R := 2)
  · intro rows run
    exact (places_owned_success_bounds self.nd rows run).2
  · intro cache read
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.nd.cache = ok cache at read
    rw [LinkLayerState.array_as_ref_eq] at read
    have e := Library.ok_inj read
    subst cache
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.cache.property]
    scalar_tac
  · intro routers read
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.nd.routers = ok routers at read
    rw [LinkLayerState.array_as_ref_eq] at read
    have e := Library.ok_inj read
    subst routers
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.routers.property]
    scalar_tac

theorem places_withdraw_own_work (self : PlacesLinkWork) (address : U128) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.withdraw_own Effect.Places.placesMem self address)
      (1 + (12 + (24 + (1 + placesDueCost)))) := by
  unfold fictionet_layer_link.Counted.discovery.Link.withdraw_own
  apply Bounded.bind_tick
  apply Bounded.bind_dep (places_own_place_work self.nd address)
  intro at_ c run
  have native := (fictionet_layer_link.Counted.nd.Nd.own_place.erase Effect.Places.placesMem
    self.nd address at_).mpr ⟨c, run⟩
  have length := places_own_place_success_len_le self.nd address at_ native
  bound_ite
  · exact Bounded.pure_le _ _
  · have shiftCost : Bounded
        (fictionet_layer_link.Counted.discovery.Link.withdraw_own_loop Effect.Places.placesMem
          self.nd.own self.nd.own_len at_) 24 := by
      apply (fictionet_layer_link.Counted.discovery.Link.withdraw_own_loop_rounds_le
        Effect.Places.placesMem self.nd.own self.nd.own_len at_).mono
      omega
    apply Bounded.bind shiftCost
    intro own
    apply Bounded.bind_lift
    intro len _
    apply Bounded.bind_storage
    intro pair _
    rcases pair with ⟨rows, back⟩
    apply Bounded.bind_lift
    intro out _
    apply Bounded.bind_lift
    intro generation _
    apply Bounded.bind (K₂ := 0) (places_next_due_work _)
    intro due
    exact Bounded.pure _

theorem places_drop_owed_na_work (self : PlacesLinkWork) (address : U128)
    (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.drop_owed_na Effect.Places.placesMem self address)
      (2 + N * (9 + 3 * N)) := by
  unfold fictionet_layer_link.Counted.discovery.Link.drop_owed_na
  rw [show 2 + N * (9 + 3 * N) = 1 + (1 + N * (9 + 3 * N)) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows _
  have loop := (fictionet_layer_link.Counted.discovery.Link.drop_owed_na_loop_rounds_le
    Effect.Places.placesMem self address (Slice.len rows) 0#usize held).mono
    (show (self.owed_len.val - (0#usize).val) * (9 + 3 * N) ≤ N * (9 + 3 * N) by
      exact Nat.mul_le_mul_right _ (by omega))
  apply Bounded.bind (K₂ := 0) loop
  intro result
  exact Bounded.pure_le _ _

noncomputable def placesWithdraw6Cost (N : Nat) : Nat :=
  1 + ((2 + N * (9 + 3 * N)) + (1 + (12 + (24 + (1 + placesDueCost)))))

theorem places_withdraw6_work (self : PlacesLinkWork) (address : U128)
    (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.withdraw Effect.Places.placesMem self address)
      (placesWithdraw6Cost N) := by
  unfold placesWithdraw6Cost fictionet_layer_link.Counted.discovery.Link.withdraw
  apply Bounded.bind_tick
  apply Bounded.bind (places_drop_owed_na_work self address N held)
  intro next
  exact places_withdraw_own_work next address

private noncomputable def placesInstallTail : Nat :=
  fictionet_layer_link.Counted.nd.Nd.draw.cost +
    fictionet_layer_link.Counted.discovery.active_at.cost +
    fictionet_layer_link.Counted.Link.schedule.cost +
    fictionet_layer_link.Counted.discovery.Link.new_own.cost + 1 + 6

noncomputable def placesInstall6Cost (N : Nat) : Nat :=
  1 + (fictionet_layer_link.Counted.Link.ipv6_disabled.cost +
    (fictionet_layer_link.Counted.nd.is_multicast.cost + (12 + (1 +
      ((2 + N * (9 + 3 * N)) + ((1 + (12 + (24 + (1 + placesDueCost)))) +
        (fictionet_layer_link.Counted.nd.Nd.own_capacity.cost + placesInstallTail)))))))

theorem places_install6_work (self : PlacesLinkWork) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.install Effect.Places.placesMem
      self now address anycast) (placesInstall6Cost N) := by
  unfold placesInstall6Cost fictionet_layer_link.Counted.discovery.Link.install
  apply Bounded.bind_tick
  apply Bounded.bind (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self)
  intro disabled
  apply Bounded.bind (fictionet_layer_link.Counted.nd.is_multicast.bounded address)
  intro group
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind (places_own_place_work self.nd address)
    intro prev
    apply Bounded.bind (K₁ := 1)
    · bound_ite
      · change Bounded _ (1 + 0)
        apply Bounded.bind_storage
        intro rows _
        bound_done_split
      · exact Bounded.pure_le _ _
    intro keep
    apply Bounded.bind (Bounded.ite_same (fun _ => Bounded.pure_le self _)
      (fun _ => places_drop_owed_na_work self address N held))
    intro next
    apply Bounded.bind (places_withdraw_own_work next address)
    intro updated
    apply Bounded.bind (fictionet_layer_link.Counted.nd.Nd.own_capacity.bounded
      Effect.Places.placesMem updated.nd)
    intro capacity
    have owe := places_owe_up_work
    unfold placesInstallTail
    bound_done_split

theorem places_request_work (self : PlacesLinkWork) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) (N : Nat)
    (held : self.owed_len.val ≤ N) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.request Effect.Places.placesMem
      self now request) (1 + max (placesInstall6Cost N) (placesWithdraw6Cost N)) := by
  unfold fictionet_layer_link.Counted.discovery.Link.request
  apply Bounded.bind_tick
  cases request with
  | Install address anycast preferred valid =>
    dsimp only
    bound_ite
    · exact Bounded.pure_le _ _
    · exact (places_install6_work self now address anycast N held).mono (Nat.le_max_left _ _)
  | Withdraw address =>
    exact (places_withdraw6_work self address N held).mono (Nat.le_max_right _ _)

theorem places_routers_len_work (self : PlacesNdWork) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.routers_len Effect.Places.placesMem self) 2 := by
  unfold fictionet_layer_link.Counted.nd.Nd.routers_len
  bound_done

theorem places_reachable_router_loop_work (self : PlacesNdWork) (limit at_ : Usize) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.reachable_router_loop Effect.Places.placesMem
      self limit at_) ((limit.val - at_.val) * 15) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.nd.Nd.reachable_router_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (fictionet_layer_link.Counted.nd.Nd.reachable_router_loop
          Effect.Places.placesMem self limit nxt) ((limit.val - nxt.val) * 15) :=
        ih _ (by scalar_tac) nxt rfl
      have hres := nd_resolved_places_work self
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      bound_done
    · bound_done

theorem places_reachable_router_work (self : PlacesNdWork) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.reachable_router Effect.Places.placesMem self) 33 := by
  unfold fictionet_layer_link.Counted.nd.Nd.reachable_router
  change Bounded _ (1 + (2 + 30))
  apply Bounded.bind_tick
  apply Bounded.bind_dep (places_routers_len_work self)
  intro count c run
  have native := (fictionet_layer_link.Counted.nd.Nd.routers_len.erase Effect.Places.placesMem
    self count).mpr ⟨c, run⟩
  rw [Effect.Interface.places_routers_len_eq] at native
  have e := Library.ok_inj native
  subst count
  have work := places_reachable_router_loop_work self 2#usize 0#usize
  have numeric : ((2#usize).val - (0#usize).val) * 15 = 30 := by scalar_tac
  rw [numeric] at work
  exact work

theorem places_any_router_work (self : PlacesNdWork) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.any_router Effect.Places.placesMem self) 4 := by
  unfold fictionet_layer_link.Counted.nd.Nd.any_router
  change Bounded _ (1 + (1 + 2))
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows read
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.routers = ok rows at read
  rw [LinkLayerState.array_as_ref_eq] at read
  have eq := Library.ok_inj read
  subst rows
  have loop := fictionet_layer_link.Counted.nd.Nd.any_router_loop_rounds_le self.router_next
    self.routers.to_slice (Slice.len self.routers.to_slice) 0#usize
  have numeric : (Slice.len self.routers.to_slice).val - (0#usize).val = 2 := by
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.routers.property]
    scalar_tac
  rw [numeric] at loop
  exact loop

theorem places_default_router_work (self : PlacesNdWork) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.default_router Effect.Places.placesMem self) 38 := by
  unfold fictionet_layer_link.Counted.nd.Nd.default_router
  change Bounded _ (1 + (33 + 4))
  apply Bounded.bind_tick
  apply Bounded.bind (places_reachable_router_work self)
  intro address
  bound_ite
  · exact Bounded.pure_le _ _
  · exact places_any_router_work self

theorem places_parameters_work (self : PlacesLinkWork) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.parameters Effect.Places.placesMem self) 39 := by
  unfold fictionet_layer_link.Counted.discovery.Link.parameters
  have router := places_default_router_work self.nd
  bound_done

theorem places_owe_parameters_work (self : PlacesLinkWork) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.owe_parameters Effect.Places.placesMem self) 46 := by
  unfold fictionet_layer_link.Counted.discovery.Link.owe_parameters
  have params := places_parameters_work self
  have queue := places_owe_up_work self
  bound_done

theorem places_confirm6_work (self : PlacesLinkWork) (now : U64)
    (confirm : fictionet_interface_packets.Confirm) (A : Nat)
    (applyCost : ∀ l address after actions, Bounded
      (fictionet_layer_link.Counted.discovery.Link.apply6 Effect.Places.placesMem
        l now address after actions discovery.Confirmed.Yes) A) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.confirm6 Effect.Places.placesMem
      self now confirm)
      (1 + (fictionet_layer_link.Counted.Link.ipv6_disabled.cost +
        (12 + fictionet_layer_link.Counted.nd.nud_step.cost + A))) := by
  unfold fictionet_layer_link.Counted.discovery.Link.confirm6
  apply Bounded.bind_tick
  apply Bounded.bind (K₂ := 12 + fictionet_layer_link.Counted.nd.nud_step.cost + A)
    (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self)
  intro disabled
  bound_ite
  · exact Bounded.pure_le _ _
  · have entry := nd_entry_places_work self.nd confirm.neighbor
    bound_done_split

private theorem places_advance_owed_len (self : PlacesLinkWork) (now : U64) (next : PlacesLinkWork)
    (c : Nat) (run : (fictionet_layer_link.Counted.Link.advance Effect.Places.placesMem self now).run =
      ok (next, c)) :
    next.owed_len = self.owed_len := by
  have native := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem
    self now next).mpr ⟨c, run⟩
  unfold fictionet_layer_link.Link.advance at native
  obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  split at native
  · have e := Library.ok_inj native
    subst next
    rfl
  · have e := Library.ok_inj native
    subst next
    rfl

/-- Constant work bound for `Link::call` on `RouterLink`, given `self.owed_len ≤ N` and a
bound `A` on `discovery.Link.apply6` (needed only for `LinkCall.Confirm`). -/
theorem places_call_work (self : PlacesLinkWork) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (N A : Nat)
    (held : self.owed_len.val ≤ N)
    (applyCost : ∀ l now' address after actions, Bounded
      (fictionet_layer_link.Counted.discovery.Link.apply6 Effect.Places.placesMem
        l now' address after actions discovery.Confirmed.Yes) A) :
    Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem self now call)
      (1 + (fictionet_layer_link.Counted.Link.advance.cost + (placesIpv4Work N +
        (1 + max (placesInstall6Cost N) (placesWithdraw6Cost N)) +
        (1 + (fictionet_layer_link.Counted.Link.ipv6_disabled.cost +
          (12 + fictionet_layer_link.Counted.nd.nud_step.cost + A))) +
        53))) := by
  unfold fictionet_layer_link.Counted.Link.call
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_link.Counted.Link.advance.bounded
    Effect.Places.placesMem self now)
  intro next c run
  have len := places_advance_owed_len self now next c run
  have nextHeld : next.owed_len.val ≤ N := by rw [len]; exact held
  have request := fun r => places_request_work next next.now r N nextHeld
  have confirm := fun cf => places_confirm6_work next next.now cf A
    (fun l address after actions => applyCost l next.now address after actions)
  have ipv4 := fun r => places_address4_work next r N nextHeld
  have report := places_report_work next
  have parameters := places_parameters_work next
  cases call <;> bound_done_split

/-- Constant work bound for `Link::call` on address install/withdraw calls (`Address4` and
`Address`), using `max` across the arms with zero `apply6` assumption. -/
theorem places_call_address_work (self : PlacesLinkWork) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (N : Nat)
    (held : self.owed_len.val ≤ N)
    (hnot_confirm : ∀ cf, call ≠ .Confirm cf) :
    Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem self now call)
      (1 + (fictionet_layer_link.Counted.Link.advance.cost +
        max (max (placesIpv4Work N) (1 + max (placesInstall6Cost N) (placesWithdraw6Cost N))) 39)) := by
  unfold fictionet_layer_link.Counted.Link.call
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_link.Counted.Link.advance.bounded
    Effect.Places.placesMem self now)
  intro next c run
  have len := places_advance_owed_len self now next c run
  have nextHeld : next.owed_len.val ≤ N := by rw [len]; exact held
  cases call with
  | Confirm cf => exact absurd rfl (hnot_confirm cf)
  | Address4 req =>
    exact (Bounded.bind (places_address4_work next req N nextHeld) fun _ => Bounded.pure _).mono (by omega)
  | Address req =>
    exact (Bounded.bind (places_request_work next next.now req N nextHeld)
      fun _ => Bounded.pure _).mono (by omega)
  | Report addr =>
    exact (Bounded.bind (places_report_work next addr) fun o => by
      cases o <;> exact Bounded.pure _).mono (by omega)
  | Parameters =>
    exact (Bounded.bind (places_parameters_work next) fun _ => Bounded.pure _).mono (by omega)

theorem places_fail_due_arp_loop_work (self : PlacesLinkWork) (now : U64) (at_ : Usize) :
    Bounded (fictionet_layer_link.Counted.Link.fail_due_arp_loop Effect.Places.placesMem
      self now at_)
      (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        (8 - at_.val) * (fictionet_layer_link.Counted.Link.neighbours_len.cost + 12 +
          fictionet_layer_link.Counted.pending.cost +
          fictionet_layer_link.Counted.spaced.cost +
          fictionet_layer_link.Counted.emptied.cost)) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.Link.fail_due_arp_loop]
    apply Bounded.bind_dep (fictionet_layer_link.Counted.Link.neighbours_len.bounded
      Effect.Places.placesMem self)
    intro count c run
    have native := (fictionet_layer_link.Counted.Link.neighbours_len.erase
      Effect.Places.placesMem self count).mpr ⟨c, run⟩
    rw [Effect.Interface.places_neighbours_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ 8#usize (by scalar_tac)
      have IH : ∀ self, Bounded (fictionet_layer_link.Counted.Link.fail_due_arp_loop
          Effect.Places.placesMem self now next)
          (fictionet_layer_link.Counted.Link.neighbours_len.cost +
            (8 - next.val) * (fictionet_layer_link.Counted.Link.neighbours_len.cost + 12 +
              fictionet_layer_link.Counted.pending.cost +
              fictionet_layer_link.Counted.spaced.cost +
              fictionet_layer_link.Counted.emptied.cost)) :=
        fun self => ih _ (by scalar_tac) self next rfl
      have remaining : 8 - at_.val = (8 - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have cap := places_up_capacity_work self
      have queue := places_queue_up_work self
      clear ih
      bound_done
    · bound_done

/-- Step bound for `Link::fail_due_arp` on `RouterLink`. -/
noncomputable def placesFailDueArpCost : Nat :=
  1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
    8 * (fictionet_layer_link.Counted.Link.neighbours_len.cost + 12 +
      fictionet_layer_link.Counted.pending.cost +
      fictionet_layer_link.Counted.spaced.cost +
      fictionet_layer_link.Counted.emptied.cost))

theorem places_fail_due_arp_work (self : PlacesLinkWork) (now : U64) :
    Bounded (fictionet_layer_link.Counted.Link.fail_due_arp Effect.Places.placesMem self now)
      placesFailDueArpCost := by
  unfold fictionet_layer_link.Counted.Link.fail_due_arp placesFailDueArpCost
  apply Bounded.bind_tick
  exact (places_fail_due_arp_loop_work self now 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    omega)

/-- Step bound for `Link::pull_owed` on `RouterLink`, given a bound `T` on
`discovery.Link.timers`. -/
noncomputable def placesPullOwedCost (T : Nat) : Nat :=
  1 + (fictionet_layer_link.Counted.Link.advance.cost + (T + (placesFailDueArpCost +
    (1 + 2 + fictionet_layer_link.Counted.after.cost + 38 + 46))))

theorem places_pull_owed_work (self : PlacesLinkWork) (now : U64) {T : Nat}
    (htimers : ∀ l t, Bounded
      (fictionet_layer_link.Counted.discovery.Link.timers Effect.Places.placesMem l t) T) :
    Bounded (fictionet_layer_link.Counted.Link.pull_owed Effect.Places.placesMem self now)
      (placesPullOwedCost T) := by
  unfold fictionet_layer_link.Counted.Link.pull_owed placesPullOwedCost
  apply Bounded.bind_tick
  apply Bounded.bind (fictionet_layer_link.Counted.Link.advance.bounded
    Effect.Places.placesMem self now)
  intro self1
  apply Bounded.bind (Bounded.ite_same (fun _ => htimers self1 self1.now)
    (fun _ => Bounded.pure_le self1 T))
  intro self2
  apply Bounded.bind (Bounded.ite_same (fun _ => places_fail_due_arp_work self2 self1.now)
    (fun _ => Bounded.pure_le self2 placesFailDueArpCost))
  intro self3
  have cap := places_up_capacity_work self3
  have dr := places_default_router_work self3.nd
  have op := places_owe_parameters_work
  have af := fictionet_layer_link.Counted.after.bounded
  bound_done_split

/-- Step bound for `Link::pull` on `RouterLink`, given a bound `T` on
`discovery.Link.timers`. -/
theorem places_pull_work (self : PlacesLinkWork) (now : U64) {T : Nat}
    (htimers : ∀ l t, Bounded
      (fictionet_layer_link.Counted.discovery.Link.timers Effect.Places.placesMem l t) T) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem self now) (1 + placesPullOwedCost T) := by
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  apply Bounded.bind_tick
  bound_ite
  · exact Bounded.pure_le _ _
  · exact places_pull_owed_work self now htimers

end RouterProofs.Work.Interface

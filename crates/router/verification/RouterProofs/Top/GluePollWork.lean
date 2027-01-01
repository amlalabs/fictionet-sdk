import RouterProofs.Top.BridgePollLoops
import RouterProofs.Top.BridgePollInvBase
import RouterProofs.Work.TableRouteForIndexed
import RouterProofs.Work.Cuts
import RouterProofs.Work.Flows
import RouterProofs.Work.Memory
import RouterProofs.Work.Message
import RouterProofs.Work.Options
import RouterProofs.Work.Interface.PlacesOps
import RouterProofs.Work.Interface.PlacesTimersArrive
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.Record
import RouterProofs.Effect.Options.Stamp
import RouterProofs.Effect.Header.Read

/-! # Tight work bounds and `PlacesFrameWorkContract` for `Router::poll` and `Device::send`

Provides:
- `PlacesFrameWorkContract`: reachable-port work bounds for IPv6 `Link::wrap`,
  `Link::want`, and `Link::arrive` on `RouterLink` arenas (guarded by `PlacesLinkInv`).
- Tight numeral bounds for `holdsCost`, `wayBound`, IPv4/IPv6 `Used::source_for`,
  IPv4 `Link::wrap`, `placesHeaderCost`, `placesResolvingCost`, and `message.write`.
- Family-specific tight bounds for non-IPv4 `header.read`, IPv4 `header.may_be_told`,
  IPv4 `flows.write`, and well-formed `options.record`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLink PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Reachable-port frame-operation work contract on `RouterLink` -/

/-- Reachable-port work bounds for router-`RouterLink` link frame operations used by
`send_from` (IPv6 `Link::wrap`, IPv4/IPv6 `Link::want`) and `receive_frame`
(`Link::arrive`), all guarded by `PlacesLinkInv`. `arrive_work` separates packet
arrivals (which bypass ARP/NDP and proceed into `pass`) from non-packet arrivals
(`Done`/etc., which never enter `pass`). -/
structure PlacesFrameWorkContract (K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat) : Prop where
  wrap_v6_work : ∀ (l : PlacesLink) (ms : U64) (nh : Array U8 16#usize) (bytes : U32) (out : Slice U8),
    PlacesLinkInv l →
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      placesMem l ms { next_hop := .V6 nh, bytes, tos := 0#u8 } out) K_wrap6
  want_v4_work : ∀ (l : PlacesLink) (ms : U64) (nh : Array U8 4#usize) (bytes : U32),
    PlacesLinkInv l →
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      placesMem l ms { next_hop := .V4 nh, bytes, tos := 0#u8 }) K_want4
  want_v6_work : ∀ (l : PlacesLink) (ms : U64) (nh : Array U8 16#usize) (bytes : U32),
    PlacesLinkInv l →
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      placesMem l ms { next_hop := .V6 nh, bytes, tos := 0#u8 }) K_want6
  arrive_work : ∀ (l : PlacesLink) (ms : U64) (bytes : Slice U8)
      (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_frames.Device)
      (l' : PlacesLink) (c : Nat),
    PlacesLinkInv l →
    (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      placesMem l ms { bytes }).run = ok ((a, l'), c) →
    c ≤ (match a with
      | .Up (.Packet (.Ipv4 _ _)) | .Up (.Packet (.Ipv6 _ _)) => K_arrive_up
      | _ => K_arrive_done) + K_arrive_b * bytes.length

/-! ## 2. Tight numeral bounds for table, interface, and `RouterLink` helpers -/

theorem holdsCost_tight : Work.Interface.holdsCost ≤ 88 := by
  unfold Work.Interface.holdsCost Work.Interface.givenAddrsHoldsCost
  cost_norm; omega

theorem usedBroadcastsCost_tight : Work.Interface.usedBroadcastsCost ≤ 43 := by
  unfold Work.Interface.usedBroadcastsCost; cost_norm; omega

theorem usedNetworkOfCost_tight : Work.Interface.usedNetworkOfCost ≤ 27 := by
  unfold Work.Interface.usedNetworkOfCost; cost_norm; omega

theorem ownsBound_tight (P : Nat) : ownsBound P ≤ 90 + 89 * P := by
  have hh := holdsCost_tight
  have hll : Counted.kinds.is_link_local.cost ≤ 1 := by cost_norm; omega
  have hm := Nat.mul_le_mul_left P (show 1 + Work.Interface.holdsCost ≤ 89 by omega)
  unfold ownsBound; omega

theorem table_way_v4_indexed_work {D Ports Routes : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes RouteBy}
    {portsIn : Ports → List (interface.Port D)}
    {routesIn : Routes → List RouteBy}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (bytes : Array U8 4#usize)
    (hidx : Work.IndexBitsLe (routesIn t.routes).length t.index) :
    Bounded (Counted.table.Table.way portRoom routeRoom t from_ is_made (.V4 bytes))
      (296 + 42 * (routesIn t.routes).length + 254 * (portsIn t.ports).length) := by
  have ho := ownsBound_tight (portsIn t.ports).length
  have hb := usedBroadcastsCost_tight
  have hn := usedNetworkOfCost_tight
  have hat : Counted.interface.at.cost ≤ 1 := by cost_norm; omega
  have h2 : (portsIn t.ports).length * (1 + broadcastsBound) ≤ (portsIn t.ports).length * 46 :=
    Nat.mul_le_mul_left _ (by unfold broadcastsBound; omega)
  have h3 : (portsIn t.ports).length * (1 + networkOfBound) ≤ (portsIn t.ports).length * 30 :=
    Nat.mul_le_mul_left _ (by unfold networkOfBound; omega)
  have hbase : 14 + Counted.kinds.is_link_local.cost + Counted.kinds.is_v4.cost +
      2 * Counted.kinds.is_group.cost + Counted.kinds.is_group_of_link.cost +
      Work.Kinds.isUnicastCost + Counted.table.out_of.cost +
      fictionet_core.Counted.addresses.Cidr.impl.address.cost +
      fictionet_core.Counted.addresses.Cidr.impl.length.cost ≤ 44 := by
    unfold Work.Kinds.isUnicastCost; cost_norm; omega
  exact (Work.table_way_bounded_with hPorts routeRoom t from_ is_made (.V4 bytes)
    Work.Kinds.is_unicast_work
    (O := ownsBound (portsIn t.ports).length)
    (fun s hs f a => by rw [← hs]; exact Work.Interface.owns_work s f a)
    (fun s p => Work.Interface.broadcasts_work s p (.V4 bytes))
    (fun s p => Work.Interface.network_of_work s p (.V4 bytes))
    (Work.table_route_for_v4_indexed_bounded portRoom hRoutes t bytes hidx)).mono (by
      unfold broadcastsBound at h2; unfold networkOfBound at h3; omega)

theorem table_way_indexed_work {D Ports Routes : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes RouteBy}
    {portsIn : Ports → List (interface.Port D)}
    {routesIn : Routes → List RouteBy}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (to_ : fictionet_core.addresses.Address)
    (hidx : Work.IndexBitsLe (routesIn t.routes).length t.index) :
    Bounded (Counted.table.Table.way portRoom routeRoom t from_ is_made to_)
      (1554 + 42 * (routesIn t.routes).length + 254 * (portsIn t.ports).length) := by
  have ho := ownsBound_tight (portsIn t.ports).length
  have hb := usedBroadcastsCost_tight
  have hn := usedNetworkOfCost_tight
  have hat : Counted.interface.at.cost ≤ 1 := by cost_norm; omega
  have h2 : (portsIn t.ports).length * (1 + broadcastsBound) ≤ (portsIn t.ports).length * 46 :=
    Nat.mul_le_mul_left _ (by unfold broadcastsBound; omega)
  have h3 : (portsIn t.ports).length * (1 + networkOfBound) ≤ (portsIn t.ports).length * 30 :=
    Nat.mul_le_mul_left _ (by unfold networkOfBound; omega)
  have hbase : 14 + Counted.kinds.is_link_local.cost + Counted.kinds.is_v4.cost +
      2 * Counted.kinds.is_group.cost + Counted.kinds.is_group_of_link.cost +
      Work.Kinds.isUnicastCost + Counted.table.out_of.cost +
      fictionet_core.Counted.addresses.Cidr.impl.address.cost +
      fictionet_core.Counted.addresses.Cidr.impl.length.cost ≤ 44 := by
    unfold Work.Kinds.isUnicastCost; cost_norm; omega
  exact (Work.table_way_bounded_with hPorts routeRoom t from_ is_made to_
    Work.Kinds.is_unicast_work
    (O := ownsBound (portsIn t.ports).length)
    (fun s hs f a => by rw [← hs]; exact Work.Interface.owns_work s f a)
    (fun s p => Work.Interface.broadcasts_work s p to_)
    (fun s p => Work.Interface.network_of_work s p to_)
    (Work.table_route_for_indexed_bounded portRoom hRoutes t to_ hidx)).mono (by
      unfold broadcastsBound at h2; unfold networkOfBound at h3; omega)

theorem used_source_for_v4_tight {D : Type _} (u : interface.Used D) (a : Array U8 4#usize) :
    Bounded (Counted.interface.Used.source_for u (.V4 a)) 62 := by
  have hv4c : 1 + Work.Interface.givenAddrsSplitCost +
      (1 + 8 * (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
        fictionet_layer_ip.Counted.mask4.cost) +
        fictionet_core.Counted.addresses.Address.v4.cost) ≤ 62 := by
    unfold Work.Interface.givenAddrsSplitCost; cost_norm; omega
  unfold Counted.interface.Used.source_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Work.Interface.given_addrs_split_work u.own) (fun sp _ _ => ?_) (by omega)
  rcases sp with ⟨v4, n4, _, _⟩
  refine Bounded.bind_lift fun s hs => ?_
  have hslen : s.length = 8 := by
    simp only [Std.lift, ok.injEq] at hs; subst hs
    simp [Slice.length, Array.val_to_slice, v4.property]
  refine Bounded.bind_lift fun dst _ => ?_
  refine Bounded.bind_sub (Work.Interface.select_source4_work s n4 dst) (fun o _ _ => ?_) (by rw [hslen]; omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some own =>
    exact (Bounded.bind (fictionet_core.Counted.addresses.Address.v4.bounded own)
      fun _ => Bounded.pure _).mono (by rw [hslen]; omega)

theorem source_for_v4_tight {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (a : Array U8 4#usize) :
    Bounded (Counted.interface.source_for ports port (.V4 a)) 64 := by
  have hat : Counted.interface.at.cost ≤ 1 := by cost_norm; omega
  unfold Counted.interface.source_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.interface.at.bounded ports port) (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some u => exact (used_source_for_v4_tight u a).mono (by omega)

theorem usedSourceForCost_le : Work.Interface.usedSourceForCost ≤ 2176 := by
  unfold Work.Interface.usedSourceForCost Work.Interface.givenAddrsSplitCost
    Work.Interface.prefer6AvoidingCost Work.Interface.commonPrefixLen6Cost
  cost_norm; omega

theorem source_for_any_tight {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (to_ : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.source_for ports port to_) 2180 := by
  have h1 := usedSourceForCost_le
  have hat : Counted.interface.at.cost ≤ 2 := by cost_norm; omega
  exact (Work.Interface.source_for_work ports port to_).mono (by omega)

theorem placesHeaderCost_le : Work.Interface.placesHeaderCost ≤ 96 := by
  unfold Work.Interface.placesHeaderCost Work.Interface.placesDecideCost
    Work.Interface.placesDestinationSlotCost Work.Interface.placesLookupSlotCost
    Work.Interface.placesUnresolvedCost
  cost_norm; omega

theorem placesResolvingCost_le : Work.Interface.placesResolvingCost ≤ 48 := by
  unfold Work.Interface.placesResolvingCost; cost_norm; omega

/-- Tight IPv4 `Link::wrap` step bound on `RouterLink` (never enters `wrapping6`/`sending6`). -/
theorem places_wrap_v4_work (self : PlacesLink) (now : U64)
    (a : Array U8 4#usize) (bytes : U32) (out : Slice U8) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      placesMem self now { next_hop := .V4 a, bytes, tos := 0#u8 } out) 96 := by
  have hcost : 1 + (Work.Interface.placesDestinationForSendCost +
      (1 + fictionet_layer_link.Counted.ether_type.cost + 18)) ≤ 96 := by
    unfold Work.Interface.placesDestinationForSendCost Work.Interface.placesDestinationSlotCost
      Work.Interface.placesLookupSlotCost
    cost_norm; omega
  refine Bounded.mono ?_ hcost
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  apply Bounded.bind_tick
  cases self.medium with
  | Ip =>
    simp only [_root_.Counted.c_pure_bind_value, ↓reduceIte]
    exact Bounded.pure_le _ _
  | Ethernet =>
    simp only [_root_.Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
    apply Bounded.bind
      (Work.Interface.places_destination_for_send_work { self with medium := .Ethernet } (.V4 a)
        hinv.neighbours_used_le hinv.broadcasts_len_le)
    rintro ⟨o, s1⟩
    cases o with
    | none => exact Bounded.pure_le _ _
    | some to_ =>
      unfold fictionet_layer_link.Counted.Link.wrap_resolved
      refine Bounded.bind_tick_sub ?_ (by omega)
      cases s1.medium with
      | Ip =>
        simp only [_root_.Counted.c_pure_bind_value, ↓reduceIte]
        exact Bounded.pure_le _ _
      | Ethernet =>
        simp only [_root_.Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (fictionet_layer_link.Counted.ether_type.bounded _) (fun kind _ _ => ?_) (by omega)
        exact (Bounded.bind (Work.Interface.places_write_header_work out to_ s1.address kind)
          fun _ => Bounded.pure _).mono (by omega)

/-! ## 3. Tight `message.write` bounds (non-Redirect and IPv4) -/

private theorem array1280_idx_mut_len_eq (out : Array U8 1280#usize) (len : Usize)
    (s : Slice U8) (back : Slice U8 → Array U8 1280#usize)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len } = ok (s, back)) :
    s.length = len.val ∧ s.length ≤ 1280 := by
  unfold core.array.Array.index_mut at h
  obtain ⟨⟨x, k⟩, hp, heq⟩ := _root_.Counted.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at heq
  rw [← heq.1]
  have h1 := (_root_.Counted.len_index_mut_range_to hp).1
  have h2 := _root_.Counted.len_le_index_mut_range_to hp
  exact ⟨h1, by simpa [Array.length_to_slice] using h2⟩

theorem message_write_v4_work (octets : Slice U8) (report : message.Report)
    (src : fictionet_core.addresses.Address) (dst : Array U8 4#usize)
    (mtu : Usize) (id : U16) (out : Array U8 1280#usize) :
    Bounded (Counted.message.write octets report (src, .V4 dst) mtu id out) 1350 := by
  let W4 : Nat :=
    Counted.message.message4.cost +
    fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
    fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
    fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.cost +
    fictionet_proto_ip.Counted.icmp.sent_length.cost +
    fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
    fictionet_proto_ip.Counted.icmp.be16.cost + 550 + 576 + 576 / 3
  have h4c : 1 + (Counted.message.quoted.cost + (Counted.message.quoted.cost +
      (W4 + (Counted.message.written.cost + 0)))) ≤ 1350 := by
    dsimp only [W4]; cost_norm; omega
  have hhh : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hhe : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hhl4 : (message.LONGEST4 : Usize).val = 576 := by unfold message.LONGEST4; rfl
  refine Bounded.mono ?_ h4c
  unfold Counted.message.write
  apply Bounded.bind_tick
  cases src with
  | V6 _ => exact Bounded.pure_le _ _
  | V4 _ =>
    refine Bounded.bind_lift fun before hbef => ?_
    have hbefv : before.val = 28 := by have := Library.add_val hbef; omega
    refine Bounded.bind_dep (Counted.message.quoted.bounded mtu message.LONGEST4) fun longest cl hq1 => ?_
    have hq1Nat := (Counted.message.quoted.erase mtu message.LONGEST4 longest).mpr ⟨cl, hq1⟩
    have hlongLe : longest.val ≤ 576 := by
      unfold message.quoted at hq1Nat
      by_cases hlt : mtu < message.LONGEST4
      · rw [ite_eq_left hlt] at hq1Nat; obtain rfl := Library.ok_inj hq1Nat; scalar_tac
      · rw [ite_eq_right hlt] at hq1Nat; obtain rfl := Library.ok_inj hq1Nat; omega
    refine Bounded.bind_lift fun i1 hi1 => ?_
    have hi1v : i1.val ≤ 548 := by
      simp only [Std.lift, ok.injEq] at hi1; subst hi1
      rw [Library.usize_saturating_sub_val]; omega
    refine Bounded.bind_dep (Counted.message.quoted.bounded (Slice.len octets) i1) fun i2 ci2 hq2 => ?_
    have hq2Nat := (Counted.message.quoted.erase _ i1 i2).mpr ⟨ci2, hq2⟩
    have hi2Le : i2.val ≤ 548 := by
      unfold message.quoted at hq2Nat
      by_cases hlt : Slice.len octets < i1
      · rw [ite_eq_left hlt] at hq2Nat; obtain rfl := Library.ok_inj hq2Nat; scalar_tac
      · rw [ite_eq_right hlt] at hq2Nat; obtain rfl := Library.ok_inj hq2Nat; omega
    refine Bounded.bind_lift fun len hlen => Bounded.bind_lift fun i3 _ => Bounded.bind_lift fun i4 _ => ?_
    have hlen576 : len.val ≤ 576 := by have := Library.add_val hlen; omega
    refine Bounded.bind_lift fun pr hpr => ?_
    obtain ⟨s, _⟩ := pr
    have hsl := (array1280_idx_mut_len_eq out len s _ hpr).1
    have hwr4 : Bounded (Counted.message.write4 octets report (i3, i4) id s) W4 :=
      (Work.Message.write4_work octets report (i3, i4) id s).mono (by dsimp only [W4]; omega)
    refine Bounded.bind_dep hwr4 fun pr1 _ _ => ?_
    obtain ⟨b, _⟩ := pr1
    exact Bounded.bind (Counted.message.written.bounded b len) fun _ => Bounded.pure _

theorem message_write_noAnswer_work (octets : Slice U8)
    (ends : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (mtu : Usize) (id : U16) (out : Array U8 1280#usize) :
    Bounded (Counted.message.write octets .NoAnswer ends mtu id out) 2400 := by
  rcases ends with ⟨src, dst⟩
  cases dst with
  | V4 d4 => exact (message_write_v4_work octets .NoAnswer src d4 mtu id out).mono (by omega)
  | V6 d6 =>
    let W6 : Nat :=
      Counted.message.message6.cost + Counted.message.outgoing.cost +
      fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
      fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
      fictionet_proto_ip.Counted.icmp.sent_length.cost + 400 + 1280 + 1280 / 3
    have h6c : 1 + (Counted.message.quoted.cost + (W6 + (Counted.message.written.cost + 0))) ≤ 2400 := by
      dsimp only [W6]; cost_norm; omega
    refine Bounded.mono ?_ h6c
    unfold Counted.message.write
    apply Bounded.bind_tick
    cases src with
    | V4 _ => exact Bounded.pure_le _ _
    | V6 _ =>
      refine Bounded.bind_lift fun from1 _ => Bounded.bind_lift fun to1 _ => ?_
      refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
      refine Bounded.bind_dep (Counted.message.quoted.bounded _ _) fun _ _ _ => ?_
      refine Bounded.bind_lift fun len _ => Bounded.bind_lift fun pr hpr => ?_
      obtain ⟨s, _⟩ := pr
      have hsl := (array1280_idx_mut_len_eq out len s _ hpr).2
      have hwr6 : Bounded (Counted.message.write6 octets .NoAnswer from1 to1 s) W6 :=
        (Work.Message.write6_work octets .NoAnswer from1 to1 s).mono (by dsimp only [W6]; omega)
      refine Bounded.bind_dep hwr6 fun pr1 _ _ => ?_
      obtain ⟨b, _⟩ := pr1
      exact Bounded.bind (Counted.message.written.bounded b len) fun _ => Bounded.pure _

theorem messageWriteBound_le : Work.Message.messageWriteBound ≤ 38000 := by
  unfold Work.Message.messageWriteBound Work.Message.messageWriteBoundOf
    Work.Message.ndpPutBound
  cost_norm; omega

theorem message_write_v6_le_work (octets : Slice U8) (report : message.Report)
    (ends : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (mtu : Usize) (id : U16) (out : Array U8 1280#usize) :
    Bounded (Counted.message.write octets report ends mtu id out)
      (30 * octets.length + 3800) := by
  refine (Work.Message.write_work_le octets report ends mtu id out).mono ?_
  unfold Work.Message.messageWriteBoundOf Work.Message.ndpPutBound
  have h1 : min (octets.length + 16) 1200 ≤ octets.length + 16 := Nat.min_le_left _ _
  have h2 : min (octets.length + 96) 1280 ≤ octets.length + 96 := Nat.min_le_left _ _
  cost_norm; omega

theorem header_read4_tight_work (bytes : Slice U8) :
    Bounded (Counted.header.read4 bytes) 6850 := by
  let F :=
    5805 + 40 * (Counted.options.once_bit.cost + Counted.options.end_of.cost + 9) +
    Counted.options.fault_in.cost
  let Ktail :=
    Counted.header.header4.cost +
    (Counted.options.quad.cost + (Counted.options.quad.cost + (F + 0)))
  have hKtail : 1 + (580 + Ktail) ≤ 6850 := by dsimp only [Ktail, F]; cost_norm; omega
  have htail : Bounded (counted_do
      let i ← _root_.Counted.lift (Slice.index_usize bytes 2#usize)
      let i1 ← _root_.Counted.lift (Slice.index_usize bytes 3#usize)
      let i2 ← _root_.Counted.lift (Std.lift (core.num.U16.from_be_bytes (Array.make 2#usize [i, i1])))
      let total ← _root_.Counted.lift (Std.lift (UScalar.cast .Usize i2))
      let hdr ← Counted.header.header4 bytes
      let s ← _root_.Counted.lift (core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes { «end» := total })
      let a ← Counted.options.quad bytes 12#usize
      let a1 ← Counted.options.quad bytes 16#usize
      let i3 ← _root_.Counted.lift (Slice.index_usize bytes 8#usize)
      let i4 := Slice.len hdr
      let o ← Counted.options.fault hdr
      _root_.Counted.C.pure (some
        ({ octets := s, source := .V4 a, destination := .V4 a1,
           hops := i3, is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
           fault := o } : header.Seen))) Ktail := by
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind (Counted.header.header4.bounded bytes) fun hdr => ?_
    refine Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind (Counted.options.quad.bounded bytes 12#usize) fun _ => ?_
    refine Bounded.bind (Counted.options.quad.bounded bytes 16#usize) fun _ => ?_
    refine Bounded.bind_lift fun _ _ => ?_
    exact Bounded.bind (Work.Options.fault_work hdr) fun _ => Bounded.pure _
  unfold Counted.header.read4
  refine (Bounded.bind_tick (K := 580 + Ktail) ?_).mono hKtail
  refine Bounded.bind (Work.Header.ipv4_decode_tight bytes .Receive) fun r => ?_
  cases r with
  | Ok _ => exact htail
  | Err e =>
    cases e with
    | Option => exact htail
    | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength => exact Bounded.pure_le _ _

theorem header_read_tight_work (bytes : Slice U8) :
    Bounded (Counted.header.read bytes) 6860 := by
  have h6c : 1 + (120 + 2 * fictionet_core.Counted.addresses.Address.v6.cost) ≤ 160 := by
    cost_norm; omega
  refine Bounded.mono ?_ (by omega : 1 + 6850 ≤ 6860)
  unfold Counted.header.read
  apply Bounded.bind_tick
  refine Bounded.bind_lift fun b _ => ?_
  cases b with
  | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    split
    · exact header_read4_tight_work bytes
    · exact (Work.Header.read6_work bytes).mono (by omega)
    · exact Bounded.pure_le _ _

private theorem options_fault_len20_work (hdr : Slice U8) (h20 : hdr.length ≤ 20) :
    Bounded (Counted.options.fault hdr) 25 := by
  unfold Counted.options.fault
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun pr hpr => ?_
  rcases pr with ⟨s, bk⟩
  refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s hdr).mono (K' := 21)
    (by omega)) (fun s1 _ _ => ?_) (by omega)
  rw [Counted.options.fault_loop.eq_def]
  have hnot : ¬ (20#usize < Slice.len hdr) := by scalar_tac
  rw [ite_eq_right hnot]
  exact Bounded.pure_le _ _

private theorem ipv4_decode_v45_work (bytes : Slice U8)
    (hv45 : bytes.length = 0 ∨ bytes.val[0]! = 69#u8) :
    Bounded (fictionet_proto_ip.Counted.ipv4.decode bytes .Receive) 40 := by
  have hc : 1 + 5 * fictionet_proto_ip.Counted.ipv4.be32.cost +
      fictionet_codec.Counted.checksum.Internet.of_total.cost +
      fictionet_codec.Counted.checksum.Internet.value.cost ≤ 40 := by cost_norm; omega
  unfold fictionet_proto_ip.Counted.ipv4.decode
  refine Bounded.bind_tick_sub ?_ (by omega)
  dsimp only
  bound_ite
  · exact Bounded.pure_le _ _
  · rename_i hge
    have h20 : 20 ≤ bytes.length := by
      have : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
        unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      scalar_tac
    have hb0 : bytes.val[0]! = 69#u8 := hv45.resolve_left (by omega)
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.be32.bounded bytes 0#usize)
      (fun w0 cw0 hw0 => ?_) (by omega)
    refine Bounded.bind_lift fun i1 hi1 => Bounded.bind_lift fun first hfirst => ?_
    have hfirst69 : first = 69#u8 := by
      have hw0Nat := (fictionet_proto_ip.Counted.ipv4.be32.erase bytes 0#usize w0).mpr ⟨cw0, hw0⟩
      obtain ⟨w0', hw0', hw0v⟩ := Library.ok_of_spec
        (Ipv4Decode.be32_spec bytes 0#usize (by have : (0#usize : Usize).val = 0 := rfl; omega))
      obtain rfl := Library.ok_inj (hw0Nat.symm.trans hw0')
      have hw0div : w0.val / 2 ^ 24 = 69 := by
        rw [hw0v, Ipv4Decode.be32_eq]
        have h0 : (0#usize : Usize).val = 0 := rfl
        have hb0w := Ipv4Decode.byteAt_w bytes.val 0 (by show 0 < bytes.length; omega)
        have h69 : (69#u8 : U8).val = 69 := rfl
        simp only [h0, Nat.zero_add]
        rw [hb0w, hb0, h69]
        exact (show ∀ a b c d : Nat, b < 256 → c < 256 → d < 256 →
            (((a * 256 + b) * 256 + c) * 256 + d) / 2 ^ 24 = a by omega)
          69 _ _ _ (Ipv4Decode.byteAt_lt _ 1) (Ipv4Decode.byteAt_lt _ 2) (Ipv4Decode.byteAt_lt _ 3)
      obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := w0) (y := 24#i32) (by decide) (by decide))
      obtain rfl := Library.ok_inj (hi1.symm.trans hy)
      have hi1_69 : i1.val = 69 := by
        rw [hyv, Nat.shiftRight_eq_div_pow]
        exact hw0div
      simp only [Std.lift, ok.injEq] at hfirst
      rw [← hfirst]
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, hi1_69]
      simp only [UScalarTy.numBits]
      decide
    have hnot : ¬ ((first != 69#u8) = true) := by simp [hfirst69]
    rw [ite_eq_right hnot]
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.be32.bounded bytes 4#usize) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.be32.bounded bytes 8#usize) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.be32.bounded bytes 12#usize) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.be32.bounded bytes 16#usize) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind_sub (fictionet_codec.Counted.checksum.Internet.of_total.bounded _) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_codec.Counted.checksum.Internet.value.bounded _) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
      bound_ite
      · exact Bounded.pure_le _ _
      · bound_ite
        · exact Bounded.pure_le _ _
        · exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.pure_le _ _

theorem header_read4_plain_work (bytes : Slice U8)
    (hv45 : bytes.length = 0 ∨ bytes.val[0]! = 69#u8) :
    Bounded (Counted.header.read4 bytes) 115 := by
  have hplain : bytes.length = 0 ∨ (bytes.val[0]!.val % 16) * 4 = 20 :=
    hv45.imp_right fun h => by rw [h]; rfl
  have htail : Bounded (counted_do
      let i ← _root_.Counted.lift (Slice.index_usize bytes 2#usize)
      let i1 ← _root_.Counted.lift (Slice.index_usize bytes 3#usize)
      let i2 ← _root_.Counted.lift (Std.lift (core.num.U16.from_be_bytes (Array.make 2#usize [i, i1])))
      let total ← _root_.Counted.lift (Std.lift (UScalar.cast .Usize i2))
      let hdr ← Counted.header.header4 bytes
      let s ← _root_.Counted.lift (core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes { «end» := total })
      let a ← Counted.options.quad bytes 12#usize
      let a1 ← Counted.options.quad bytes 16#usize
      let i3 ← _root_.Counted.lift (Slice.index_usize bytes 8#usize)
      let i4 := Slice.len hdr
      let o ← Counted.options.fault hdr
      _root_.Counted.C.pure (some
        ({ octets := s, source := .V4 a, destination := .V4 a1,
           hops := i3, is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
           fault := o } : header.Seen))) 70 := by
    have hqc : Counted.header.header4.cost + 2 * Counted.options.quad.cost ≤ 40 := by cost_norm; omega
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind_sub (Counted.header.header4.bounded bytes) (fun hdr ch hhdr => ?_) (by omega)
    have hhdr20 : hdr.length ≤ 20 := by
      have hnat := (Counted.header.header4.erase bytes hdr).mpr ⟨ch, hhdr⟩
      unfold header.header4 at hnat
      obtain ⟨hl, hhl, hidx⟩ := Library.bind_ok_inv hnat
      have hpos : 0 < bytes.length := by
        unfold header.ipv4_header_len at hhl
        obtain ⟨_, hb0, _⟩ := Library.bind_ok_inv hhl
        by_contra h0
        have hnone : bytes.val[0]? = none :=
          List.getElem?_eq_none (by show bytes.length ≤ 0; omega)
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hnone] at hb0
      have hp20 := hplain.resolve_left (by omega)
      obtain ⟨hl', hhl', hhlv, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec bytes hpos)
      obtain rfl := Library.ok_inj (hhl.symm.trans hhl')
      have hlen := (_root_.Counted.len_index_range_to hidx).1
      dsimp only at hlen
      omega
    refine Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind_sub (Counted.options.quad.bounded bytes 12#usize) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (Counted.options.quad.bounded bytes 16#usize) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun _ _ => ?_
    exact Bounded.bind_sub (options_fault_len20_work hdr hhdr20) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  unfold Counted.header.read4
  refine (Bounded.bind_tick (K := 40 + 70) ?_).mono (by omega)
  refine Bounded.bind (ipv4_decode_v45_work bytes hv45) fun r => ?_
  cases r with
  | Ok _ => exact htail
  | Err e =>
    cases e with
    | Option => exact htail
    | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength => exact Bounded.pure_le _ _

theorem header_read_plain_v4_work (bytes : Slice U8)
    (hv45 : bytes.length = 0 ∨ bytes.val[0]! = 69#u8) :
    Bounded (Counted.header.read bytes) 160 := by
  have h6c : 1 + (120 + 2 * fictionet_core.Counted.addresses.Address.v6.cost) ≤ 160 := by
    cost_norm; omega
  unfold Counted.header.read
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun b _ => ?_
  cases b with
  | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    split
    · exact (header_read4_plain_work bytes hv45).mono (by omega)
    · exact (Work.Header.read6_work bytes).mono (by omega)
    · exact Bounded.pure_le _ _

/-! ## 4. Family-specific tight bounds (`header.read`, `may_be_told`, `flows.write`, `options.record`) -/

theorem header_read_non4_work (bytes : Slice U8)
    (hnon4 : bytes.length = 0 ∨ bytes.val[0]!.val / 16 ≠ 4) :
    Bounded (Counted.header.read bytes) 160 := by
  have h6c : 1 + (120 + 2 * fictionet_core.Counted.addresses.Address.v6.cost) ≤ 160 := by
    cost_norm; omega
  unfold Counted.header.read
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun b hb => ?_
  cases b with
  | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < bytes.length := by
      simp only [core.slice.Slice.is_empty, ok.injEq, decide_eq_false_iff_not] at hb
      scalar_tac
    have hne4 : bytes.val[0]!.val / 16 ≠ 4 := hnon4.resolve_left (by omega)
    refine Bounded.bind_lift fun b0 hb0 => ?_
    refine Bounded.bind_lift fun ver hver => ?_
    have hb0e : b0 = bytes.val[0]! := by
      obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 0#usize hpos)
      obtain rfl := Library.ok_inj (hb0.symm.trans hx)
      rw [hxe, ← getElem!_pos bytes.val (0#usize).val hpos, show (0#usize : Usize).val = 0 from rfl]
    have hverV : ver.val = bytes.val[0]!.val / 16 := by
      obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
      obtain rfl := Library.ok_inj (hver.symm.trans hy)
      rw [hyv, hb0e, Nat.shiftRight_eq_div_pow]; rfl
    have hne4u : ver ≠ 4#u8 := fun heq => hne4 (by rw [← hverV, heq]; rfl)
    split
    · exact absurd rfl hne4u
    · exact (Work.Header.read6_work bytes).mono (by omega)
    · exact Bounded.pure_le _ _

theorem header_may_be_told_v4_work (seen : header.Seen) (a : Array U8 4#usize)
    (hsrc : seen.source = .V4 a) :
    Bounded (Counted.header.may_be_told seen) 128 := by
  have hc : 1 + 2 * Work.Kinds.isUnicastCost + Counted.kinds.is_v4.cost +
      Counted.kinds.is_link_local.cost + Counted.header.ipv4_header_len.cost +
      Counted.header.asks_or_answers.cost ≤ 128 := by
    unfold Work.Kinds.isUnicastCost; cost_norm; omega
  unfold Counted.header.may_be_told
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Work.Kinds.is_unicast_work seen.source) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Work.Kinds.is_unicast_work seen.destination) (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (Counted.kinds.is_v4.bounded seen.source) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded seen.source) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · rw [hsrc]; dsimp only
      refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
      bound_ite
      · refine Bounded.bind_sub (Counted.header.ipv4_header_len.bounded seen.octets) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun _ _ => ?_
        exact Bounded.bind_sub (Counted.header.asks_or_answers.bounded _)
          (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      · exact Bounded.pure_le _ _

private theorem ipv6_fixed_none_of_v4 (p : Slice U8) (hv4 : p.length = 0 ∨ p.val[0]!.val / 16 = 4) :
    fictionet_proto_ip.ipv6.fixed p = ok none := by
  unfold fictionet_proto_ip.ipv6.fixed
  by_cases hlt : Slice.len p < fictionet_proto_ip.ipv6.HEADER
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have h40 : 40 ≤ p.length := by
      have : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by unfold fictionet_proto_ip.ipv6.HEADER; rfl
      scalar_tac
    have hpos : 0 < p.length := by omega
    have hne : p.val[0]!.val / 16 = 4 := hv4.resolve_left (by omega)
    obtain ⟨b0, hb0, hb0e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 0#usize hpos)
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    rw [hb0, Std.bind_ok, hv, Std.bind_ok]
    have hne6 : v ≠ 6#u8 := by
      intro h6
      have hv4' : v.val = 4 := by
        rw [hvv, hb0e, ← getElem!_pos p.val (0#usize).val hpos,
          show (0#usize : Usize).val = 0 from rfl, Nat.shiftRight_eq_div_pow]
        exact hne
      have : (6#u8 : U8).val = 6 := rfl
      rw [h6] at hv4'; omega
    simp [hne6]

theorem flows_upper_v4_work (p : Slice U8) (hv4 : p.length = 0 ∨ p.val[0]!.val / 16 = 4) :
    Bounded (Counted.flows.upper p) 70 := by
  have hc : 1 + fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
      max Counted.header.ipv4_header_len.cost 50 ≤ 70 := by cost_norm; omega
  unfold Counted.flows.upper
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.valid_v4_quote.bounded p)
    (fun b _ _ => ?_) (by omega)
  cases b with
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    bound_ite
    · exact Bounded.pure_le _ _
    · exact Bounded.bind_sub (Counted.header.ipv4_header_len.bounded p)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub (Work.FlowsIp.ipv6_fixed_tight p) (fun o c hr => ?_) (by omega)
    have hnat := (fictionet_proto_ip.Counted.ipv6.fixed.erase p o).mpr ⟨c, hr⟩
    obtain rfl : o = none := Library.ok_inj (hnat.symm.trans (ipv6_fixed_none_of_v4 p hv4))
    exact Bounded.pure_le _ _

theorem flows_speaker_v4_work (p : Slice U8) (hv4 : p.length = 0 ∨ p.val[0]!.val / 16 = 4) :
    Bounded (Counted.flows.speaker p) 160 := by
  have hqc : Counted.flows.quote_of.cost ≤ 15 := by cost_norm; omega
  unfold Counted.flows.speaker
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (flows_upper_v4_work p hv4) (fun u _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Counted.flows.quote_of.bounded p u) (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some at_ =>
    dsimp only
    bound_ite
    · rename_i hlt
      have hlt' : at_.val < p.length := by scalar_tac
      have hpos : 0 < p.length := by omega
      have hp0 : p.val[0]!.val / 16 = 4 := hv4.resolve_left (by omega)
      refine Bounded.bind_lift fun b1 hb1 => Bounded.bind_lift fun v1 hv1 =>
        Bounded.bind_lift fun b2 hb2 => Bounded.bind_lift fun v2 hv2 => ?_
      bound_ite
      · exact Bounded.pure_le _ _
      · rename_i heqv
        refine Bounded.bind_lift fun s hs => ?_
        have hs4 : s.length = 0 ∨ s.val[0]!.val / 16 = 4 := by
          right
          have hsl : s.val = p.val.drop at_.val := by
            simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hs
            split at hs
            · obtain rfl := Library.ok_inj hs; simp
            · simp at hs
          have h1 : b1 = p.val[at_.val]! := by
            obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec p at_ hlt')
            obtain rfl := Library.ok_inj (hb1.symm.trans hx); rw [hxe, getElem!_pos p.val at_.val hlt']
          have h2 : b2 = p.val[0]! := by
            obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec p 0#usize hpos)
            obtain rfl := Library.ok_inj (hb2.symm.trans hx)
            rw [hxe, ← getElem!_pos p.val (0#usize).val hpos, show (0#usize : Usize).val = 0 from rfl]
          have hv1v : v1.val = p.val[at_.val]!.val / 16 := by
            obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b1) (y := 4#i32) (by decide) (by decide))
            obtain rfl := Library.ok_inj (hv1.symm.trans hy); rw [hyv, h1, Nat.shiftRight_eq_div_pow]; rfl
          have hv2v : v2.val = p.val[0]!.val / 16 := by
            obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b2) (y := 4#i32) (by decide) (by decide))
            obtain rfl := Library.ok_inj (hv2.symm.trans hy); rw [hyv, h2, Nat.shiftRight_eq_div_pow]; rfl
          have hveq : v1 = v2 := by
            simp only [bne_iff_ne, ne_eq, not_not] at heqv; exact heqv
          have hs0 : s.val[0]! = p.val[at_.val]! := by
            simp only [hsl, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
          rw [hs0, ← hv1v, hveq, hv2v]; exact hp0
        exact Bounded.bind_sub (flows_upper_v4_work s hs4) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    · rename_i hge
      refine Bounded.bind_lift fun s hs => ?_
      have hs0 : s.length = 0 := by
        have hlen := _root_.Counted.len_index_range_from hs
        dsimp only at hlen
        have : p.length ≤ at_.val := by scalar_tac
        omega
      exact Bounded.bind_sub (flows_upper_v4_work s (Or.inl hs0)) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

end RouterProofs.Top

import LinkLayer.Effect.CachedLink
import LinkLayer.Effect.Destination
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Lemmas.StationSend.DestinationSlot
import LinkLayer.Effect.EtherType
import LinkLayer.Effect.Header
import LinkLayer.Effect.Constants
import LinkLayer.Effect.WrapResolved
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend
import Library

/-! # Without hint coherence the old `wrap_sends` is false

`wrap_sends_needs_coherent_hint`: an arbitrary translated `Link` with an
empty ARP cache and a fabricated live hint for the limited broadcast address
(`255.255.255.255`) satisfies every premise of the original `wrap_sends`
statement (the `cache` premise holds vacuously for the empty RFC 826 table),
takes `Link::cached_link` before the limited-broadcast test, writes the
fabricated unicast hardware address, and falsifies `Eth.SendsIpv4`. So
`LinkStationSend.wrap_sends` takes the `hint_ok` premise
`NeighbourCacheCoherent` gives (`Hint/Coherent.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkLayerArp

/-! ## Part 1: Concrete counterexample without hint coherence -/

/-- A fabricated unicast destination MAC distinct from Ethernet broadcast. -/
def fabricatedMac : Std.Array U8 6#usize :=
  Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8]

/-- The limited IPv4 broadcast address `255.255.255.255`. -/
def limitedBroadcastV4 : Std.Array U8 4#usize :=
  Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8]

/-- A frame request to `255.255.255.255` with a 46-octet IPv4 payload. -/
def toLimitedBroadcast : fictionet_interface_packets.Frame U32 :=
  { next_hop := .V4 limitedBroadcastV4, bytes := 46#u32, tos := 0#u8 }

/-- A dummy ChaCha20 stream state never read by the IPv4 send path. -/
private def dummyStream : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 :=
  { generator := ()
    seed := Std.Array.repeat 32#usize 0#u8
    counter := 0#u64
    block := Std.Array.repeat 64#usize 0#u8
    used := 64#usize }

/-- An unreachable `LinkMemory.owned.State`: empty ARP table without a place, zero `neighbours_used`, and a
fabricated live hint pointing `255.255.255.255` at `fabricatedMac`. -/
def fabricatedHintLink : LinkMemory.owned.State :=
  { medium := .Ethernet
    receive_limit := core.num.Usize.MAX
    device_mtu := 1500#u32
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    ipv4_broadcasts := Std.Array.repeat 4#usize 0#u32
    broadcasts_capacity := 4#usize
    broadcasts_len := 0#usize
    neighbours := alloc.vec.Vec.from [] (Nat.zero_le _)
    neighbours_used := 0#usize
    neighbour_hint :=
      { NeighbourHint.EMPTY with
        «at» := 0#usize
        address := core.num.U32.MAX
        link := fabricatedMac
        «until» := 1#u64 }
    keep_ms := 60000#u64
    unreachable_ms := 3000#u64
    nd :=
      { own := Std.Array.repeat 4#usize nd.NO_OWN
        own_len := 0#usize
        cache := alloc.vec.Vec.from [] (Nat.zero_le _)
        routers := Std.Array.repeat 2#usize nd.NO_ROUTER6
        base_reachable_ms := 30000#u64
        reachable_ms := 30000#u64
        retrans_ms := 1000#u64
        cur_hop_limit := 0#u8
        link_mtu := 1500#u32
        router_told := 0#u128
        router_next := 0#usize
        dad_transmits := 1#u8
        solicitations := 0#u8
        solicit_at := core.num.U64.MAX
        random := dummyStream
        nonces := dummyStream
        generation := 0#u64
        dests := Std.Array.repeat 8#usize nd.NO_DEST6
        enabled := .No
        enabled_at := 0#u64
        rs_delay := 0#u64
        last_rs := .Never
        ns_unheld := unheld.Unheld.NONE
        dest_next := 0#usize }
    owed := Std.Array.repeat 8#usize NOTHING_OWED
    owed_start := 0#usize
    owed_len := 0#usize
    owed_up := alloc.vec.Vec.from [] (Nat.zero_le _)
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    upward_notices := 0#usize
    now := 0#u64
    due := core.num.U64.MAX
    arp_due := core.num.U64.MAX
    deferred := .Never
    last_deferral := .Never
    prior_deferral := .Never }

/-- Empty neighbour cache slice held by `fabricatedHintLink`. -/
def emptyNeighboursSlice : Slice Neighbour :=
  Slice.from [] (Nat.zero_le _)

/-- A 60-octet zeroed transmit buffer (14-octet Ethernet header + 46-octet payload). -/
def zeroFrameBuf : Slice U8 :=
  Slice.from (List.replicate 60 0#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- Station metadata matching `fabricatedHintLink.address`. -/
def fabricatedStation : _root_.Link.Arp.Station :=
  ⟨_root_.Link.Arp.hrdEthernet, fabricatedHintLink.address.val.map _root_.Link.ofWire, []⟩

private theorem limitedBroadcast_from_be_bytes :
    core.num.U32.from_be_bytes limitedBroadcastV4 = core.num.U32.MAX := by
  decide

private theorem fabricated_cached_link :
    Link.cached_link LinkMemory.owned.mem fabricatedHintLink core.num.U32.MAX 0#u64 = ok (some fabricatedMac) := by
  rw [cached_link_eq]
  have hgt : (0#u64 : U64) < (1#u64 : U64) := by decide
  simp [fabricatedHintLink, hgt]

private theorem fabricated_destination_slot :
    Link.destination_slot LinkMemory.owned.mem fabricatedHintLink (.V4 limitedBroadcastV4) =
      ok (some fabricatedMac, core.num.Usize.MAX) := by
  apply destination_slot_v4_cached
  · rw [limitedBroadcast_from_be_bytes, link_local_broadcast_eq]
    decide
  · rw [limitedBroadcast_from_be_bytes]
    exact fabricated_cached_link

private theorem fabricated_destination :
    Link.destination LinkMemory.owned.mem fabricatedHintLink (.V4 limitedBroadcastV4) = ok (some fabricatedMac) := by
  exact (destination_effect LinkMemory.owned.mem _ _ _).mpr ⟨_, fabricated_destination_slot⟩

private theorem fabricated_destination_for_send :
    Link.destination_for_send LinkMemory.owned.mem fabricatedHintLink (.V4 limitedBroadcastV4) =
      ok (some fabricatedMac, fabricatedHintLink) := by
  exact destination_for_send_of_run LinkMemory.owned.mem (.kept fabricated_destination_slot rfl)

/-- Without hint coherence, the old `wrap_sends` theorem statement is false,
field by field: `fabricatedHintLink` has an empty ARP cache (so the old
`cache` premise holds vacuously for the empty RFC 826 table `[]`) and a
fabricated live hint for the limited broadcast address `255.255.255.255`.
Both `header` and `wrap` take `cached_link` before the limited-broadcast
test, emitting `fabricatedMac` instead of `ff:ff:ff:ff:ff:ff`, which
`Eth.SendsIpv4` rejects. -/
structure WrapSendsNeedsCoherentHint : Prop where
  /-- The ARP cache the link reads is empty. -/
  neighbours_empty :
    LinkMemory.owned.mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref fabricatedHintLink.neighbours =
      ok emptyNeighboursSlice
  ethernet : fabricatedHintLink.medium = .Ethernet
  hop : toLimitedBroadcast.next_hop = .V4 limitedBroadcastV4
  /-- `header` answers a frame to send now. -/
  header :
    LinkEffect.headerAnswer LinkMemory.owned.mem fabricatedHintLink
      toLimitedBroadcast = ok (.Now ⟨HEADER, (), MIN_FRAME⟩)
  room : HEADER.val ≤ zeroFrameBuf.length
  frame_max : zeroFrameBuf.length ≤ 1514
  station_hrd : fabricatedStation.hrd = _root_.Link.Arp.hrdEthernet
  station_hw : fabricatedStation.hw = fabricatedHintLink.address.val.map _root_.Link.ofWire
  /-- The link's own address is individual. -/
  address_individual : (fabricatedHintLink.address.val.getD 0 0#u8).val % 2 = 0
  /-- The old `cache` premise holds, vacuously. -/
  cache :
    ∀ n ∈ emptyNeighboursSlice.val, n.kept = .Resolved → fabricatedHintLink.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨_root_.Link.Eth.etherTypeIPv4, b.val.map _root_.Link.ofWire,
          n.link.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Entry) ∈ ([] : _root_.Link.Arp.Table)
  /-- `wrap` writes the fabricated hardware address. -/
  wraps_fabricated :
    ∃ out',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap LinkMemory.owned.mem fabricatedHintLink
        0#u64 toLimitedBroadcast zeroFrameBuf = ok (fabricatedHintLink, out') ∧
      out'.val.take 6 = fabricatedMac.val
  /-- What `wrap` writes is not a frame `Eth.SendsIpv4` allows. -/
  not_sends :
    ¬ ∃ s' out',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap LinkMemory.owned.mem fabricatedHintLink
        0#u64 toLimitedBroadcast zeroFrameBuf = ok (s', out') ∧
      _root_.Link.Eth.SendsIpv4 fabricatedStation []
        ⟨limitedBroadcastV4.val.map _root_.Link.ofWire,
          (zeroFrameBuf.val.drop 14).map _root_.Link.ofWire, toLimitedBroadcast.tos.val⟩
        (.frame (out'.val.map _root_.Link.ofWire ++
          List.replicate (MIN_FRAME.val - zeroFrameBuf.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map _root_.Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧
                address ∈ fabricatedHintLink.ipv4_broadcasts.val.take fabricatedHintLink.broadcasts_len.val)

/-- **Without hint coherence the old `wrap_sends` statement is false**
(`WrapSendsNeedsCoherentHint`, field by field). -/
theorem wrap_sends_needs_coherent_hint : WrapSendsNeedsCoherentHint := by
  have hroom : HEADER.val ≤ zeroFrameBuf.length := by rw [LinkEffect.header_eq]; simp [zeroFrameBuf]
  have hroom14 : 14 ≤ zeroFrameBuf.length := by simp [zeroFrameBuf]
  obtain ⟨out', ew, hw'⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec zeroFrameBuf fabricatedMac fabricatedHintLink.address IPV4 hroom14)
  have hwrap :
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap LinkMemory.owned.mem fabricatedHintLink
        0#u64 toLimitedBroadcast zeroFrameBuf = ok (fabricatedHintLink, out') := by
    rw [LinkStationSend.wrap_eth LinkMemory.owned.mem fabricatedHintLink 0#u64 toLimitedBroadcast zeroFrameBuf
      limitedBroadcastV4 rfl rfl, fabricated_destination_for_send, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    exact wrap_resolved_of_run LinkMemory.owned.mem (.v4 (k := IPV4) rfl rfl (ether_type_eq _) ew)
  have htake6 : out'.val.take 6 = fabricatedMac.val := by
    rw [hw']
    have h6 : fabricatedMac.val.length = 6 := fabricatedMac.property
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  refine { neighbours_empty := rfl, ethernet := rfl, hop := rfl, header := ?_, room := hroom,
            frame_max := by simp [zeroFrameBuf], station_hrd := rfl, station_hw := rfl,
            address_individual := by decide, cache := ?_, wraps_fabricated := ⟨out', hwrap, htake6⟩,
            not_sends := ?_ }
  · exact (LinkEffect.header_effect LinkMemory.owned.mem fabricatedHintLink toLimitedBroadcast _).mpr
      (.v4 (by simp [toLimitedBroadcast, LinkEffect.sendMtu, fabricatedHintLink]) rfl rfl
        (.resolved fabricated_destination))
  · exact fun n member => absurd member List.not_mem_nil
  · rintro ⟨s', out1, hwr1, hsends⟩
    rw [hwrap, ok.injEq, Prod.mk.injEq] at hwr1
    obtain ⟨rfl, rfl⟩ := hwr1
    obtain ⟨-, dst, src, hsends⟩ := hsends
    obtain ⟨-, hdest, encoded⟩ := hsends
    obtain ⟨pad, -, hwire⟩ := encoded.2.2
    have hdst_bytes : dst.toList = fabricatedMac.val.map _root_.Link.ofWire := by
      have h6 := congrArg (List.take 6) hwire
      have hlen_dst : dst.toList.length = 6 := by simp
      have hpad0 : MIN_FRAME.val - zeroFrameBuf.length = 0 := by
        rw [LinkEffect.min_frame_eq]; simp [zeroFrameBuf]
      simp only [hpad0, List.replicate_zero, List.append_nil, _root_.Link.Eth.Client.data] at h6
      have hlhs : (out'.val.map _root_.Link.ofWire).take 6 = fabricatedMac.val.map _root_.Link.ofWire := by
        rw [← List.map_take, htake6]
      have hrhs : (_root_.Link.Eth.header ⟨dst, src, none,
          .typed _root_.Link.Eth.etherTypeIPv4 ((zeroFrameBuf.val.drop 14).map _root_.Link.ofWire)⟩ ++
          (zeroFrameBuf.val.drop 14).map _root_.Link.ofWire ++ pad).take 6 = dst.toList := by
        simp only [_root_.Link.Eth.header, List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [hlhs, hrhs] at h6
      exact h6.symm
    rcases hdest with ⟨e, he, -⟩ | ⟨-, hbc⟩ | ⟨a0, a1, a2, hmulti⟩
    · cases he
    · subst hbc
      have h0 := congrArg (fun l => l[0]?) hdst_bytes
      simp [_root_.Link.Eth.broadcast, fabricatedMac, Array.make, _root_.Link.ofWire] at h0
      exact absurd h0 (by decide)
    · obtain ⟨a3, hbytes, hmcast, -⟩ := hmulti
      have h0 := congrArg (fun l => l[0]?) hbytes
      simp only [limitedBroadcastV4, Array.make, Array.from_val, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.some.injEq] at h0
      have hval : a0.toNat = 255 := by rw [← h0]; rfl
      rw [hval] at hmcast
      exact absurd hmcast (by decide)

end LinkLayerArp

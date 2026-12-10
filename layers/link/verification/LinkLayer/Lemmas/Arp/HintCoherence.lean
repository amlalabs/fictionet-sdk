import LinkLayer.Effect.Arp
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Header
import LinkLayer.Effect.Learn
import LinkLayer.Effect.New
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import Library

/-! # IPv4 neighbour-hint coherence: necessity, establishment, and preservation

This file supplies the concrete counterexample witness and reachable-state
machinery for the cached IPv4 neighbour hint (`Link.neighbour_hint`) and active
prefix bound (`Link.neighbours_used`):

1. `wrap_sends_needs_coherent_hint`: an arbitrary translated `Link` with an
   empty ARP cache and a fabricated live hint for the limited broadcast address
   (`255.255.255.255`) satisfies every premise of the original `wrap_sends`
   statement (the `cache` premise holds vacuously for the empty RFC 826 table),
   takes `Link::cached_link` before the limited-broadcast test, writes the
   fabricated unicast hardware address, and falsifies `Eth.SendsIpv4`.
2. `NeighbourCacheCoherent` / `LinkCoherent`: the minimal reachable-state
   invariant linking `neighbours_used` and `neighbour_hint` to the neighbour
   slice, directly implying the single added `hint_ok` premise of
   `LinkStationSend.wrap_sends`.
3. Machine-checked establishment (`link_new_coherent`) and unconditional
   preservation across direct, ARP, eviction, expiry, directed-broadcast
   reconfiguration, mutable slice access, and send-path public entry points. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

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

/-- An unreachable `ArrayLink`: empty ARP cache, zero `neighbours_used`, and a
fabricated live hint pointing `255.255.255.255` at `fabricatedMac`. -/
def fabricatedHintLink : ArrayLink :=
  { medium := .Ethernet
    receive_limit := core.num.Usize.MAX
    device_mtu := 1500#u32
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    ipv4_broadcasts := Std.Array.repeat 4#usize 0#u32
    broadcasts_capacity := 4#usize
    broadcasts_len := 0#usize
    neighbours := Std.Array.repeat 8#usize NO_NEIGHBOUR
    neighbours_used := 0#usize
    neighbour_hint :=
      { «at» := 0#usize
        address := core.num.U32.MAX
        link := fabricatedMac
        «until» := 1#u64 }
    keep_ms := 60000#u64
    unreachable_ms := 3000#u64
    nd :=
      { own := Std.Array.repeat 4#usize nd.NO_OWN
        own_len := 0#usize
        cache := Std.Array.repeat 8#usize nd.NO_NEIGHBOUR6
        routers := Std.Array.repeat 2#usize nd.NO_ROUTER6
        base_reachable_ms := 30000#u64
        reachable_ms := 30000#u64
        retrans_ms := 1000#u64
        cur_hop_limit := 0#u8
        link_mtu := 1500#u32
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
        ns_unheld := .Never
        dest_next := 0#usize }
    owed := Std.Array.repeat 8#usize NOTHING_OWED
    owed_start := 0#usize
    owed_len := 0#usize
    owed_up := Std.Array.repeat 32#usize NOTHING_UP
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    upward_notices := 16#usize
    now := 0#u64
    due := core.num.U64.MAX
    arp_due := core.num.U64.MAX
    deferred := .Never
    last_deferral := .Never
    prior_deferral := .Never }

/-- Empty neighbour cache slice held by `fabricatedHintLink`. -/
def emptyNeighboursSlice : Slice Neighbour :=
  Slice.from (Std.Array.repeat 8#usize NO_NEIGHBOUR).val (by scalar_tac)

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
    Link.cached_link Mem fabricatedHintLink core.num.U32.MAX 0#u64 = ok (some fabricatedMac) := by
  unfold Link.cached_link
  have hgt : (0#u64 : U64) < (1#u64 : U64) := by decide
  simp [fabricatedHintLink, hgt]

private theorem fabricated_destination_slot :
    Link.destination_slot Mem fabricatedHintLink (.V4 limitedBroadcastV4) =
      ok (some fabricatedMac, core.num.Usize.MAX) := by
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok, limitedBroadcast_from_be_bytes]
  have hnow : fabricatedHintLink.now = 0#u64 := rfl
  rw [hnow, fabricated_cached_link, Std.bind_ok]

private theorem fabricated_destination :
    Link.destination Mem fabricatedHintLink (.V4 limitedBroadcastV4) = ok (some fabricatedMac) := by
  unfold Link.destination
  rw [fabricated_destination_slot, Std.bind_ok]
  rfl

private theorem fabricated_destination_for_send :
    Link.destination_for_send Mem fabricatedHintLink (.V4 limitedBroadcastV4) =
      ok (some fabricatedMac, fabricatedHintLink) := by
  unfold Link.destination_for_send
  rw [fabricated_destination_slot, Std.bind_ok]
  simp

/-- Without hint coherence, the old `wrap_sends` theorem statement is false:
`fabricatedHintLink` has an empty ARP cache (so the old `cache` premise holds
vacuously for the empty RFC 826 table `[]`) and a fabricated live hint for the
limited broadcast address `255.255.255.255`. Both `header` and `wrap` take
`cached_link` before the limited-broadcast test, emitting `fabricatedMac`
instead of `ff:ff:ff:ff:ff:ff`, which `Eth.SendsIpv4` rejects. -/
theorem wrap_sends_needs_coherent_hint :
    Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref fabricatedHintLink.neighbours =
      ok emptyNeighboursSlice ∧
    fabricatedHintLink.medium = .Ethernet ∧
    toLimitedBroadcast.next_hop = .V4 limitedBroadcastV4 ∧
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem fabricatedHintLink
      toLimitedBroadcast = ok (.Now ⟨HEADER, (), MIN_FRAME⟩) ∧
    HEADER.val ≤ zeroFrameBuf.length ∧
    zeroFrameBuf.length ≤ 1514 ∧
    fabricatedStation.hrd = _root_.Link.Arp.hrdEthernet ∧
    fabricatedStation.hw = fabricatedHintLink.address.val.map _root_.Link.ofWire ∧
    (fabricatedHintLink.address.val.getD 0 0#u8).val % 2 = 0 ∧
    (∀ n ∈ emptyNeighboursSlice.val, n.kept = .Resolved → fabricatedHintLink.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨_root_.Link.Eth.etherTypeIPv4, b.val.map _root_.Link.ofWire,
          n.link.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Entry) ∈ ([] : _root_.Link.Arp.Table)) ∧
    (∃ out',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem fabricatedHintLink
        0#u64 toLimitedBroadcast zeroFrameBuf = ok (fabricatedHintLink, out') ∧
      out'.val.take 6 = fabricatedMac.val) ∧
    ¬ ∃ s' out',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem fabricatedHintLink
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
                address ∈ fabricatedHintLink.ipv4_broadcasts.val.take fabricatedHintLink.broadcasts_len.val) := by
  have hroom : HEADER.val ≤ zeroFrameBuf.length := by simp [HEADER, zeroFrameBuf]
  have hroom14 : 14 ≤ zeroFrameBuf.length := by simp [zeroFrameBuf]
  obtain ⟨out', ew, hw'⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec zeroFrameBuf fabricatedMac fabricatedHintLink.address IPV4 hroom14)
  have hwrap :
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem fabricatedHintLink
        0#u64 toLimitedBroadcast zeroFrameBuf = ok (fabricatedHintLink, out') := by
    rw [LinkStationSend.wrap_eth Mem fabricatedHintLink 0#u64 toLimitedBroadcast zeroFrameBuf
      limitedBroadcastV4 rfl rfl, fabricated_destination_for_send, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    unfold Link.wrap_resolved
    rw [Machines.call_time_eq, Std.bind_ok]
    have hmed : fabricatedHintLink.medium = .Ethernet := rfl
    have hhop : toLimitedBroadcast.next_hop = .V4 limitedBroadcastV4 := rfl
    rw [hmed]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hhop,
      ether_type, ew]
    rfl
  have htake6 : out'.val.take 6 = fabricatedMac.val := by
    rw [hw']
    have h6 : fabricatedMac.val.length = 6 := fabricatedMac.property
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  refine ⟨rfl, rfl, rfl, ?_, hroom, by simp [zeroFrameBuf], rfl, rfl, by decide, ?_,
    ⟨out', hwrap, htake6⟩, ?_⟩
  · exact (LinkEffect.header_effect Mem fabricatedHintLink toLimitedBroadcast _).mpr
      (.v4 (by simp [toLimitedBroadcast, LinkEffect.sendMtu, fabricatedHintLink]) rfl rfl
        (.resolved fabricated_destination (LinkEffect.stale_v4 Mem fabricatedHintLink limitedBroadcastV4)))
  · intro n hn hres
    change n ∈ List.replicate 8 NO_NEIGHBOUR at hn
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
    simp [NO_NEIGHBOUR] at hres
  · rintro ⟨s', out1, hwr1, hsends⟩
    rw [hwrap, ok.injEq, Prod.mk.injEq] at hwr1
    obtain ⟨rfl, rfl⟩ := hwr1
    obtain ⟨-, dst, src, -, hdest, encoded⟩ := hsends
    obtain ⟨pad, -, hwire⟩ := encoded.2.2
    have hdst_bytes : dst.toList = fabricatedMac.val.map _root_.Link.ofWire := by
      have h6 := congrArg (List.take 6) hwire
      have hlen_dst : dst.toList.length = 6 := by simp
      have hpad0 : MIN_FRAME.val - zeroFrameBuf.length = 0 := by simp [MIN_FRAME, zeroFrameBuf]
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
    rcases hdest with ⟨e, he, -⟩ | ⟨-, hbc⟩ | ⟨a0, a1, a2, a3, hbytes, hmcast, -⟩
    · cases he
    · subst hbc
      have h0 := congrArg (fun l => l[0]?) hdst_bytes
      simp [_root_.Link.Eth.broadcast, fabricatedMac, Array.make, _root_.Link.ofWire] at h0
      exact absurd h0 (by decide)
    · have h0 := congrArg (fun l => l[0]?) hbytes
      simp only [limitedBroadcastV4, Array.make, Array.from_val, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.some.injEq] at h0
      have hval : a0.toNat = 255 := by rw [← h0]; rfl
      rw [hval] at hmcast
      exact absurd hmcast (by decide)

/-! ## Part 2: Minimal reachable-state coherence invariant -/

/-- Minimal reachable-state coherence of `Link.neighbours_used` and
`Link.neighbour_hint` against the neighbour slice `v`:

1. `used_le`: `neighbours_used ≤ v.length`.
2. `tail_empty`: every slot at or beyond `neighbours_used` is `NO_NEIGHBOUR`
   (`kept = Empty ∧ until = 0`).
3. `hint_valid`: whenever `neighbour_hint.until ≠ 0`, `neighbour_hint.at` lies
   below `neighbours_used` and matches a `Resolved` row in `v`. -/
structure NeighbourCacheCoherent
    {M A N O N6 R6 D6 Ow OU : Type}
    (s : Link M A N O N6 R6 D6 Ow OU) (v : Slice Neighbour) : Prop where
  used_le : s.neighbours_used.val ≤ v.length
  tail_empty : ∀ j, s.neighbours_used.val ≤ j → j < v.length →
    ∀ n, v.val[j]? = some n → n.kept = .Empty ∧ n.until = 0#u64
  hint_valid : s.neighbour_hint.until ≠ 0#u64 →
    s.neighbour_hint.at.val < s.neighbours_used.val ∧
    ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧
      n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
      n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until

/-- `NeighbourCacheCoherent` specialized to `ArrayLink`. -/
abbrev LinkCoherent (s : ArrayLink) : Prop :=
  NeighbourCacheCoherent s s.neighbours.to_slice

/-- `NeighbourCacheCoherent` directly discharges the single added `hint_ok`
premise of `LinkStationSend.wrap_sends`. -/
theorem NeighbourCacheCoherent.hint_ok
    {M A N O N6 R6 D6 Ow OU : Type}
    {s : Link M A N O N6 R6 D6 Ow OU} {v : Slice Neighbour}
    (coh : NeighbourCacheCoherent s v) :
    s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until :=
  fun hnz => (coh.hint_valid hnz).2

/-- `StateInv` implies `LinkCoherent`. -/
theorem LinkCoherent.of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : LinkCoherent s where
  used_le := by
    simp only [Slice.length, Array.val_to_slice, s.neighbours.property]
    exact inv.nb_used_bound.1
  tail_empty := fun j hge hlt n hn => by
    simp only [Slice.length, Array.val_to_slice, s.neighbours.property] at hlt
    simp only [Array.val_to_slice] at hn
    exact inv.nb_used_bound.2 j hge hlt n hn
  hint_valid := fun hnz => by
    obtain ⟨hlt, n, hget, hres, hna, hnl, hnu⟩ := inv.nb_hint_valid hnz
    exact ⟨hlt, n, by simpa [Array.val_to_slice] using hget, hres, hna, hnl, hnu⟩

/-- Predicate stating that an operation left the ARP cache and its hint/prefix
metadata untouched. -/
def ArpCacheUnchanged (s s' : ArrayLink) : Prop :=
  s'.neighbours = s.neighbours ∧
  s'.neighbours_used = s.neighbours_used ∧
  s'.neighbour_hint = s.neighbour_hint

theorem ArpCacheUnchanged.refl (s : ArrayLink) : ArpCacheUnchanged s s :=
  ⟨rfl, rfl, rfl⟩

theorem ArpCacheUnchanged.trans {s1 s2 s3 : ArrayLink}
    (h1 : ArpCacheUnchanged s1 s2) (h2 : ArpCacheUnchanged s2 s3) :
    ArpCacheUnchanged s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem LinkCoherent.of_unchanged {s s' : ArrayLink}
    (coh : LinkCoherent s) (h : ArpCacheUnchanged s s') : LinkCoherent s' where
  used_le := by rw [h.1, h.2.1]; exact coh.used_le
  tail_empty := by rw [h.1, h.2.1]; exact coh.tail_empty
  hint_valid := by rw [h.1, h.2.1, h.2.2]; exact coh.hint_valid

private theorem slice_len_8 (s : ArrayLink) : s.neighbours.to_slice.length = 8 := by
  simp [Slice.length, Array.val_to_slice, s.neighbours.property]

private theorem slice_getElem_eq_array (s : ArrayLink) (i : Nat) :
    s.neighbours.to_slice.val[i]? = s.neighbours.val[i]? := by
  simp [Array.val_to_slice]

/-! ## Part 3: Establishment by `Link::new` -/

/-- `Link::new` establishes `LinkCoherent` for every constructed link. -/
theorem link_new_coherent (config : memory.Config) (arenas : ArrayArenas)
    (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (deviceMtu : U32) (s : ArrayLink)
    (h : Link.new Mem config arenas medium address sources deviceMtu = ok (some s)) :
    LinkCoherent s := by
  match (link_new_effect Mem config arenas medium address sources deviceMtu (some s)).mp h with
  | .created (nbFilled := nbFilled) (nbMut := nbMut) (nbFill := nbFill) (fields := fields) .. =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at nbMut
    obtain ⟨rfl, rfl⟩ := nbMut
    have hfill : nbFilled.val = List.replicate 8 NO_NEIGHBOUR := by
      obtain ⟨sFilled, hsFilled, -, hmem_f⟩ := LinkStationSend.ok_of_spec
        (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone
          arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
      rw [hsFilled, ok.injEq] at nbFill
      subst nbFill
      have hlen8 : arenas.neighbours.to_slice.length = 8 := by
        simp [Slice.length, Array.val_to_slice, arenas.neighbours.property]
      simpa [hlen8] using hmem_f
    have hnb_val : s.neighbours.val = List.replicate 8 NO_NEIGHBOUR := by
      rw [fields.neighboursEq]
      exact arrayMutBack_val arenas.neighbours nbFilled (by rw [hfill]; rfl) |>.trans hfill
    refine ⟨?_, ?_, ?_⟩
    · rw [fields.neighboursUsedEq, slice_len_8]; decide
    · intro j _ _ n hn
      rw [slice_getElem_eq_array, hnb_val] at hn
      have hmem := List.mem_of_getElem? hn
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
      exact ⟨by unfold NO_NEIGHBOUR; rfl, by unfold NO_NEIGHBOUR; rfl⟩
    · intro hnz
      rw [fields.neighbourHintEq] at hnz
      exact absurd (by unfold NeighbourHint.EMPTY; rfl) hnz

/-! ## Part 4: Preservation across neighbour-mutating public entry points -/

private theorem trim_neighbours_loop_preserves {s : ArrayLink} {i iFinal : Usize}
    (hloop : TrimNeighboursLoopRun s.neighbours.to_slice i iFinal)
    (hi_le : i.val ≤ 8)
    (htail : ∀ j, i.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < i.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    iFinal.val ≤ 8 ∧
    (∀ j, iFinal.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64) ∧
    (s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < iFinal.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) := by
  induction hloop with
  | zero => exact ⟨hi_le, htail, hhint⟩
  | stopNonEmpty _ _ _ _ => exact ⟨hi_le, htail, hhint⟩
  | stopCooldown _ _ _ _ _ => exact ⟨hi_le, htail, hhint⟩
  | @step i iPrev iFinal last nz sub read empty untilZero rest ih =>
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun hz => nz (UScalar.eq_of_val_eq hz)
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hv, ok.injEq] at sub
    subst sub
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hip_val : v.val = i.val - 1 := by omega
    have hread_get : s.neighbours.val[v.val]? = some last :=
      (LinkLayerResCap.slice_index_ok_bounds s.neighbours v last read).2
    refine ih (by omega) ?_ ?_
    · intro j hj_ge hj8 n hn
      by_cases hje : j = v.val
      · subst hje
        rw [hread_get] at hn
        cases hn
        exact ⟨empty, untilZero⟩
      · exact htail j (by omega) hj8 n hn
    · intro hnz
      obtain ⟨hlt, n, hget, hres, hna, hnl, hnu⟩ := hhint hnz
      have hne : s.neighbour_hint.at.val ≠ v.val := by
        intro heq
        rw [heq, hread_get] at hget
        cases hget
        rw [empty] at hres
        cases hres
      exact ⟨by omega, n, hget, hres, hna, hnl, hnu⟩

private theorem set_ipv4_broadcasts_loop_preserves {cur final : ArrayLink} {at_ : Usize}
    (hloop : SetIpv4BroadcastsLoopRun Mem cur at_ final)
    (coh : LinkCoherent cur) :
    LinkCoherent final := by
  induction hloop with
  | done _ => exact coh
  | @clear cur mid final at_ atNext s sMut sUpd back entry hlt href hidx _ hforget hmut hupd _ rest ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut cur.neighbours = ok (sMut, back) at hmut
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut
    obtain ⟨rfl, rfl⟩ := hmut
    have hat_lt8 : at_.val < 8 := by
      have h1 : at_.val < cur.neighbours_used.val := hlt
      have h2 := coh.used_le
      rw [slice_len_8] at h2
      omega
    obtain ⟨sUpd', hupd', hupd_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec cur.neighbours.to_slice at_ NO_NEIGHBOUR
        (by rw [slice_len_8]; exact hat_lt8))
    rw [hupd', ok.injEq] at hupd
    subst hupd
    have hbuf : sUpd'.val = cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      rw [hupd_eq, slice_set_val, Array.val_to_slice]
    have hnb_val : (arrayMutBack cur.neighbours sUpd').val =
        cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      rw [arrayMutBack_val cur.neighbours sUpd' (by rw [hbuf, List.length_set, cur.neighbours.property]), hbuf]
    apply ih
    dsimp only [forgottenHintLink]
    refine ⟨?_, ?_, ?_⟩
    · rw [slice_len_8]
      have h2 := coh.used_le
      rw [slice_len_8] at h2
      exact h2
    · intro j hj_ge hj8 n hn
      dsimp only at hj_ge
      rw [slice_len_8] at hj8
      rw [slice_getElem_eq_array] at hn
      change (arrayMutBack cur.neighbours sUpd').val[j]? = some n at hn
      rw [hnb_val] at hn
      have h1 : at_.val < cur.neighbours_used.val := hlt
      have hne : at_.val ≠ j := by omega
      rw [List.getElem?_set_ne hne] at hn
      exact coh.tail_empty j hj_ge (by rw [slice_len_8]; exact hj8) n
        (by rw [slice_getElem_eq_array]; exact hn)
    · intro hnz
      change (forgottenHint cur.neighbour_hint at_).until ≠ 0#u64 at hnz
      unfold forgottenHint at hnz
      by_cases hsame : cur.neighbour_hint.at = at_
      · rw [ite_eq_left hsame] at hnz
        exact absurd rfl hnz
      · rw [ite_eq_right hsame] at hnz
        obtain ⟨hlt_u, n, hget, hres, hna, hnl, hnu⟩ := coh.hint_valid hnz
        have hne : at_.val ≠ cur.neighbour_hint.at.val := fun heq =>
          hsame (UScalar.eq_of_val_eq heq.symm)
        have hfg : forgottenHint cur.neighbour_hint at_ = cur.neighbour_hint := by
          unfold forgottenHint; rw [ite_eq_right hsame]
        dsimp only
        rw [hfg]
        refine ⟨hlt_u, n, ?_, hres, hna, hnl, hnu⟩
        rw [Array.val_to_slice, hnb_val, List.getElem?_set_ne hne]
        simpa [Array.val_to_slice] using hget
  | keep _ _ _ _ _ _ ih => exact ih coh

/-- Directed-broadcast reconfiguration (`Link::set_ipv4_broadcasts`) preserves
`LinkCoherent`, including clearing newly broadcast entries, forgetting a
matching hint, and trimming trailing empty entries. -/
theorem set_ipv4_broadcasts_preserves_coherent {s s' : ArrayLink}
    {broadcasts : Slice U32}
    (coh : LinkCoherent s)
    (h : Link.set_ipv4_broadcasts Mem s broadcasts = ok s') :
    LinkCoherent s' := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect Mem s broadcasts s').mp h
  have coh0 : LinkCoherent { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } :=
    coh.of_unchanged ⟨rfl, rfl, rfl⟩
  have coh1 : LinkCoherent w.afterLoop :=
    set_ipv4_broadcasts_loop_preserves run.loopRun coh0
  have htrim := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp run.trimCall
  generalize htrimEq : w.afterTrim = afterTrim at htrim
  cases htrim with
  | @ok rows used' asRef hloop =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have hused_le8 : w.afterLoop.neighbours_used.val ≤ 8 := by
      have := coh1.used_le; rwa [slice_len_8] at this
    have htail8 : ∀ j, w.afterLoop.neighbours_used.val ≤ j → j < 8 →
        ∀ n, w.afterLoop.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.until = 0#u64 :=
      fun j hge hlt n hn => coh1.tail_empty j hge (by rw [slice_len_8]; exact hlt) n
        (by rw [slice_getElem_eq_array]; exact hn)
    have hhint8 : w.afterLoop.neighbour_hint.until ≠ 0#u64 →
        w.afterLoop.neighbour_hint.at.val < w.afterLoop.neighbours_used.val ∧
        ∃ n, w.afterLoop.neighbours.val[w.afterLoop.neighbour_hint.at.val]? = some n ∧
          n.kept = .Resolved ∧ n.address = w.afterLoop.neighbour_hint.address ∧
          n.link = w.afterLoop.neighbour_hint.link ∧ n.until = w.afterLoop.neighbour_hint.until := by
      intro hnz
      obtain ⟨hlt, n, hget, hres, hna, hnl, hnu⟩ := coh1.hint_valid hnz
      exact ⟨hlt, n, by simpa [Array.val_to_slice] using hget, hres, hna, hnl, hnu⟩
    obtain ⟨hu', ht', hh'⟩ := trim_neighbours_loop_preserves hloop hused_le8 htail8 hhint8
    rw [run.outEq, htrimEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [slice_len_8]; exact hu'
    · intro j hge hlt n hn
      rw [slice_len_8] at hlt
      rw [slice_getElem_eq_array] at hn
      exact ht' j hge hlt n hn
    · intro hnz
      obtain ⟨hlt, n, hget, hres, hna, hnl, hnu⟩ := hh' hnz
      exact ⟨hlt, n, by simpa [Array.val_to_slice] using hget, hres, hna, hnl, hnu⟩

/-- Mutable slice access (`Link::neighbours_mut`) resets `neighbours_used` to
the full arena length and clears `neighbour_hint`, so `LinkCoherent` holds
regardless of any writes the caller makes to the returned slice. -/
theorem neighbours_mut_preserves_coherent {s : ArrayLink}
    {rows : Slice Neighbour} {back : Slice Neighbour → ArrayLink}
    (h : Link.neighbours_mut Mem s = ok (rows, back))
    (rows' : Slice Neighbour) (_hlen : rows'.length = 8) :
    LinkCoherent (back rows') := by
  unfold Link.neighbours_mut at h
  rw [neighbours_len_eq, Std.bind_ok, mem_nb_mut, array_as_mut_eq, Std.bind_ok] at h
  simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [slice_len_8]; dsimp only; decide
  · intro j hj_ge hj8
    rw [slice_len_8] at hj8
    dsimp only at hj_ge
    have h8 : (8#usize : Usize).val = 8 := rfl
    omega
  · intro hnz
    exact absurd (by unfold NeighbourHint.EMPTY; rfl) hnz

private theorem remember_neighbour_preserves_coherent {s s' : ArrayLink} {at_ : Usize}
    (hused_le : s.neighbours_used.val ≤ 8)
    (htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.until = 0#u64)
    (hat_lt : at_.val < s.neighbours_used.val)
    (hres : ∀ n, s.neighbours.val[at_.val]? = some n → n.kept = .Resolved)
    (h : Link.remember_neighbour Mem s at_ = ok s') :
    LinkCoherent s' := by
  cases (remember_neighbour_effect Mem s s' at_).mp h with
  | @ok rows n asRef read =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have hget : s.neighbours.val[at_.val]? = some n :=
      (LinkLayerResCap.slice_index_ok_bounds s.neighbours at_ n read).2
    refine ⟨by rw [slice_len_8]; exact hused_le, ?_, ?_⟩
    · intro j hge hlt m hm
      rw [slice_len_8] at hlt
      rw [slice_getElem_eq_array] at hm
      exact htail j hge hlt m hm
    · intro _
      exact ⟨hat_lt, n, by simpa [Array.val_to_slice, hintOf] using hget, hres n hget, rfl, rfl, rfl⟩

/-- `Link::learn` preserves `LinkCoherent` across merge, lock, insert, and eviction. -/
theorem learn_preserves_coherent {s s' : ArrayLink} {address : U32}
    {link : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool}
    (coh : LinkCoherent s)
    (h : Link.learn Mem s address link now insert announced = ok (merged, s')) :
    LinkCoherent s' := by
  have hused_le : s.neighbours_used.val ≤ 8 := by have := coh.used_le; rwa [slice_len_8] at this
  have htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.until = 0#u64 :=
    fun j hge hlt n hn => coh.tail_empty j hge (by rw [slice_len_8]; exact hlt) n
      (by rw [slice_getElem_eq_array]; exact hn)
  cases (learn_effect Mem s address link now insert announced merged s').mp h with
  | group _ => exact coh
  | refused _ _ _ _ _ => exact coh
  | full _ _ _ _ _ _ _ => exact coh
  | @locked count at_ rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, hn_get, hback⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at_ n put write
    have hsame : arrayMutBack s.neighbours (put n) = s.neighbours := by
      apply Std.Array.ext
      rw [hback n]
      apply List.ext_getElem?
      intro j
      by_cases hj : at_.val = j
      · subst hj
        rw [List.getElem?_set_self hlt8, hn_get]
      · rw [List.getElem?_set_ne hj]
    exact coh.of_unchanged ⟨hsame, rfl, rfl⟩
  | @merged count at_ rows back n put _ _ _ _ held asMut write _ rem =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, hn_get, hback⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at_ n put write
    have hat8 : at_.val < 8 := by rwa [nb_len_8] at hlt8
    rw [held_eq_spec, hn_get, ok.injEq, decide_eq_true_eq] at held
    have hat_lt_u : at_.val < s.neighbours_used.val := by
      by_contra hge
      have hempty := (htail at_.val (by omega) hat8 n hn_get).1
      rw [held.1] at hempty; cases hempty
    let n_upd : Neighbour := { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }
    refine remember_neighbour_preserves_coherent (s := _) (by exact hused_le) ?_ (by exact hat_lt_u) ?_ rem
    · intro j hge hj8 m hm
      dsimp only at hge hm
      rw [hback n_upd, List.getElem?_set_ne (by omega)] at hm
      exact htail j hge hj8 m hm
    · intro m hm
      dsimp only at hm
      rw [hback n_upd, List.getElem?_set_self hlt8] at hm
      cases hm
      exact held.1
  | @added count at_ at1 used1 before rows rows' back _ _ len _ _ _ _ _ room nextUsed asMut write rem =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, hrows_val⟩ := LinkLayerResCap.slice_update_ok_bounds s.neighbours at1
      (learnedRow address link (learnUntil now s.keep_ms) now before.1 before.2) rows' write
    have hat1_8 : at1.val < 8 := by rwa [nb_len_8] at hlt8
    obtain ⟨u1, hu1, hu1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
    rw [hu1, ok.injEq] at nextUsed
    subst nextUsed
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hu1_eq : u1.val = at1.val + 1 := by omega
    have hgu_le : (grownUsed s.neighbours_used u1).val ≤ 8 := by
      unfold grownUsed; split <;> omega
    have hgu_ge : s.neighbours_used.val ≤ (grownUsed s.neighbours_used u1).val := by
      unfold grownUsed; split
      · rename_i hgt; have : s.neighbours_used.val < u1.val := hgt; omega
      · exact le_refl _
    have hgu_gt : at1.val < (grownUsed s.neighbours_used u1).val := by
      unfold grownUsed; split
      · omega
      · rename_i hle; have : ¬ (s.neighbours_used.val < u1.val) := hle; omega
    let row := learnedRow address link (learnUntil now s.keep_ms) now before.1 before.2
    have hnb_val : (arrayMutBack s.neighbours rows').val = s.neighbours.val.set at1.val row :=
      hrows_val
    refine remember_neighbour_preserves_coherent (s := _) (by exact hgu_le) ?_ (by exact hgu_gt) ?_ rem
    · intro j hge hj8 m hm
      dsimp only at hge hm
      rw [hnb_val, List.getElem?_set_ne (by omega)] at hm
      exact htail j (by omega) hj8 m hm
    · intro m hm
      dsimp only at hm
      rw [hnb_val, List.getElem?_set_self hlt8] at hm
      cases hm
      rfl

/-- `Link::owe` leaves the ARP cache and hint untouched, preserving `LinkCoherent`. -/
theorem owe_arp_unchanged {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (h : Link.owe Mem s owed = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  unfold Link.owe at h
  obtain ⟨⟨places, back⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨rfl, rfl, rfl⟩

theorem owe_preserves_coherent {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (coh : LinkCoherent s) (h : Link.owe Mem s owed = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (owe_arp_unchanged h)

/-- `Link::arp` preserves `LinkCoherent`. -/
theorem arp_preserves_coherent {s s' : ArrayLink} {now : U64} {p : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.arp Mem s now p = ok s') :
    LinkCoherent s' := by
  cases (arp_effect Mem s now p s').mp h with
  | undecoded _ => exact coh
  | refused _ _ _ _ => exact coh
  | unaddressed _ _ _ _ _ => exact coh
  | badSender _ _ => exact coh
  | groupSender _ _ _ _ _ => exact coh
  | groupTarget _ _ _ _ _ _ => exact coh
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_preserves_coherent coh merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have coh1 : LinkCoherent s1 := learn_preserves_coherent coh merge
    have coh2 : LinkCoherent s2 := by
      cases add with
      | merged => exact coh1
      | added hadd => exact learn_preserves_coherent coh1 hadd
    cases answer with
    | other _ _ => exact coh2
    | request _ howe => exact owe_preserves_coherent coh2 howe

/-- `Link::ask_at` leaves the ARP cache and hint untouched, preserving `LinkCoherent`. -/
theorem ask_at_arp_unchanged {s s' : ArrayLink} {at_ : U64}
    (h : Link.ask_at Mem s at_ = ok s') :
    ArpCacheUnchanged s s' := by
  unfold Link.ask_at at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem ask_at_preserves_coherent {s s' : ArrayLink} {at_ : U64}
    (coh : LinkCoherent s) (h : Link.ask_at Mem s at_ = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (ask_at_arp_unchanged h)

/-- `Link::resolve4` preserves `LinkCoherent` across fresh allocation, expiry
reuse, eviction, and pending retry. -/
theorem resolve4_preserves_coherent {s s' : ArrayLink} {now : U64} {address : U32}
    (coh : LinkCoherent s)
    (h : Link.resolve4 Mem s now address = ok s') :
    LinkCoherent s' := by
  have hused_le : s.neighbours_used.val ≤ 8 := by have := coh.used_le; rwa [slice_len_8] at this
  have htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.until = 0#u64 :=
    fun j hge hlt n hn => coh.tail_empty j hge (by rw [slice_len_8]; exact hlt) n
      (by rw [slice_getElem_eq_array]; exact hn)
  cases (resolve4_effect Mem s now address s').mp h with
  | group _ => exact coh
  | failed _ _ => exact coh
  | unaddressed _ _ _ => exact coh
  | held _ _ _ _ _ _ _ => exact coh
  | @full _ _ _ next _ _ _ _ _ _ _ _ _ _ ask =>
    have coh0 : LinkCoherent { s with arp_due := next } := coh.of_unchanged ⟨rfl, rfl, rfl⟩
    exact ask_at_preserves_coherent coh0 ask
  | @taken count at_ p _ _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit _ _ _ _ => exact coh
    | @write rows rowsMut before n back put used1 ready s1 _ _ _ _ nextUsed forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨hp_lt8, _, hback⟩ :=
        LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours p n put write
      have hp8 : p.val < 8 := by rwa [nb_len_8] at hp_lt8
      obtain ⟨u1, hu1, hu1_val⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      rw [hu1, ok.injEq] at nextUsed
      subst nextUsed
      have h1v : (1#usize : Usize).val = 1 := rfl
      have hu1_eq : u1.val = p.val + 1 := by omega
      have hgu_le : (grownUsed s.neighbours_used u1).val ≤ 8 := by
        unfold grownUsed; split <;> omega
      have hgu_ge : s.neighbours_used.val ≤ (grownUsed s.neighbours_used u1).val := by
        unfold grownUsed; split
        · rename_i hgt; have : s.neighbours_used.val < u1.val := hgt; omega
        · exact le_refl _
      have hgu_gt : p.val < (grownUsed s.neighbours_used u1).val := by
        unfold grownUsed; split
        · omega
        · rename_i hle; have : ¬ (s.neighbours_used.val < u1.val) := hle; omega
      apply ask_at_preserves_coherent _ ask
      dsimp only [forgottenHintLink]
      refine ⟨by rw [slice_len_8]; exact hgu_le, ?_, ?_⟩
      · intro j hge hj8 m hm
        dsimp only at hge
        rw [slice_len_8] at hj8
        rw [slice_getElem_eq_array] at hm
        change (arrayMutBack s.neighbours (put _)).val[j]? = some m at hm
        rw [hback, List.getElem?_set_ne (by omega)] at hm
        exact htail j (by omega) hj8 m hm
      · intro hnz
        change (forgottenHint s.neighbour_hint p).until ≠ 0#u64 at hnz
        unfold forgottenHint at hnz
        by_cases hsame : s.neighbour_hint.at = p
        · rw [ite_eq_left hsame] at hnz
          exact absurd rfl hnz
        · rw [ite_eq_right hsame] at hnz
          obtain ⟨hlt_u, m, hget, hres, hna, hnl, hnu⟩ := coh.hint_valid hnz
          have hfg : forgottenHint s.neighbour_hint p = s.neighbour_hint := by
            unfold forgottenHint; rw [ite_eq_right hsame]
          have hne : p.val ≠ s.neighbour_hint.at.val := fun heq =>
            hsame (UScalar.eq_of_val_eq heq.symm)
          dsimp only
          rw [hfg]
          refine ⟨by omega, m, ?_, hres, hna, hnl, hnu⟩
          rw [Array.val_to_slice, hback, List.getElem?_set_ne hne]
          simpa [Array.val_to_slice] using hget

/-- `Link::destination_for_send` preserves `LinkCoherent` for both IPv4 and IPv6
next hops, updating at most `neighbour_hint` to a live resolved slot. -/
theorem destination_for_send_preserves_coherent {s s' : ArrayLink}
    {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (coh : LinkCoherent s)
    (h : Link.destination_for_send Mem s hop = ok (o, s')) :
    LinkCoherent s' := by
  cases hop with
  | V4 a =>
    obtain ⟨o', s1, edfs, _, hframe, hhint', _⟩ :=
      LinkStationSend.destination_for_send_v4_spec Mem s s.neighbours.to_slice
        (by simp [array_as_ref_eq]) s.ipv4_broadcasts.to_slice rfl coh.used_le coh.hint_ok a
    rw [edfs, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hnb : s1.neighbours = s.neighbours := by rw [hframe]
    have hnu : s1.neighbours_used = s.neighbours_used := by rw [hframe]
    refine ⟨by rw [hnb, hnu]; exact coh.used_le, by rw [hnb, hnu]; exact coh.tail_empty, ?_⟩
    intro hnz
    obtain ⟨n, hget, hres, hna, hnl, hnu_eq⟩ := hhint' hnz
    have hat_lt8 : s1.neighbour_hint.at.val < s.neighbours.to_slice.length := by
      have ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
      exact hlt
    have hat_lt_u : s1.neighbour_hint.at.val < s1.neighbours_used.val := by
      rw [hnu]
      by_contra hge
      have hempty := (coh.tail_empty s1.neighbour_hint.at.val (by omega) hat_lt8 n hget).1
      rw [hres] at hempty; cases hempty
    exact ⟨hat_lt_u, n, by rw [hnb]; exact hget, hres, hna, hnl, hnu_eq⟩
  | V6 a =>
    unfold Link.destination_for_send at h
    obtain ⟨⟨d, slot⟩, hslot, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    unfold Link.destination_slot at hslot
    obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
    have hsl : slot = core.num.Usize.MAX := by
      split at hslot
      · rw [ok.injEq, Prod.mk.injEq] at hslot
        exact hslot.2.symm
      · obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
        split at hslot
        · obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
          obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
          obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
          obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
          rw [ok.injEq, Prod.mk.injEq] at hslot
          exact hslot.2.symm
        · obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
          obtain ⟨_, -, hslot⟩ := Library.bind_ok_inv hslot
          rw [ok.injEq, Prod.mk.injEq] at hslot
          exact hslot.2.symm
    rw [hsl] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact coh

/-! ## Part 5: ARP failure scan, request header, and request emission -/

private theorem queue_up_arp_unchanged {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  unfold Link.queue_up at h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

/-- `Link::owe_up` preserves `LinkCoherent`. -/
theorem owe_up_preserves_coherent {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (coh : LinkCoherent s) (h : Link.owe_up Mem s item = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (queue_up_arp_unchanged h)

/-- `Link::fail_due_arp` preserves `LinkCoherent`: it only clears `Unresolved`
slots (which lie below `neighbours_used` and cannot match a live `Resolved`
hint). -/
theorem fail_due_arp_preserves_coherent {s s' : ArrayLink} {now : U64}
    (coh : LinkCoherent s)
    (h : Link.fail_due_arp Mem s now = ok s') :
    LinkCoherent s' := by
  have hloop : ∀ (fuel : Nat) (st st' : ArrayLink) (at_ : Usize),
      8 - at_.val ≤ fuel →
      LinkCoherent st →
      Link.fail_due_arp_loop Mem st now at_ = ok st' →
      LinkCoherent st' := by
    intro fuel
    induction fuel with
    | zero =>
      intro st st' at_ hfuel coh_st hl
      rw [Link.fail_due_arp_loop] at hl
      rw [neighbours_len_eq, Std.bind_ok] at hl
      have hge : ¬ (at_ < 8#usize) := by scalar_tac
      rw [ite_eq_right hge, ok.injEq] at hl
      subst hl; exact coh_st
    | succ k ih =>
      intro st st' at_ hfuel coh_st hl
      rw [Link.fail_due_arp_loop] at hl
      rw [neighbours_len_eq, Std.bind_ok] at hl
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hl
        have hat8 : at_.val < 8 := hlt
        rw [mem_nb_ref, Std.bind_ok] at hl
        obtain ⟨n, hread, hl⟩ := Library.bind_ok_inv hl
        have hn_get : st.neighbours.val[at_.val]? = some n :=
          (LinkLayerResCap.slice_index_ok_bounds st.neighbours at_ n hread).2
        obtain ⟨b, hb, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨st1, hst1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨at1, hat1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hat1; subst hat1
        have h1v : (1#usize : Usize).val = 1 := rfl
        have coh1 : LinkCoherent st1 := by
          cases hb_val : b with
          | false =>
            rw [hb_val, ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
            subst hst1; exact coh_st
          | true =>
            have hunres : n.kept = .Unresolved := by
              cases hk : n.kept <;> rw [hk, ok.injEq] at hb <;> simp [hb_val] at hb ⊢
            rw [hb_val, ite_eq_left rfl] at hst1
            by_cases hsent : n.sent = ARP_ATTEMPTS
            · rw [ite_eq_left hsent] at hst1
              obtain ⟨b1, -, hst1⟩ := Library.bind_ok_inv hst1
              cases b1 with
              | false =>
                rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                subst hst1; exact coh_st
              | true =>
                rw [ite_eq_left rfl] at hst1
                obtain ⟨i1, -, hst1⟩ := Library.bind_ok_inv hst1
                obtain ⟨⟨b2, st2⟩, hqu, hst1⟩ := Library.bind_ok_inv hst1
                simp only [Std.uncurry_apply_pair] at hst1
                have hq_unch := queue_up_arp_unchanged hqu
                have coh2 : LinkCoherent st2 := coh_st.of_unchanged hq_unch
                cases b2 with
                | false =>
                  rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                  subst hst1; exact coh2
                | true =>
                  rw [ite_eq_left rfl] at hst1
                  obtain ⟨⟨s1, back⟩, hmut0, hst1⟩ := Library.bind_ok_inv hst1
                  rw [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut0
                  obtain ⟨rfl, rfl⟩ := hmut0
                  simp only [Std.uncurry_apply_pair] at hst1
                  obtain ⟨⟨n1, put⟩, hmut, hst1⟩ := Library.bind_ok_inv hst1
                  simp only [Std.uncurry_apply_pair] at hst1
                  obtain ⟨i2, -, hst1⟩ := Library.bind_ok_inv hst1
                  rw [ok.injEq] at hst1
                  subst hst1
                  obtain ⟨_, hn1_get, hback⟩ :=
                    LinkLayerResCap.slice_index_mut_ok_bounds st2.neighbours at_ n1 put hmut
                  have hn1_unres : n1.kept = .Unresolved := by
                    rw [hq_unch.1, hn_get] at hn1_get
                    cases hn1_get
                    exact hunres
                  have hat_lt_u : at_.val < st2.neighbours_used.val := by
                    by_contra hge
                    have hempty := (coh2.tail_empty at_.val (by omega)
                      (by rw [slice_len_8]; exact hat8) n1
                      (by rw [slice_getElem_eq_array]; exact hn1_get)).1
                    rw [hn1_unres] at hempty; cases hempty
                  refine ⟨by rw [slice_len_8]; have := coh2.used_le; rwa [slice_len_8] at this, ?_, ?_⟩
                  · intro j hge hj8 m hm
                    dsimp only at hge
                    rw [slice_len_8] at hj8
                    rw [slice_getElem_eq_array] at hm
                    change (arrayMutBack st2.neighbours (put _)).val[j]? = some m at hm
                    rw [hback, List.getElem?_set_ne (by omega)] at hm
                    exact coh2.tail_empty j hge (by rw [slice_len_8]; exact hj8) m
                      (by rw [slice_getElem_eq_array]; exact hm)
                  · intro hnz
                    obtain ⟨hlt_u, m, hget_m, hres_m, hma, hml, hmu⟩ := coh2.hint_valid hnz
                    have hne : at_.val ≠ st2.neighbour_hint.at.val := by
                      intro heq
                      rw [← heq, slice_getElem_eq_array, hn1_get] at hget_m
                      cases hget_m
                      rw [hn1_unres] at hres_m; cases hres_m
                    refine ⟨hlt_u, m, ?_, hres_m, hma, hml, hmu⟩
                    rw [Array.val_to_slice, hback, List.getElem?_set_ne hne]
                    simpa [Array.val_to_slice] using hget_m
            · rw [ite_eq_right hsent, ok.injEq] at hst1
              subst hst1; exact coh_st
        exact ih st1 st' v (by omega) coh1 hl
      · rw [ite_eq_right hlt, ok.injEq] at hl
        subst hl; exact coh_st
  exact hloop 8 s s' 0#usize (by decide) coh h

/-- `Link::request_header` preserves `LinkCoherent`. -/
theorem request_header_preserves_coherent {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (coh : LinkCoherent s)
    (h : Link.request_header Mem s = ok (o, s')) :
    LinkCoherent s' := by
  cases (request_header_effect Mem s o s').mp h with
  | early _ => exact coh
  | scanned _ hfail hscan =>
    have coh1 := fail_due_arp_preserves_coherent coh hfail
    exact coh1.of_unchanged ⟨by rw [hscan.frame], by rw [hscan.frame], by rw [hscan.frame]⟩

/-- `Link::write_request` preserves `LinkCoherent`: it only increments `sent`
and stamps `asked` on an `Unresolved` slot returned by `wanted`. -/
theorem write_request_preserves_coherent {s s' : ArrayLink} {out out' : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.write_request Mem s out = ok (s', out')) :
    LinkCoherent s' := by
  unfold Link.write_request at h
  obtain ⟨at_, hwanted, h⟩ := Library.bind_ok_inv h
  rw [neighbours_len_eq, Std.bind_ok] at h
  by_cases h8 : at_ = 8#usize
  · rw [ite_eq_left h8, ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact coh
  · rw [ite_eq_right h8, mem_nb_ref, Std.bind_ok] at h
    obtain ⟨n, hread, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hmut0, h⟩ := Library.bind_ok_inv h
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut0
    obtain ⟨rfl, rfl⟩ := hmut0
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨n1, put⟩, hmut, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨i1, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    obtain ⟨hat8, hn1_get, hback⟩ :=
      LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at_ n1 put hmut
    have hat8' : at_.val < 8 := by rwa [nb_len_8] at hat8
    obtain ⟨idx, wpost⟩ := wanted_spec s s.now
    rw [wpost.run, ok.injEq] at hwanted
    have hat_eq : idx = at_ := hwanted
    rw [hat_eq] at wpost
    obtain ⟨-, nw, hnw_get, hnw_unres, -, -, -⟩ := wpost.found hat8'
    have hn1_unres : n1.kept = .Unresolved := by
      rw [hnw_get] at hn1_get; cases hn1_get; exact hnw_unres
    have hat_lt_u : at_.val < s.neighbours_used.val := by
      by_contra hge
      have hempty := (coh.tail_empty at_.val (by omega)
        (by rw [slice_len_8]; exact hat8') n1
        (by rw [slice_getElem_eq_array]; exact hn1_get)).1
      rw [hn1_unres] at hempty; cases hempty
    refine ⟨by rw [slice_len_8]; have := coh.used_le; rwa [slice_len_8] at this, ?_, ?_⟩
    · intro j hge hj8 m hm
      dsimp only at hge
      rw [slice_len_8] at hj8
      rw [slice_getElem_eq_array] at hm
      change (arrayMutBack s.neighbours (put _)).val[j]? = some m at hm
      rw [hback, List.getElem?_set_ne (by omega)] at hm
      exact coh.tail_empty j hge (by rw [slice_len_8]; exact hj8) m
        (by rw [slice_getElem_eq_array]; exact hm)
    · intro hnz
      obtain ⟨hlt_u, m, hget_m, hres_m, hma, hml, hmu⟩ := coh.hint_valid hnz
      have hne : at_.val ≠ s.neighbour_hint.at.val := by
        intro heq
        rw [← heq, slice_getElem_eq_array, hn1_get] at hget_m
        cases hget_m
        rw [hn1_unres] at hres_m; cases hres_m
      refine ⟨hlt_u, m, ?_, hres_m, hma, hml, hmu⟩
      rw [Array.val_to_slice, hback, List.getElem?_set_ne hne]
      simpa [Array.val_to_slice] using hget_m

/-! ## Part 6: Preservation across non-neighbour-mutating public entry points -/

theorem set_receive_limit_preserves_coherent {s s' : ArrayLink} {limit : Usize}
    (coh : LinkCoherent s) (h : Link.set_receive_limit Mem s limit = ok s') :
    LinkCoherent s' := by
  unfold Link.set_receive_limit at h
  rw [ok.injEq] at h; rw [← h]
  exact coh.of_unchanged ⟨rfl, rfl, rfl⟩

theorem set_addresses_preserves_coherent {s s' : ArrayLink} {addresses : Slice U32} {n : Usize}
    (coh : LinkCoherent s) (h : Link.set_addresses Mem s addresses = ok (n, s')) :
    LinkCoherent s' := by
  unfold Link.set_addresses at h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  exact coh.of_unchanged ⟨rfl, rfl, rfl⟩

theorem address4_arp_unchanged {s s' : ArrayLink}
    {req : fictionet_interface_packets.Address4Request}
    (h : Link.address4 Mem s req = ok s') :
    ArpCacheUnchanged s s' := by
  unfold Link.address4 at h
  cases req with
  | Install addr =>
    obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
    cases b with
    | true => rw [ite_eq_left rfl, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  | Withdraw addr =>
    unfold Link.withdraw4 at h
    obtain ⟨at_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem address4_preserves_coherent {s s' : ArrayLink}
    {req : fictionet_interface_packets.Address4Request}
    (coh : LinkCoherent s) (h : Link.address4 Mem s req = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (address4_arp_unchanged h)

theorem pop_owed_arp_unchanged {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) :
    ArpCacheUnchanged s s' := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  exact ⟨rfl, rfl, rfl⟩

theorem pop_owed_preserves_coherent {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (coh : LinkCoherent s) (h : Link.pop_owed Mem s offset = ok (item, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (pop_owed_arp_unchanged h)

theorem advance_arp_unchanged {s s' : ArrayLink} {now : U64}
    (h : Link.advance Mem s now = ok s') :
    ArpCacheUnchanged s s' := by
  unfold Link.advance at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

theorem advance_preserves_coherent {s s' : ArrayLink} {now : U64}
    (coh : LinkCoherent s) (h : Link.advance Mem s now = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (advance_arp_unchanged h)

theorem schedule_preserves_coherent {s s' : ArrayLink} {at_ : U64}
    (coh : LinkCoherent s) (h : Link.schedule Mem s at_ = ok s') :
    LinkCoherent s' := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact coh.of_unchanged ⟨rfl, rfl, rfl⟩)

theorem refused_preserves_coherent {s s' : ArrayLink} {now : U64}
    {why : fictionet_interface_packets.Taken}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
      Mem s now why = ok s') :
    LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused at h
  rw [ok.injEq] at h; rw [← h]; exact coh

theorem release_preserves_coherent {s s' : ArrayLink} {now : U64} {refused : Option Unit}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerHoldsTuple.release Mem s now refused = ok s') :
    LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerHoldsTuple.release at h
  rw [ok.injEq] at h; rw [← h]; exact coh

theorem owe_nd_arp_unchanged {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.owe_nd at h
  obtain ⟨okW, -, h⟩ := Library.bind_ok_inv h
  cases okW with
  | true => rw [ite_eq_left rfl] at h; exact owe_arp_unchanged h
  | false => rw [ite_eq_right Bool.false_ne_true, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

theorem owe_nd_preserves_coherent {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (coh : LinkCoherent s) (h : discovery.Link.owe_nd Mem s out = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (owe_nd_arp_unchanged h)

end LinkLayerArp

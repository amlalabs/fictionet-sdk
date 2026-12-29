import LinkLayer.Effect.Pending
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.Header
import LinkLayer.Effect.Advance
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Octets
import LinkLayer.Effect.Constants
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Lengths
import LinkLayer.Lemmas.Places

/-! # Link layer verification: state invariant, readings, and low-level helpers

Shared foundations for proving that a host's link refines `Link.Calls.rfc`
(`crates/layers/link/verification/rfc-form/RfcFormLinkCalls.lean`):

* What `as_ref` and `as_mut` give for the places of the memory `lm` of a host's link.
* Pure helpers for ring/timestamp operations (`elapsed`,
  `when_elapsed`, `when_latest`, `when_ready_at`, `active_at`, `after`,
  `advance`).
* `LinkReading` and `LinkApi` (matching the inline macros in `LinkLayerTop`).
* `StateInv c s q`: the full invariant relating `s : lm.State` to
  `q : Link.Calls.State`.
* `Link.new` establishes `StateInv` on `Link.Calls.State.initial`.
* Clock advancement (`StateInv.tick`) and flushing expired ARP entries
  (`StateInv.flush_expired`).

This file: the storage lemmas, `advance_spec`, `failed4_read_at`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

export _root_.Link.Calls.LinkMemory (nb_slice_val nb_slice_length nb_slice_len cache_slice_val cache_slice_length
  cache_slice_len up_slice_val up_slice_length up_slice_len Neighbours.back_val Neighbours6.back_val Notices.back_val)
export Machines (callNow call_time_eq callNow_val callNow_of_lt callNow_callNow not_callNow_gt)

/-! ## The memory of a host's link -/

instance : Inhabited Owed := ⟨NOTHING_OWED⟩
instance : Inhabited OwedUp := ⟨NOTHING_UP⟩

@[simp, link_places] theorem array_as_ref_eq {α : Type} {n : Usize} (a : Std.Array α n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

@[simp] theorem mem_addrs_ref (a : Std.Array U32 4#usize) :
    lm.mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_addrs_mut (a : Std.Array U32 4#usize) :
    lm.mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_nb_ref (a : lm.Neighbours) :
    lm.mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref a = ok a.to_slice := lm.neighbours_ref a
@[simp] theorem mem_nb_mut (a : lm.Neighbours) :
    lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a = ok (a.to_slice, a.back) := lm.neighbours_mut a
@[simp] theorem mem_own_ref (a : Std.Array nd.Own 4#usize) :
    lm.mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_own_mut (a : Std.Array nd.Own 4#usize) :
    lm.mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_cache_ref (a : lm.Neighbours6) :
    lm.mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref a = ok a.to_slice := lm.neighbours6_ref a
@[simp] theorem mem_cache_mut (a : lm.Neighbours6) :
    lm.mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut a = ok (a.to_slice, a.back) := lm.neighbours6_mut a
@[simp] theorem mem_routers_ref (a : Std.Array nd.Router6 2#usize) :
    lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_routers_mut (a : Std.Array nd.Router6 2#usize) :
    lm.mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_dests_ref (a : Std.Array nd.Dest6 8#usize) :
    lm.mem.coreconvertAsRefSelf_Destinations6SliceDest6Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_dests_mut (a : Std.Array nd.Dest6 8#usize) :
    lm.mem.coreconvertAsMutSelf_Destinations6SliceDest6Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_owed_ref (a : Std.Array Owed 8#usize) :
    lm.mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_owed_mut (a : Std.Array Owed 8#usize) :
    lm.mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_owed_up_ref (a : lm.Notices) :
    lm.mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref a = ok a.to_slice := lm.notices_ref a
@[simp] theorem mem_owed_up_mut (a : lm.Notices) :
    lm.mem.coreconvertAsMutSelf_OwedUpSliceOwedUpInst.as_mut a = ok (a.to_slice, a.back) := lm.notices_mut a

/-- A memory that does not say so is no router's. -/
@[simp] theorem is_router_default (M A N O N6 R6 D6 Ow OU : Type _) :
    memory.Memory.IS_ROUTER.default M A N O N6 R6 D6 Ow OU = false := by
  unfold memory.Memory.IS_ROUTER.default
  rfl

/-- A host's memory is no router's. -/
theorem mem_is_router : lm.mem.IS_ROUTER = ok false :=
  congrArg ok (is_router_default ..)

/-- What a host's link does with whether it is a router's. -/
theorem host_bind {α : Type} (next : Bool → Result α) :
    (do let isRouter ← lm.mem.IS_ROUTER; next isRouter) = next false := by
  rw [mem_is_router, Std.bind_ok]

/-- What only a host's link does, it does. -/
theorem host_does {α : Type} (router host : Result α) :
    (do let isRouter ← lm.mem.IS_ROUTER; if isRouter then router else host) = host := by
  rw [host_bind]; rfl

@[simp] theorem to_slice_mut_val {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α)
    (hs : s.val.length = n.val) :
    ((Array.to_slice_mut a).2 s).val = s.val := by
  simp only [Array.to_slice_mut, Array.from_slice]
  split
  · simp [Slice.val]
  · rename_i h
    exact absurd (by simpa [Slice.length] using hs) h

/-- Back-function returned by `Array.Insts.CoreConvertAsMutSlice.as_mut`. -/
def arrayMutBack {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α) : Std.Array α n :=
  if h : s.length = n then Array.from s.val (by scalar_tac) else a

@[link_places] theorem array_as_mut_eq {α : Type} {n : Usize} (a : Std.Array α n) :
    Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (a.to_slice, arrayMutBack a) := rfl

@[simp] theorem arrayMutBack_val {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α)
    (hs : s.val.length = n.val) :
    (arrayMutBack a s).val = s.val := by
  unfold arrayMutBack
  have h : s.length = n := by simpa [Slice.length] using hs
  simp [h]

/-! ## Directed broadcasts -/

/-- Reading the live prefix of the native broadcast arena as the station's directed broadcast configuration. -/
def readArpBroadcasts (s : lm.State) : List _root_.Link.Bytes :=
  (s.ipv4_broadcasts.val.take s.broadcasts_len.val).map bytes4

/-- The station's directed broadcasts are the link's, in the same order. -/
def ArpBroadcastsAgree (s : lm.State) (cfg : _root_.Link.Station.Config) : Prop :=
  cfg.ipv4Broadcasts = readArpBroadcasts s

theorem ArpBroadcastsAgree.mem {s : lm.State} {cfg : _root_.Link.Station.Config} (agree : ArpBroadcastsAgree s cfg)
    (address : U32) : bytes4 address ∈ cfg.ipv4Broadcasts ↔ address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val := by
  rw [agree, readArpBroadcasts]
  exact List.mem_map_of_injective fun _ _ => bytes4_inj

/-- The station and native link classify the same IPv4 ARP groups when they read the same interface broadcasts. -/
theorem arp_group4_matches_station (s : lm.State) (cfg : _root_.Link.Station.Config)
    (configured : ArpBroadcastsAgree s cfg) (address : U32) :
    fictionet_layer_link.Link.arp_group4 lm.mem s address = ok (cfg.ipv4ArpGroup (bytes4 address)) := by
  obtain ⟨result, native, reflects⟩ :=
    LinkStationSend.ok_of_spec
      (LinkStationSend.arp_group4_spec lm.mem s s.ipv4_broadcasts.to_slice rfl address)
  simp only [Array.val_to_slice] at reflects
  rw [native]
  have octets : bytes4 address =
      [_root_.Link.ofWire (Wire.byte (address.val / 256 ^ 3)),
       _root_.Link.ofWire (Wire.byte (address.val / 256 ^ 2)),
       _root_.Link.ofWire (Wire.byte (address.val / 256)),
       _root_.Link.ofWire (Wire.byte address.val)] := by
    simp [bytes4, Wire.beBytes]
  have bounded : address.val < 2 ^ 32 := by
    have bound := address.hBounds
    simpa [UScalarTy.numBits] using bound
  have high : (_root_.Link.ofWire (Wire.byte (address.val / 256 ^ 3))).toNat / 16 =
      address.val / 2 ^ 28 := by
    rw [LinkStationSend.ofWire_toNat, Wire.byte_val, Nat.mod_eq_of_lt (by omega)]
    omega
  have mask : (address &&& 3#u32).val = address.val % 4 := by
    rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have low : (_root_.Link.ofWire (Wire.byte address.val)).toNat % 4 = 3 ↔
      (address &&& 3#u32) = 3#u32 := by
    rw [LinkStationSend.ofWire_toNat, Wire.byte_val]
    constructor
    · intro last
      apply UScalar.eq_of_val_eq
      rw [mask]
      change address.val % 4 = 3
      omega
    · intro nativeLow
      have value := congrArg UScalar.val nativeLow
      rw [mask] at value
      change address.val % 4 = 3 at value
      omega
  have limited : bytes4 address = [255, 255, 255, 255] ↔ address = core.num.U32.MAX := by
    rw [← show bytes4 core.num.U32.MAX = [255, 255, 255, 255] by decide]
    exact ⟨bytes4_inj, congrArg bytes4⟩
  have directed :
      ((_root_.Link.ofWire (Wire.byte address.val)).toNat % 4 = 3 ∧
        bytes4 address ∈ cfg.ipv4Broadcasts) ↔
      ((address &&& 3#u32) = 3#u32 ∧
        address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val) := by
    rw [low]
    exact and_congr_right fun _ => configured.mem address
  have reflectsCfg : cfg.ipv4ArpGroup (bytes4 address) = true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧
          address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val := by
    rw [octets] at limited directed ⊢
    simp only [_root_.Link.Station.Config.ipv4ArpGroup, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.contains_iff_mem, limited, high, directed]
    tauto
  have boolExt (a b : Bool) (agrees : a = true ↔ b = true) : a = b := by
    cases a <;> cases b <;> simp_all
  rw [boolExt _ _ (reflects.trans reflectsCfg.symm)]

/-! ## Basic scalar/timer helper specs -/

theorem active_at_val (at' : U64) :
    ∃ r, discovery.active_at at' = ok r ∧
      r.val = min at'.val (U64.max - 1) ∧ r.val < U64.max := by
  unfold discovery.active_at
  split
  · rename_i h
    subst h
    have hmax := u64_max_val
    have h3 := u64_max_nat
    have hval : (BitVec.ofNat UScalarTy.U64.numBits (core.num.U64.MAX.val - (1#u64).val)#uscalar : U64).val =
        U64.max - 1 := by
      simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
      have h1 : (1#u64).bv.toNat = 1 := rfl
      have h2 : core.num.U64.MAX.bv.toNat = U64.max := hmax
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hval, hmax]; omega
    · rw [hval]; omega
  · rename_i h
    have hne : at'.val ≠ U64.max := fun e => h (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
    exact ⟨at', rfl, by scalar_tac, by scalar_tac⟩

theorem when_latest_spec (a b : When) :
    when_latest a b = ok (match a, b with
      | .Never, y => y
      | x, .Never => x
      | .At x, .At y => if x.val ≥ y.val then .At x else .At y) := by
  cases a <;> cases b <;> unfold when_latest <;> simp only []
  rename_i x y
  split <;> rename_i h
  · have : x.val ≥ y.val := by scalar_tac
    simp [this]
  · have : ¬ x.val ≥ y.val := by intro hc; apply h; scalar_tac
    simp [this]

theorem after_spec (at' size : Usize) (h : at'.val < size.val) (hsize : size.val ≤ Usize.max) :
    ∃ r, after at' size = ok r ∧ r.val = (at'.val + 1) % size.val := by
  have sp : after at' size ⦃ r => r.val = (at'.val + 1) % size.val ⦄ := by
    unfold after
    step*
    · rw [i_post, Nat.mod_eq_of_lt (by scalar_tac)]
    · have : at'.val + 1 = size.val := by scalar_tac
      rw [this, Nat.mod_self]; rfl
  exact LinkStationSend.ok_of_spec sp

theorem up_capacity_spec (s : lm.State) :
    fictionet_layer_link.Link.up_capacity lm.mem s = ok s.owed_up.to_slice.len :=
  LinkEffect.up_capacity_of lm.mem (mem_owed_up_ref _)

theorem _root_.LinkLayerArp.neighbours_len_eq (s : lm.State) :
    fictionet_layer_link.Link.neighbours_len lm.mem s = ok s.neighbours.to_slice.len :=
  LinkEffect.neighbours_len_of lm.mem (mem_nb_ref _)

theorem _root_.LinkLayerNdCore.cache_len_eq (n : lm.NdState) :
    nd.Nd.cache_len lm.mem n = ok n.cache.to_slice.len :=
  LinkEffect.cache_len_of lm.mem (mem_cache_ref _)

theorem _root_.LinkLayerNdCore.routers_len_eq (n : lm.NdState) :
    nd.Nd.routers_len lm.mem n = ok 2#usize := by
  rw [LinkEffect.routers_len_of lm.mem (array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.routers.property]))

theorem advance_spec (s : lm.State) (now : U64) :
    fictionet_layer_link.Link.advance lm.mem s now =
      ok { s with now := if callNow now > s.now then callNow now else s.now } :=
  LinkEffect.advance_eq lm.mem s now

/-- `Link::wrapping6` first advances the clock, so a call at the time `call_time` gave is the same call. -/
theorem wrapping6_callNow (s : lm.State) (now : U64) (hop : U128) (out : Slice U8) :
    fictionet_layer_link.Link.wrapping6 lm.mem s (callNow now) hop out =
      fictionet_layer_link.Link.wrapping6 lm.mem s now hop out := by
  unfold fictionet_layer_link.Link.wrapping6
  rw [advance_spec, advance_spec, callNow_callNow]

/-- Native conditions for an exhausted row to be ready for the failure scan: the hold of the
failure its place remembers is over too. -/
abbrev ArpFailureDue (row : Neighbour) (now : U64) : Prop :=
  LinkEffect.isPending row.kept ∧ row.sent = ARP_ATTEMPTS ∧ spaced row.asked now = ok true ∧
    row.failed.until ≤ now

private theorem failed4_loop_read (neighbours : Slice Neighbour) (now : U64) (address : U32) :
    ∀ (fuel : Nat) (index : Usize), neighbours.length - index.val = fuel →
      ∃ result, fictionet_layer_link.Link.failed4_loop now address neighbours index = ok result ∧
        (result = true ↔ ∃ n ∈ neighbours.val.drop index.val,
          n.failed.address = address ∧ now.val < n.failed.until.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro index remaining
    have stop : ¬ index < Slice.len neighbours := by
      have length : (Slice.len neighbours).val = neighbours.length := rfl
      scalar_tac
    have past : neighbours.val.length ≤ index.val := by
      unfold Slice.length at remaining
      omega
    rw [fictionet_layer_link.Link.failed4_loop.eq_1, ite_eq_right stop]
    exact ⟨false, rfl, by simp [List.drop_eq_nil_iff.mpr past]⟩
  | succ fuel ih =>
    intro index remaining
    have inside : index.val < neighbours.length := by omega
    have step : index < Slice.len neighbours := by
      have length : (Slice.len neighbours).val = neighbours.length := rfl
      scalar_tac
    obtain ⟨row, read, entry⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec neighbours index inside)
    obtain ⟨next, increment, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by have := neighbours.property; scalar_tac))
    have nextIndex : next.val = index.val + 1 := by scalar_tac
    have entries : neighbours.val.drop index.val = row :: neighbours.val.drop next.val := by
      rw [nextIndex, entry]
      exact (List.cons_getElem_drop_succ (h := inside)).symm
    obtain ⟨rest, recurse, readRest⟩ := ih next (by omega)
    rw [fictionet_layer_link.Link.failed4_loop.eq_1, ite_eq_left step, read, Std.bind_ok]
    by_cases live : row.failed.address = address ∧ now.val < row.failed.until.val
    · have before : now < row.failed.until := live.2
      simp only [↓reduceIte, live.1, before]
      exact ⟨true, rfl, fun _ => ⟨row, by simp [entries], live⟩, fun _ => rfl⟩
    · have continued : rest = true ↔ ∃ n ∈ neighbours.val.drop index.val,
          n.failed.address = address ∧ now.val < n.failed.until.val := by
        rw [readRest, entries]
        constructor
        · rintro ⟨n, member, classified⟩
          exact ⟨n, List.mem_cons_of_mem _ member, classified⟩
        · rintro ⟨n, member, classified⟩
          rcases List.mem_cons.mp member with rfl | tail
          · exact (live classified).elim
          · exact ⟨n, tail, classified⟩
      refine ⟨rest, ?_, continued⟩
      by_cases same : row.failed.address = address
      · have expired : ¬ now < row.failed.until := fun active => live ⟨same, active⟩
        simp [same, expired, increment, Std.bind_ok, recurse]
      · simp [same, increment, Std.bind_ok, recurse]

/-- The native ARP lookup finds exactly the unexpired cooldown for this next hop. -/
theorem failed4_read_at (s : lm.State) (now : U64) (target : U32) :
    ∃ result, fictionet_layer_link.Link.failed4 lm.mem s now target = ok result ∧
      (result = true ↔ ∃ row ∈ s.neighbours.val,
        row.failed.address = target ∧ now.val < row.failed.until.val) := by
  obtain ⟨result, read, exactRead⟩ := failed4_loop_read s.neighbours.to_slice now
    target s.neighbours.to_slice.length 0#usize (Nat.sub_zero _)
  refine ⟨result, ?_, ?_⟩
  · unfold fictionet_layer_link.Link.failed4
    rw [mem_nb_ref, Std.bind_ok]
    exact read
  · simpa only [nb_slice_val, show (0#usize).val = 0 by rfl, List.drop_zero] using exactRead

/-- A next hop in cooldown does not open a new ARP resolution round. -/
theorem resolve4_during_cooldown (s : lm.State) (now : U64) (target : U32)
    (cooling : ∃ row ∈ s.neighbours.val,
      row.failed.address = target ∧ now.val < row.failed.until.val) :
    fictionet_layer_link.Link.resolve4 lm.mem s now target = ok s := by
  obtain ⟨group, groupRead, _⟩ :=
    LinkStationSend.ok_of_spec
      (LinkStationSend.arp_group4_spec lm.mem s s.ipv4_broadcasts.to_slice rfl target)
  obtain ⟨failed, read, reflects⟩ := failed4_read_at s now target
  have failedTrue : failed = true := reflects.mpr cooling
  subst failedTrue
  cases group with
  | true => exact (LinkEffect.resolve4_effect lm.mem s now target s).mpr (.group groupRead)
  | false => exact (LinkEffect.resolve4_effect lm.mem s now target s).mpr (.failed groupRead (.cooling read))

/-- The native IPv4 query reads exactly the unexpired failure records. -/
theorem resolution_failed4_read (s : lm.State) (address : Std.Array U8 4#usize) :
    ∃ result, fictionet_layer_link.Link.resolution_failed lm.mem s (.V4 address) = ok result ∧
      (result = true ↔ ∃ row ∈ s.neighbours.val,
        row.failed.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.failed.until.val) := by
  unfold fictionet_layer_link.Link.resolution_failed
  simpa only [lift, Std.bind_ok] using failed4_read_at s s.now (core.num.U32.from_be_bytes address)

/-- A native IPv4 cooldown returns a network refusal when no destination is resolved. -/
theorem header_refuses_failed4 (s : lm.State) (request : fictionet_interface_packets.Frame U32)
    (address : Std.Array U8 4#usize) (ethernet : s.medium = .Ethernet)
    (nextHop : request.next_hop = .V4 address) (fits : ¬ request.bytes > s.device_mtu)
    (unresolved : fictionet_layer_link.Link.destination lm.mem s (.V4 address) = ok none)
    (failure : ∃ row ∈ s.neighbours.val,
      row.failed.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.failed.until.val) :
    LinkEffect.headerAnswer
      lm.mem s request = ok (.Never .LocalNetwork) := by
  obtain ⟨result, read, reflects⟩ := resolution_failed4_read s address
  have within : ¬ request.bytes > LinkEffect.sendMtu s request.next_hop := by
    rw [nextHop]; exact fits
  rw [reflects.mpr failure] at read
  exact (LinkEffect.header_effect lm.mem s request _).mpr (.v4 within ethernet nextHop (.failed unresolved read))

theorem advance_now_val (s : lm.State) (now : U64) :
    (if callNow now > s.now then callNow now else s.now).val =
      max s.now.val (min now.val (U64.max - 1)) := by
  rw [← callNow_val]
  split <;> rename_i h
  · have : s.now.val < (callNow now).val := h
    omega
  · have : ¬ s.now.val < (callNow now).val := h
    omega

/-- How many places the program gave for ARP rows, for Neighbor Cache rows and for notices. No call changes them. -/
def tablePlaces (s : lm.State) := (s.neighbours.val.length, s.nd.cache.val.length, s.owed_up.val.length)

theorem tablePlaces_eq {a b : lm.State} : tablePlaces b = tablePlaces a ↔
    b.neighbours.val.length = a.neighbours.val.length ∧ b.nd.cache.val.length = a.nd.cache.val.length ∧
      b.owed_up.val.length = a.owed_up.val.length := by
  simp only [tablePlaces, Prod.mk.injEq]

/-- What `Link::new` asks of the places (`memory::layout`, `Arenas::fit`). -/
structure EnoughPlaces (s : lm.State) : Prop where
  /-- Beside the notices of other kinds there is a place for the notice of each lookup. -/
  lookups : s.neighbours.val.length + s.nd.cache.val.length + s.upward_notices.val ≤ s.owed_up.val.length
  neighbour : 0 < s.neighbours.val.length
  /-- The Neighbor Cache has more places than the Default Router List. -/
  neighbour6 : 2 < s.nd.cache.val.length

theorem EnoughPlaces.notices {s : lm.State} (room : EnoughPlaces s) : s.upward_notices.val ≤ s.owed_up.val.length :=
  (Nat.le_add_left _ _).trans room.lookups

theorem EnoughPlaces.notice {s : lm.State} (room : EnoughPlaces s) : 0 < s.owed_up.val.length := by
  have := room.lookups
  have := room.neighbour
  omega

theorem EnoughPlaces.same {a b : lm.State} (room : EnoughPlaces a) (places : tablePlaces b = tablePlaces a)
    (notices : b.upward_notices = a.upward_notices := by rfl) : EnoughPlaces b := by
  obtain ⟨rows, cache, ups⟩ := tablePlaces_eq.mp places
  exact ⟨by rw [rows, cache, ups, notices]; exact room.lookups, by rw [rows]; exact room.neighbour,
    by rw [cache]; exact room.neighbour6⟩

/-- The places for notices are the most that the text's queue holds, and there are enough of each kind. -/
structure NoticePlaces (c : _root_.Link.Calls.Config) (s : lm.State) : Prop where
  most : c.resolutionOwedUp = some s.owed_up.val.length
  room : EnoughPlaces s

theorem NoticePlaces.same {c : _root_.Link.Calls.Config} {a b : lm.State} (held : NoticePlaces c a)
    (places : tablePlaces b = tablePlaces a) (notices : b.upward_notices = a.upward_notices := by rfl) :
    NoticePlaces c b :=
  ⟨held.most.trans (congrArg some (tablePlaces_eq.mp places).2.2).symm, held.room.same places notices⟩

end LinkLayerState

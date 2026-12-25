import LinkLayer.Effect.Pending
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.Header
import LinkLayer.Effect.Advance
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkRfc
import LinkLayer.Effect.Constants
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Lengths

/-! # Link layer verification: state invariant, readings, and low-level helpers

Shared foundations for proving that `Link<Arrays>` refines `Link.Calls.rfc`
(`layers/link/verification/rfc-form/RfcFormLinkCalls.lean`):

* Concrete `Arrays` memory (`Mem`, `ArrayLink`) and `as_ref` / `as_mut` lemmas.
* Pure helpers for byte/address/MAC/ring/timestamp operations (`elapsed`,
  `when_elapsed`, `when_latest`, `when_ready_at`, `active_at`, `after`,
  `advance`).
* `LinkReading` and `LinkApi` (matching the inline macros in `LinkLayerTop`).
* `StateInv c s q`: the full invariant relating `s : ArrayLink` to
  `q : Link.Calls.State`.
* `Link.new` establishes `StateInv` on `Link.Calls.State.initial`.
* Clock advancement (`StateInv.tick`) and flushing expired ARP entries
  (`StateInv.flush_expired`).

This file: `Mem`, `ArrayLink`, `ArrayNd`, `ArrayArenas`, `linkTakes`, `linkLayer`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

export Machines (callNow call_time_eq callNow_val callNow_of_lt callNow_callNow not_callNow_gt)

/-! ## Concrete `Arrays` memory -/

/-- `memory::Arrays`'s `Memory` instance. -/
abbrev Mem :=
  memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- `Link<Arrays>`. -/
abbrev ArrayLink :=
  fictionet_layer_link.Link memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize)
    (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- `Nd<Arrays>`. -/
abbrev ArrayNd :=
  nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize)
    (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- `Arenas<Arrays>`. -/
abbrev ArrayArenas :=
  memory.Arenas memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize)
    (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- `Takes` instance for `ArrayLink`. -/
abbrev linkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple Mem

/-- `Layer` instance for `ArrayLink`. -/
abbrev linkLayer :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal Mem

instance : Inhabited Owed := ⟨NOTHING_OWED⟩
instance : Inhabited OwedUp := ⟨NOTHING_UP⟩

@[simp] theorem array_as_ref_eq {α : Type} {n : Usize} (a : Std.Array α n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

@[simp] theorem mem_addrs_ref (a : Std.Array U32 4#usize) :
    Mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_addrs_mut (a : Std.Array U32 4#usize) :
    Mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_nb_ref (a : Std.Array Neighbour 8#usize) :
    Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_nb_mut (a : Std.Array Neighbour 8#usize) :
    Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_own_ref (a : Std.Array nd.Own 4#usize) :
    Mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_own_mut (a : Std.Array nd.Own 4#usize) :
    Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_cache_ref (a : Std.Array nd.Neighbour6 8#usize) :
    Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_cache_mut (a : Std.Array nd.Neighbour6 8#usize) :
    Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_routers_ref (a : Std.Array nd.Router6 2#usize) :
    Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_routers_mut (a : Std.Array nd.Router6 2#usize) :
    Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_dests_ref (a : Std.Array nd.Dest6 8#usize) :
    Mem.coreconvertAsRefSelf_Destinations6SliceDest6Inst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_dests_mut (a : Std.Array nd.Dest6 8#usize) :
    Mem.coreconvertAsMutSelf_Destinations6SliceDest6Inst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_owed_ref (a : Std.Array Owed 8#usize) :
    Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_owed_mut (a : Std.Array Owed 8#usize) :
    Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl
@[simp] theorem mem_owed_up_ref (a : Std.Array OwedUp 32#usize) :
    Mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_owed_up_mut (a : Std.Array OwedUp 32#usize) :
    Mem.coreconvertAsMutSelf_OwedUpSliceOwedUpInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl

/-- A memory that does not say so is no router's. -/
@[simp] theorem is_router_default (M A N O N6 R6 D6 Ow OU : Type _) :
    memory.Memory.IS_ROUTER.default M A N O N6 R6 D6 Ow OU = false := by
  unfold memory.Memory.IS_ROUTER.default
  rfl

/-- The arrays are a host's memory. -/
theorem mem_is_router : Mem.IS_ROUTER = ok false :=
  congrArg ok (is_router_default ..)

/-- What a host's link does with whether it is a router's. -/
theorem host_bind {α : Type} (next : Bool → Result α) :
    (do let isRouter ← Mem.IS_ROUTER; next isRouter) = next false := by
  rw [mem_is_router, Std.bind_ok]

/-- What only a host's link does, it does. -/
theorem host_does {α : Type} (router host : Result α) :
    (do let isRouter ← Mem.IS_ROUTER; if isRouter then router else host) = host := by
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

theorem array_as_mut_eq {α : Type} {n : Usize} (a : Std.Array α n) :
    Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (a.to_slice, arrayMutBack a) := rfl

@[simp] theorem arrayMutBack_val {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α)
    (hs : s.val.length = n.val) :
    (arrayMutBack a s).val = s.val := by
  unfold arrayMutBack
  have h : s.length = n := by simpa [Slice.length] using hs
  simp [h]

/-! ## Octets, addresses, and conversions -/

/-- Six octets as a MAC address. -/
def macOf (a : Std.Array U8 6#usize) : _root_.Link.Eth.Mac :=
  Vector.ofFn fun i : Fin 6 => _root_.Link.ofWire (a.val.getD i.val 0#u8)

/-- Four big-endian octets of a `U32`. -/
def bytes4 (a : U32) : _root_.Link.Bytes :=
  (Wire.beBytes 4 a.val).map _root_.Link.ofWire

/-- Sixteen big-endian octets of a `U128`. -/
def bytes16 (a : U128) : _root_.Link.Bytes :=
  (Wire.beBytes 16 a.val).map _root_.Link.ofWire

/-- An IPv6 address from a `U128`. -/
def ip6Of (x : U128) : _root_.Link.Nd.Ip6 :=
  _root_.Link.Nd.ip6At (bytes16 x) 0

theorem macOf_toList (a : Std.Array U8 6#usize) :
    (macOf a).toList = a.val.map _root_.Link.ofWire := by
  have ha : a.val.length = 6 := a.property
  apply List.ext_getElem
  · simp [macOf, ha]
  · intro i h1 h2
    simp only [macOf, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map]
    rw [LinkStationSend.getD_eq _ _ _ (by simp [ha] at h2 ⊢; exact h2)]

theorem bytes4_length (a : U32) : (bytes4 a).length = 4 := by
  simp [bytes4, Wire.beBytes]

theorem bytes16_length (a : U128) : (bytes16 a).length = 16 := by
  simp [bytes16, Wire.beBytes]

theorem ip6Of_toList (a : U128) : (ip6Of a).toList = bytes16 a := by
  have hl : (bytes16 a).length = 16 := bytes16_length a
  apply List.ext_getElem
  · simp [ip6Of, hl]
  · intro i h1 h2
    simp only [ip6Of, _root_.Link.Nd.ip6At, Vector.getElem_toList, Vector.getElem_ofFn, Nat.zero_add]
    rw [LinkStationSend.getD_eq _ _ _ (by simp [hl] at h1 ⊢; omega)]

theorem bytes4_inj {a b : U32} (h : bytes4 a = bytes4 b) : a = b := by
  have h1 : Wire.beBytes 4 a.val = Wire.beBytes 4 b.val := by
    have := congrArg (List.map _root_.Link.toWire) h
    simp only [bytes4, List.map_map] at this
    have hid : (_root_.Link.toWire ∘ _root_.Link.ofWire) = id := by
      funext x; cases x; rfl
    simpa [hid] using this
  have h2 := congrArg Wire.beNat h1
  rw [Wire.beNat_beBytes, Wire.beNat_beBytes] at h2
  have ha : a.val < 256 ^ 4 := by have := a.hBounds; simp [UScalarTy.numBits] at this; omega
  have hb : b.val < 256 ^ 4 := by have := b.hBounds; simp [UScalarTy.numBits] at this; omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  exact UScalar.eq_of_val_eq h2

/-- Reading the live prefix of the native broadcast arena as the station's directed broadcast configuration. -/
def readArpBroadcasts (s : ArrayLink) : List _root_.Link.Bytes :=
  (s.ipv4_broadcasts.val.take s.broadcasts_len.val).map bytes4

/-- The station's directed broadcasts are the link's, in the same order. -/
def ArpBroadcastsAgree (s : ArrayLink) (cfg : _root_.Link.Station.Config) : Prop :=
  cfg.ipv4Broadcasts = readArpBroadcasts s

theorem ArpBroadcastsAgree.mem {s : ArrayLink} {cfg : _root_.Link.Station.Config} (agree : ArpBroadcastsAgree s cfg)
    (address : U32) : bytes4 address ∈ cfg.ipv4Broadcasts ↔ address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val := by
  rw [agree, readArpBroadcasts]
  exact List.mem_map_of_injective fun _ _ => bytes4_inj

/-- The station and native link classify the same IPv4 ARP groups when they read the same interface broadcasts. -/
theorem arp_group4_matches_station (s : ArrayLink) (cfg : _root_.Link.Station.Config)
    (configured : ArpBroadcastsAgree s cfg) (address : U32) :
    fictionet_layer_link.Link.arp_group4 Mem s address = ok (cfg.ipv4ArpGroup (bytes4 address)) := by
  obtain ⟨result, native, reflects⟩ :=
    LinkStationSend.ok_of_spec
      (LinkStationSend.arp_group4_spec Mem s s.ipv4_broadcasts.to_slice rfl address)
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

theorem bytes16_inj {a b : U128} (h : bytes16 a = bytes16 b) : a = b := by
  have h1 : Wire.beBytes 16 a.val = Wire.beBytes 16 b.val := by
    have := congrArg (List.map _root_.Link.toWire) h
    simp only [bytes16, List.map_map] at this
    have hid : (_root_.Link.toWire ∘ _root_.Link.ofWire) = id := by
      funext x; cases x; rfl
    simpa [hid] using this
  have h2 := congrArg Wire.beNat h1
  rw [Wire.beNat_beBytes, Wire.beNat_beBytes] at h2
  have ha : a.val < 256 ^ 16 := by have := a.hBounds; simp [UScalarTy.numBits] at this; omega
  have hb : b.val < 256 ^ 16 := by have := b.hBounds; simp [UScalarTy.numBits] at this; omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  exact UScalar.eq_of_val_eq h2

theorem ip6Of_inj {a b : U128} (h : ip6Of a = ip6Of b) : a = b := by
  apply bytes16_inj
  rw [← ip6Of_toList, ← ip6Of_toList, h]

theorem ip6Of_zero : ip6Of 0#u128 = _root_.Link.Nd.unspecified := by
  apply Vector.ext
  intro i hi
  simp [ip6Of, bytes16, _root_.Link.Nd.unspecified, _root_.Link.Nd.ip6At, Wire.beBytes,
    _root_.Link.ofWire, Wire.byte]
  interval_cases i <;> rfl

theorem ip6Of_one : ip6Of 1#u128 = _root_.Link.Nd.loopback := by
  decide +kernel

theorem isUnspecified_ip6Of (a : U128) :
    _root_.Link.Nd.isUnspecified (ip6Of a) = decide (a = 0#u128) := by
  have h1 : ip6Of a = LinkWire.ip6 a.val := by rw [← LinkRfc.ip6At_beBytes]; rfl
  rw [h1, LinkNdAddressFacts.unspecified a.val a.hmax]
  exact decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]; rfl⟩

theorem isLoopback_ip6Of (a : U128) :
    _root_.Link.Nd.isLoopback (ip6Of a) = decide (a = 1#u128) := by
  unfold _root_.Link.Nd.isLoopback
  by_cases h : a = 1#u128
  · subst h; simp [ip6Of_one]
  · have hne : ip6Of a ≠ _root_.Link.Nd.loopback := by
      rw [← ip6Of_one]; exact fun e => h (ip6Of_inj e)
    simp [h, hne]

theorem ip6Of_allNodes : ip6Of nd.ALL_NODES = _root_.Link.Nd.allNodes := by
  decide +kernel

theorem ip6Of_allRouters : ip6Of nd.ALL_ROUTERS = _root_.Link.Nd.allRouters := by
  decide +kernel

theorem isMulticast_ip6Of (a : U128) :
    _root_.Link.Nd.isMulticast (ip6Of a) = decide (a.val / 2 ^ 120 = 0xff) := by
  unfold _root_.Link.Nd.isMulticast
  have h0 : (ip6Of a)[0] = _root_.Link.ofWire (Wire.byte (a.val / 256 ^ 15)) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get a.val 0 (by decide)
  rw [h0]
  have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
  rw [hpow]
  have hlt : a.val / 2 ^ 120 < 256 := by
    have := a.hBounds
    simp [UScalarTy.numBits] at this
    omega
  have hbyte : (_root_.Link.ofWire (Wire.byte (a.val / 2 ^ 120))).toNat = a.val / 2 ^ 120 := by
    have hv : (Wire.byte (a.val / 2 ^ 120)).val = a.val / 2 ^ 120 := by
      rw [Wire.byte_val, Nat.mod_eq_of_lt hlt]
    have hof : (_root_.Link.ofWire (Wire.byte (a.val / 2 ^ 120))).toNat =
        (Wire.byte (a.val / 2 ^ 120)).val := rfl
    rw [hof, hv]
  by_cases hm : a.val / 2 ^ 120 = 255
  · simp only [hm, decide_true]
    apply beq_iff_eq.mpr
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have h255 : (255 : UInt8).toBitVec.toNat = 255 := rfl
    rw [h255]
    rw [← hm]
    exact hbyte
  · simp only [hm, decide_false]
    apply beq_false_of_ne
    intro heq
    have := congrArg UInt8.toNat heq
    rw [hbyte] at this
    exact hm this

theorem from_be_bytes4_eq (a : Std.Array U8 4#usize) :
    bytes4 (core.num.U32.from_be_bytes a) = a.val.map _root_.Link.ofWire := by
  unfold bytes4
  rw [CodecMeaning.u32_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  have hl : a.val.length = 4 := a.property
  rw [hl] at h
  rw [h]

theorem from_be_bytes16_eq (a : Std.Array U8 16#usize) :
    bytes16 (core.num.U128.from_be_bytes a) = a.val.map _root_.Link.ofWire := by
  unfold bytes16
  rw [CodecMeaning.u128_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  have hl : a.val.length = 16 := a.property
  rw [hl] at h
  rw [h]

theorem ip6Of_from_be_bytes (a : Std.Array U8 16#usize) :
    (ip6Of (core.num.U128.from_be_bytes a)).toList = a.val.map _root_.Link.ofWire := by
  rw [ip6Of_toList, from_be_bytes16_eq]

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

theorem up_capacity_spec (s : ArrayLink) :
    fictionet_layer_link.Link.up_capacity Mem s = ok 32#usize := by
  rw [LinkEffect.up_capacity_of Mem (array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed_up.property]))

theorem _root_.LinkLayerArp.neighbours_len_eq (s : ArrayLink) :
    fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
  rw [LinkEffect.neighbours_len_of Mem (array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property]))

theorem _root_.LinkLayerNdCore.cache_len_eq (n : ArrayNd) :
    nd.Nd.cache_len Mem n = ok 8#usize := by
  rw [LinkEffect.cache_len_of Mem (array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.cache.property]))

theorem _root_.LinkLayerNdCore.routers_len_eq (n : ArrayNd) :
    nd.Nd.routers_len Mem n = ok 2#usize := by
  rw [LinkEffect.routers_len_of Mem (array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.routers.property]))

theorem advance_spec (s : ArrayLink) (now : U64) :
    fictionet_layer_link.Link.advance Mem s now =
      ok { s with now := if callNow now > s.now then callNow now else s.now } :=
  LinkEffect.advance_eq Mem s now

/-- `Link::wrapping6` first advances the clock, so a call at the time `call_time` gave is the same call. -/
theorem wrapping6_callNow (s : ArrayLink) (now : U64) (hop : U128) (out : Slice U8) :
    fictionet_layer_link.Link.wrapping6 Mem s (callNow now) hop out =
      fictionet_layer_link.Link.wrapping6 Mem s now hop out := by
  unfold fictionet_layer_link.Link.wrapping6
  rw [advance_spec, advance_spec, callNow_callNow]

/-- Native conditions for an exhausted row to be ready for the failure scan. -/
abbrev ArpFailureDue (row : Neighbour) (now : U64) : Prop :=
  LinkEffect.isPending row.kept ∧ row.sent = ARP_ATTEMPTS ∧ spaced row.asked now = ok true

private theorem failed4_place_loop_read (neighbours : Slice Neighbour) (now : U64) (address : U32) :
    ∀ (fuel : Nat) (index : Usize), neighbours.length - index.val = fuel →
      ∃ result, fictionet_layer_link.Link.failed4_place_loop now address neighbours index = ok result ∧
        result.val ≤ neighbours.length ∧
        (∀ h : result.val < neighbours.val.length,
          let row := neighbours.val[result.val]
          row.kept = .Empty ∧ row.address = address ∧ now.val < row.until.val) ∧
        (result.val < neighbours.length ↔ ∃ n ∈ neighbours.val.drop index.val,
          n.kept = .Empty ∧ n.address = address ∧ now.val < n.until.val) := by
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
    rw [fictionet_layer_link.Link.failed4_place_loop.eq_1, ite_eq_right stop]
    exact ⟨Slice.len neighbours, rfl, le_rfl, (fun h => (Nat.lt_irrefl _ h).elim),
      by simp [List.drop_eq_nil_iff.mpr past]⟩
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
    obtain ⟨rest, recurse, restBound, restRow, readRest⟩ := ih next (by omega)
    rw [fictionet_layer_link.Link.failed4_place_loop.eq_1, ite_eq_left step, read, Std.bind_ok]
    by_cases live : row.kept = .Empty ∧ row.address = address ∧ now.val < row.until.val
    · rw [live.1]
      have before : now < row.until := live.2.2
      simp only [Std.bind_ok, ↓reduceIte, live.2.1, before]
      exact ⟨index, rfl, inside.le, (by intro _; rwa [← entry]),
        fun _ => ⟨row, by simp [entries], live⟩, fun _ => inside⟩
    · have continued : rest.val < neighbours.length ↔ ∃ n ∈ neighbours.val.drop index.val,
          n.kept = .Empty ∧ n.address = address ∧ now.val < n.until.val := by
        rw [readRest, entries]
        constructor
        · rintro ⟨n, member, classified⟩
          exact ⟨n, List.mem_cons_of_mem _ member, classified⟩
        · rintro ⟨n, member, classified⟩
          rcases List.mem_cons.mp member with rfl | tail
          · exact (live classified).elim
          · exact ⟨n, tail, classified⟩
      refine ⟨rest, ?_, restBound, restRow, continued⟩
      cases kept : row.kept with
      | Empty =>
        simp only [Std.bind_ok, ↓reduceIte]
        by_cases same : row.address = address
        · have expired : ¬ now < row.until := fun active => live ⟨kept, same, active⟩
          simp [same, expired, increment, Std.bind_ok, recurse]
        · simp [same, increment, Std.bind_ok, recurse]
      | Wanted | Unresolved | Resolved =>
        simp [increment, Std.bind_ok, recurse]

/-- The cooldown scan selects a live failed row for this address, or returns the table length. -/
theorem failed4_place_read_at (s : ArrayLink) (now : U64) (target : U32) :
    ∃ place, fictionet_layer_link.Link.failed4_place Mem s now target = ok place ∧
      place.val ≤ s.neighbours.val.length ∧
      (∀ h : place.val < s.neighbours.val.length,
        let row := s.neighbours.val[place.val]
        row.kept = .Empty ∧ row.address = target ∧ now.val < row.until.val) ∧
      (place.val < s.neighbours.val.length ↔ ∃ row ∈ s.neighbours.val,
        row.kept = .Empty ∧ row.address = target ∧ now.val < row.until.val) := by
  obtain ⟨place, read, bound, selected, present⟩ := failed4_place_loop_read s.neighbours.to_slice now
    target s.neighbours.to_slice.length 0#usize (Nat.sub_zero _)
  refine ⟨place, ?_, ?_, ?_, ?_⟩
  · unfold fictionet_layer_link.Link.failed4_place
    rw [mem_nb_ref, Std.bind_ok]
    exact read
  · simpa only [Slice.length, Array.val_to_slice] using bound
  · simpa only [Array.val_to_slice] using selected
  · simpa only [Slice.length, Array.val_to_slice, show (0#usize).val = 0 by rfl, List.drop_zero] using present

/-- The native ARP lookup finds exactly the unexpired cooldown for this next hop. -/
theorem failed4_read_at (s : ArrayLink) (now : U64) (target : U32) :
    ∃ result, fictionet_layer_link.Link.failed4 Mem s now target = ok result ∧
      (result = true ↔ ∃ row ∈ s.neighbours.val,
        row.kept = .Empty ∧ row.address = target ∧ now.val < row.until.val) := by
  obtain ⟨place, read, _, _, present⟩ := failed4_place_read_at s now target
  refine ⟨decide (place < 8#usize), ?_, ?_⟩
  · unfold fictionet_layer_link.Link.failed4
    rw [read, Std.bind_ok, LinkLayerArp.neighbours_len_eq s, Std.bind_ok]
  · simpa only [decide_eq_true_eq, UScalar.lt_equiv, Array.property] using present

/-- A next hop in cooldown does not open a new ARP resolution round. -/
theorem resolve4_during_cooldown (s : ArrayLink) (now : U64) (target : U32)
    (cooling : ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = target ∧ now.val < row.until.val) :
    fictionet_layer_link.Link.resolve4 Mem s now target = ok s := by
  obtain ⟨group, groupRead, _⟩ :=
    LinkStationSend.ok_of_spec
      (LinkStationSend.arp_group4_spec Mem s s.ipv4_broadcasts.to_slice rfl target)
  obtain ⟨failed, read, reflects⟩ := failed4_read_at s now target
  have failedTrue : failed = true := reflects.mpr cooling
  subst failedTrue
  cases group with
  | true => exact (LinkEffect.resolve4_effect Mem s now target s).mpr (.group groupRead)
  | false => exact (LinkEffect.resolve4_effect Mem s now target s).mpr (.failed groupRead read)

/-- The native IPv4 query reads exactly the unexpired failure records. -/
theorem resolution_failed4_read (s : ArrayLink) (address : Std.Array U8 4#usize) :
    ∃ result, fictionet_layer_link.Link.resolution_failed Mem s (.V4 address) = ok result ∧
      (result = true ↔ ∃ row ∈ s.neighbours.val,
        row.kept = .Empty ∧ row.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.until.val) := by
  unfold fictionet_layer_link.Link.resolution_failed
  simpa only [lift, Std.bind_ok] using failed4_read_at s s.now (core.num.U32.from_be_bytes address)

/-- A native IPv4 cooldown returns a network refusal when no destination is resolved. -/
theorem header_refuses_failed4 (s : ArrayLink) (request : fictionet_interface_packets.Frame U32)
    (address : Std.Array U8 4#usize) (ethernet : s.medium = .Ethernet)
    (nextHop : request.next_hop = .V4 address) (fits : ¬ request.bytes > s.device_mtu)
    (unresolved : fictionet_layer_link.Link.destination Mem s (.V4 address) = ok none)
    (failure : ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.until.val) :
    LinkEffect.headerAnswer
      Mem s request = ok (.Never .LocalNetwork) := by
  obtain ⟨result, read, reflects⟩ := resolution_failed4_read s address
  have within : ¬ request.bytes > LinkEffect.sendMtu s request.next_hop := by
    rw [nextHop]; exact fits
  rw [reflects.mpr failure] at read
  exact (LinkEffect.header_effect Mem s request _).mpr (.v4 within ethernet nextHop (.failed unresolved read))

theorem advance_now_val (s : ArrayLink) (now : U64) :
    (if callNow now > s.now then callNow now else s.now).val =
      max s.now.val (min now.val (U64.max - 1)) := by
  rw [← callNow_val]
  split <;> rename_i h
  · have : s.now.val < (callNow now).val := h
    omega
  · have : ¬ s.now.val < (callNow now).val := h
    omega

end LinkLayerState

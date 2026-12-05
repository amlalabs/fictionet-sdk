import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkRfc

/-! # Link layer verification: state invariant, readings, and low-level helpers

Shared foundations for proving that `Link<Arrays>` refines `Link.Calls.rfc`
(`core/verification/rfc-form/RfcFormLinkCalls.lean`):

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerState

export Machines (callNow call_time_eq callNow_val callNow_of_lt callNow_callNow not_callNow_gt)

/-! ## Concrete `Arrays` memory -/

/-- `memory::Arrays`'s `Memory` instance. -/
abbrev Mem :=
  memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8

/-- `Link<Arrays>`. -/
abbrev ArrayLink :=
  fictionet_layer_link.Link memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array Owed 8#usize)

/-- `Nd<Arrays>`. -/
abbrev ArrayNd :=
  nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array Owed 8#usize)

/-- `Arenas<Arrays>`. -/
abbrev ArrayArenas :=
  memory.Arenas memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array Owed 8#usize)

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
@[simp] theorem mem_owed_ref (a : Std.Array Owed 8#usize) :
    Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref a = ok a.to_slice := rfl
@[simp] theorem mem_owed_mut (a : Std.Array Owed 8#usize) :
    Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut a =
      Array.Insts.CoreConvertAsMutSlice.as_mut a := rfl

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

/-- Reading the native broadcast array as the station's directed broadcast configuration. -/
def readArpBroadcasts (s : ArrayLink) : List _root_.Link.Bytes :=
  s.ipv4_broadcasts.val.map bytes4

/-- Agreement on entries the native link can treat as directed broadcasts. -/
def ArpBroadcastsAgree (s : ArrayLink) (cfg : _root_.Link.Station.Config) : Prop :=
  ∀ address : U32, (address &&& 3#u32) = 3#u32 →
    (bytes4 address ∈ cfg.ipv4Broadcasts ↔ address ∈ s.ipv4_broadcasts.val)

theorem arpBroadcastsAgree_of_read (s : ArrayLink) (cfg : _root_.Link.Station.Config)
    (settings : cfg.ipv4Broadcasts = readArpBroadcasts s) : ArpBroadcastsAgree s cfg := by
  intro address _
  rw [settings]
  unfold readArpBroadcasts
  constructor
  · intro present
    obtain ⟨other, member, value⟩ := List.mem_map.mp present
    rwa [bytes4_inj value] at member
  · intro member
    exact List.mem_map.mpr ⟨address, member, rfl⟩

/-- The station and native link classify the same IPv4 ARP groups when they read the same interface broadcasts. -/
theorem arp_group4_matches_station (s : ArrayLink) (cfg : _root_.Link.Station.Config)
    (configured : ArpBroadcastsAgree s cfg) (address : U32) :
    fictionet_layer_link.Link.arp_group4 Mem s address = ok (cfg.ipv4ArpGroup (bytes4 address)) := by
  obtain ⟨result, native, reflects⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s address)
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
      ((address &&& 3#u32) = 3#u32 ∧ address ∈ s.ipv4_broadcasts.val) := by
    rw [low]
    exact ⟨fun ⟨mask, listed⟩ => ⟨mask, (configured address mask).mp listed⟩,
      fun ⟨mask, listed⟩ => ⟨mask, (configured address mask).mpr listed⟩⟩
  have reflectsCfg : cfg.ipv4ArpGroup (bytes4 address) = true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ s.ipv4_broadcasts.val := by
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

theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits, UScalar.max, UScalar.size, UScalarTy.numBits]

theorem u64_max_nat : U64.max = 2 ^ 64 - 1 := by
  simp [U64.max, U64.rMax, U64.numBits, UScalar.max, UScalar.size, UScalarTy.numBits]

theorem u64_saturating_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have hlt : max 0 (x.bv.toNat - y.bv.toNat) < 2 ^ UScalarTy.U64.numBits := by
    have := x.hBounds
    simp only [UScalarTy.numBits, UScalar.val] at this ⊢
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.zero_max]

theorem u64_saturating_add_val (x y : U64) :
    (core.num.U64.saturating_add x y).val = min U64.max (x.val + y.val) := by
  have h := UScalar.saturating_add_val_eq x y
  change (core.num.U64.saturating_add x y).val = min (UScalar.max .U64) (x.val + y.val) at h
  have hmax : (UScalar.max .U64 : Nat) = U64.max := by
    simp [UScalar.max, U64.max, U64.rMax, U64.numBits, UScalar.size, UScalarTy.numBits]
  omega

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

theorem elapsed_spec (now since duration : U64) :
    elapsed now since duration = ok (decide (since.val + duration.val ≤ now.val)) := by
  unfold elapsed
  simp only [lift, bind_ok]
  have hsub := u64_saturating_sub_val now since
  by_cases h1 : now ≥ since
  · have h1' : since.val ≤ now.val := by scalar_tac
    by_cases h2 : core.num.U64.saturating_sub now since ≥ duration
    · have h2' : duration.val ≤ now.val - since.val := by
        have : duration.val ≤ (core.num.U64.saturating_sub now since).val := by scalar_tac
        omega
      simp [h1, h2, show since.val + duration.val ≤ now.val by omega]
    · have h2' : ¬ duration.val ≤ now.val - since.val := by
        intro hc; apply h2; scalar_tac
      simp [h1, h2, show ¬ since.val + duration.val ≤ now.val by omega]
  · have h1' : ¬ since.val ≤ now.val := by intro hc; apply h1; scalar_tac
    simp [h1, show ¬ since.val + duration.val ≤ now.val by omega]

theorem when_elapsed_spec (w : When) (now duration : U64) :
    when_elapsed w now duration =
      ok (match w with | .Never => true | .At t => decide (t.val + duration.val ≤ now.val)) := by
  cases w with
  | Never => rfl
  | At t => unfold when_elapsed; exact elapsed_spec now t duration

/-- The `When` ready time in `Nat`. -/
def whenReady (w : When) (d : Nat) : Nat :=
  match w with
  | .Never => 0
  | .At t => min U64.max (t.val + d)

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

theorem when_ready_at_spec (w : When) (duration : U64) :
    ∃ r, when_ready_at w duration = ok r ∧
      r.val = match w with | .Never => 0 | .At t => min U64.max (t.val + duration.val) := by
  cases w with
  | Never => exact ⟨0#u64, rfl, rfl⟩
  | At t =>
    unfold when_ready_at
    exact ⟨core.num.U64.saturating_add t duration, rfl, u64_saturating_add_val t duration⟩

theorem after_spec (at' size : Usize) (h : at'.val < size.val) (hsize : size.val ≤ Usize.max) :
    ∃ r, after at' size = ok r ∧ r.val = (at'.val + 1) % size.val := by
  have sp : after at' size ⦃ r => r.val = (at'.val + 1) % size.val ⦄ := by
    unfold after
    step*
    · rw [i_post, Nat.mod_eq_of_lt (by scalar_tac)]
    · have : at'.val + 1 = size.val := by scalar_tac
      rw [this, Nat.mod_self]; rfl
  exact LinkStationSend.ok_of_spec sp

theorem resolution_notices_spec : RESOLUTION_NOTICES = ok 16#usize := by
  unfold RESOLUTION_NOTICES NEIGHBOURS nd.NEIGHBOURS6
  obtain ⟨sum, run, value⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := 8#usize) (y := 8#usize) (by scalar_tac))
  have exactSum : sum = 16#usize := by scalar_tac
  simpa only [exactSum] using run

theorem up_capacity_spec : UP_CAPACITY = ok 32#usize := by
  unfold UP_CAPACITY
  rw [resolution_notices_spec, Std.bind_ok]
  unfold OWED_UP
  obtain ⟨sum, run, value⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := 16#usize) (y := 16#usize) (by scalar_tac))
  have exactSum : sum = 32#usize := by scalar_tac
  simpa only [exactSum] using run

theorem advance_spec (s : ArrayLink) (now : U64) :
    fictionet_layer_link.Link.advance Mem s now =
      ok { s with now := if callNow now > s.now then callNow now else s.now } := by
  unfold fictionet_layer_link.Link.advance
  rw [call_time_eq, Std.bind_ok]
  split <;> rfl

/-- `Link::wrapping6` first advances the clock, so a call at the time `call_time` gave is the same call. -/
theorem wrapping6_callNow (s : ArrayLink) (now : U64) (hop : U128) (out : Slice U8) :
    fictionet_layer_link.Link.wrapping6 Mem s (callNow now) hop out =
      fictionet_layer_link.Link.wrapping6 Mem s now hop out := by
  unfold fictionet_layer_link.Link.wrapping6
  rw [advance_spec, advance_spec, callNow_callNow]

/-- Native conditions for an exhausted row to be ready for the failure scan. -/
abbrev ArpFailureDue (row : Neighbour) (now : U64) : Prop :=
  row.kept = .Unresolved ∧ row.sent = ARP_ATTEMPTS ∧ spaced row.asked now = ok true

theorem fail_due_arp_skip (s : ArrayLink) (t : U64) (index : Usize) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row)
    (blocked : s.owed_up_len.val = 32 ∨ ¬ ArpFailureDue row t) :
    ∃ next, next.val = index.val + 1 ∧
      fictionet_layer_link.Link.fail_due_arp_loop Mem s t index =
        fictionet_layer_link.Link.fail_due_arp_loop Mem s t next := by
  obtain ⟨slotBound, rowValue⟩ := List.getElem?_eq_some_iff.mp entry
  have size : s.neighbours.val.length = 8 := s.neighbours.property
  have naturalBound : index.val < 8 := by omega
  have count : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, size]
  have atEntry : index < 8#usize := by scalar_tac
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice] using slotBound
  obtain ⟨item, read, itemValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have itemIsRow : item = row :=
    (by simpa only [Array.val_to_slice] using itemValue : item = _).trans rowValue
  rw [itemIsRow] at read
  obtain ⟨next, add, nextVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  refine ⟨next, nextVal, ?_⟩
  rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_left atEntry]
  simp only [array_as_ref_eq, read, Std.bind_ok]
  cases kept : row.kept with
  | Empty | Resolved => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, add]
  | Unresolved =>
    by_cases attempts : row.sent = ARP_ATTEMPTS
    · have elapsed : spaced row.asked t = ok
          (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ t.val)) := by
        unfold spaced
        exact when_elapsed_spec _ _ _
      cases due : (match row.asked with
          | .Never => true
          | .At since => decide (since.val + RETRY_MS.val ≤ t.val)) with
      | false =>
        rw [due] at elapsed
        simp only [Std.bind_ok, attempts, elapsed, Bool.false_eq_true, ↓reduceIte, add]
      | true =>
        rw [due] at elapsed
        have full := blocked.resolve_right (fun noDue => noDue ⟨kept, attempts, elapsed⟩)
        have refuse : fictionet_layer_link.Link.queue_up Mem s (.Unreachable4 row.address) 32#usize =
            ok (false, s) := by
          unfold fictionet_layer_link.Link.queue_up
          have room : ¬ (s.owed_up_len < 32#usize) := by
            scalar_tac
          rw [ite_eq_right room]
        simp only [Std.bind_ok, attempts, elapsed, ↓reduceIte, up_capacity_spec, refuse, Bool.false_eq_true, add]
        change (ok s >>= fun state => fictionet_layer_link.Link.fail_due_arp_loop Mem state t next) = _
        simp only [Bind.bind, Std.bind_ok]
    · simp only [Std.bind_ok, attempts, ↓reduceIte, add]

/-- The ARP scan preserves pending work when the notice queue is full or no row is due. -/
theorem fail_due_arp_stalled (s : ArrayLink) (t : U64)
    (blocked : s.owed_up_len.val = 32 ∨ ∀ row ∈ s.neighbours.val, ¬ ArpFailureDue row t) :
    fictionet_layer_link.Link.fail_due_arp Mem s t = ok s := by
  have size : s.neighbours.val.length = 8 := s.neighbours.property
  have count : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, size]
  have scan : ∀ (fuel : Nat) (index : Usize), 8 - index.val = fuel →
      fictionet_layer_link.Link.fail_due_arp_loop Mem s t index = ok s := by
    intro fuel
    induction fuel with
    | zero =>
      intro index remaining
      have atEnd : ¬ index < 8#usize := by scalar_tac
      rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right atEnd]
    | succ fuel ih =>
      intro index remaining
      have bound : index.val < s.neighbours.val.length := by omega
      let row := s.neighbours.val[index.val]'bound
      have entry : s.neighbours.val[index.val]? = some row := List.getElem?_eq_getElem bound
      obtain ⟨next, nextVal, skipped⟩ :=
        fail_due_arp_skip s t index row entry (blocked.imp_right fun noDue => noDue row (List.getElem_mem _))
      rw [skipped]
      exact ih next (by omega)
  exact scan 8 0#usize rfl

theorem fail_due_arp_empty (s : ArrayLink) (t : U64)
    (empty : ∀ n ∈ s.neighbours.val, n.kept = .Empty) :
    fictionet_layer_link.Link.fail_due_arp Mem s t = ok s :=
  fail_due_arp_stalled s t (Or.inr (fun n member due => by
    have kept := due.1
    rw [empty n member] at kept
    cases kept))

/-- A neighbour slot with a live resolution or cooldown cannot be reused. -/
theorem free_arp_neighbour_read (s : ArrayLink) (index : Usize) (now : U64) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row) :
    ∃ free, fictionet_layer_link.Link.free Mem s index now = ok free ∧
      (free = true ↔ row.kept ≠ .Unresolved ∧ row.until.val ≤ now.val ∧
        (match row.asked with
          | .Never => True
          | .At asked => asked.val + RETRY_MS.val ≤ now.val)) := by
  obtain ⟨bound, rowValue⟩ := List.getElem?_eq_some_iff.mp entry
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice] using bound
  obtain ⟨item, read, itemValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have suchRow : item = row := by
    exact (by simpa only [Array.val_to_slice] using itemValue : item = _).trans rowValue
  rw [suchRow] at read
  have within : ¬ (index ≥ Slice.len s.neighbours.to_slice) := by
    have length : (Slice.len s.neighbours.to_slice).val = s.neighbours.to_slice.length := rfl
    scalar_tac
  let isSpaced := match row.asked with
    | .Never => true
    | .At asked => decide (asked.val + RETRY_MS.val ≤ now.val)
  have elapsed : spaced row.asked now = ok isSpaced := by
    unfold spaced
    exact when_elapsed_spec _ _ _
  have held : fictionet_layer_link.Link.held Mem s index now =
      ok (match row.kept with
        | .Resolved => decide (now.val < row.until.val)
        | _ => false) := by
    unfold fictionet_layer_link.Link.held
    rw [mem_nb_ref, Std.bind_ok, ite_eq_right within, read, Std.bind_ok]
    cases row.kept <;> simp [Bind.bind, Std.bind_ok]
  unfold fictionet_layer_link.Link.free
  rw [held, Std.bind_ok]
  cases kept : row.kept with
  | Unresolved => exact ⟨false, by simp [mem_nb_ref, read, kept], by simp⟩
  | Empty =>
    by_cases past : row.until.val ≤ now.val
    · refine ⟨isSpaced, by simp [mem_nb_ref, read, kept, elapsed, past], ?_⟩
      cases when : row.asked <;> simp [isSpaced, when, past]
    · exact ⟨false, by simp [mem_nb_ref, read, kept, past], by simp [past]⟩
  | Resolved =>
    by_cases past : row.until.val ≤ now.val
    · refine ⟨isSpaced, by simp [mem_nb_ref, read, kept, elapsed, show ¬ now.val < row.until.val by omega], ?_⟩
      cases when : row.asked <;> simp [isSpaced, when, past]
    · exact ⟨false, by simp [show now.val < row.until.val by omega], by simp [past]⟩

/-- What `first_fresh_arp_neighbour_read` gives about `index`. -/
structure FirstFreshArpNeighbourReadPost (s : ArrayLink) (index : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.first_empty Mem s = ok index
  le : index.val ≤ 8
  found : (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
      row.kept = .Empty ∧ row.until = 0#u64)
  before : (∀ prior, prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
      ¬ (row.kept = .Empty ∧ row.until = 0#u64))

/-- The first empty scan skips slots which still carry a cooldown deadline. -/
theorem first_fresh_arp_neighbour_read (s : ArrayLink) :
    ∃ index, FirstFreshArpNeighbourReadPost s index := by
  have size : s.neighbours.val.length = 8 := s.neighbours.property
  have sliceSize : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, size]
  have scan : ∀ (fuel : Nat) (at' : Usize), 8 - at'.val = fuel → at'.val ≤ 8 →
      ∃ index, fictionet_layer_link.Link.first_empty_loop s.neighbours.to_slice at' = ok index ∧
        at'.val ≤ index.val ∧ index.val ≤ 8 ∧
        (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
          row.kept = .Empty ∧ row.until = 0#u64) ∧
        (∀ prior, at'.val ≤ prior → prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
          ¬ (row.kept = .Empty ∧ row.until = 0#u64)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro at' remaining bound
      have atEnd : ¬ at' < 8#usize := by scalar_tac
      rw [fictionet_layer_link.Link.first_empty_loop.eq_1, sliceSize, ite_eq_right atEnd]
      exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac,
        fun small => by scalar_tac, fun prior lower upper => by scalar_tac⟩
    | succ fuel ih =>
      intro at' remaining bound
      have inside : at' < 8#usize := by scalar_tac
      rw [fictionet_layer_link.Link.first_empty_loop.eq_1, sliceSize, ite_eq_left inside]
      have memberBound : at'.val < s.neighbours.val.length := by rw [size]; omega
      obtain ⟨row, read, item⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.neighbours.to_slice at'
          (by simpa [Slice.length, Array.val_to_slice] using memberBound))
      rw [read, Std.bind_ok]
      have entry : s.neighbours.val[at'.val]? = some row := by
        rw [List.getElem?_eq_getElem memberBound]
        simp only [Array.val_to_slice] at item
        rw [item]
      by_cases fresh : row.kept = .Empty ∧ row.until = 0#u64
      · simp only [fresh.1, fresh.2, Std.bind_ok, ↓reduceIte]
        exact ⟨at', rfl, le_refl _, bound, fun _ => ⟨row, entry, fresh⟩, by omega⟩
      · obtain ⟨next, add, nextValue⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
        obtain ⟨index, finished, fromNext, upper, found, skipped⟩ :=
          ih next (by scalar_tac) (by scalar_tac)
        refine ⟨index, ?_, by omega, upper, found, ?_⟩
        · cases kept : row.kept with
          | Empty =>
            have cooled : row.until ≠ 0#u64 := fun h => fresh ⟨kept, h⟩
            simp only [kept, Std.bind_ok, cooled, ↓reduceIte, add, finished]
          | Unresolved | Resolved =>
            simp only [kept, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, add, finished]
        · intro prior lower earlier candidate candidateEntry
          by_cases current : prior = at'.val
          · rw [current, entry, Option.some.injEq] at candidateEntry
            rw [← candidateEntry]
            exact fresh
          · exact skipped prior (by scalar_tac) earlier candidate candidateEntry
  obtain ⟨index, run, -, bound, found, skipped⟩ := scan 8 0#usize (by decide) (by decide)
  have before := fun prior => skipped prior (Nat.zero_le _)
  refine ⟨index, { run := ?_, le := bound, found := found, before := before }⟩
  unfold fictionet_layer_link.Link.first_empty
  rw [mem_nb_ref, Std.bind_ok, run]

/-- The native time and status conditions for recycling an ARP row. -/
abbrev ArpSlotReusable (row : Neighbour) (now : U64) : Prop :=
  row.kept ≠ .Unresolved ∧ row.until.val ≤ now.val ∧
    (match row.asked with
      | .Never => True
      | .At asked => asked.val + RETRY_MS.val ≤ now.val)

private theorem first_reusable_arp_neighbour_read (s : ArrayLink) (now : U64) :
    ∀ (fuel : Nat) (at' : Usize), 8 - at'.val = fuel → at'.val ≤ 8 →
      ∃ index, fictionet_layer_link.Link.first_free_loop Mem s now 8#usize at' = ok index ∧
        at'.val ≤ index.val ∧ index.val ≤ 8 ∧
        (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧ ArpSlotReusable row now) ∧
        (∀ prior, at'.val ≤ prior → prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
          ¬ ArpSlotReusable row now) := by
  intro fuel
  induction fuel with
  | zero =>
    intro at' remaining bound
    have atEnd : ¬ at' < 8#usize := by scalar_tac
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, ite_eq_right atEnd]
    exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac,
      fun small => by scalar_tac, fun prior lower upper => by scalar_tac⟩
  | succ fuel ih =>
    intro at' remaining bound
    have inside : at' < 8#usize := by scalar_tac
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, ite_eq_left inside]
    have inArena : at'.val < s.neighbours.val.length := by
      have size : s.neighbours.val.length = 8 := s.neighbours.property
      omega
    let row := s.neighbours.val[at'.val]'inArena
    have entry : s.neighbours.val[at'.val]? = some row := List.getElem?_eq_getElem inArena
    obtain ⟨free, read, reflects⟩ := free_arp_neighbour_read s at' now row entry
    rw [read, Std.bind_ok]
    cases free with
    | true =>
      exact ⟨at', rfl, le_refl _, bound, fun _ => ⟨row, entry, reflects.mp rfl⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨next, add, nextValue⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [add, Std.bind_ok]
      obtain ⟨index, run, lower, upper, found, skipped⟩ := ih next (by scalar_tac) (by scalar_tac)
      refine ⟨index, run, by omega, upper, found, ?_⟩
      intro prior fromAt earlier candidate candidateEntry
      by_cases current : prior = at'.val
      · rw [current, entry, Option.some.injEq] at candidateEntry
        rw [← candidateEntry]
        exact fun reusable => Bool.noConfusion (reflects.mpr reusable)
      · exact skipped prior (by scalar_tac) earlier candidate candidateEntry

/-- What `free_arp_place_read` gives about `index`. -/
structure FreeArpPlaceReadPost (s : ArrayLink) (now : U64) (index : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.free_place Mem s now = ok index
  le : index.val ≤ 8
  found : (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
      (row.kept = .Empty ∧ row.until = 0#u64 ∨ ArpSlotReusable row now))
  full : (index.val = 8 → ∀ row ∈ s.neighbours.val,
      ¬ (row.kept = .Empty ∧ row.until = 0#u64) ∧ ¬ ArpSlotReusable row now)

/-- Slot selection uses a fresh row before considering reusable expired rows. -/
theorem free_arp_place_read (s : ArrayLink) (now : U64) :
    ∃ index, FreeArpPlaceReadPost s now index := by
  have count : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  obtain ⟨fresh, freshPost⟩ := first_fresh_arp_neighbour_read s
  have scan := freshPost.run
  have freshBound := freshPost.le
  have foundFresh := freshPost.found
  have skippedFresh := freshPost.before
  by_cases inside : fresh < 8#usize
  · refine ⟨fresh, { run := ?_, le := freshBound, found := ?_, full := fun full => by scalar_tac }⟩
    · unfold fictionet_layer_link.Link.free_place
      rw [scan, Std.bind_ok, count, Std.bind_ok, ite_eq_left inside]
    · intro small
      obtain ⟨row, entry, freshRow⟩ := foundFresh small
      exact ⟨row, entry, Or.inl freshRow⟩
  · obtain ⟨index, run, -, upper, found, skipped⟩ :=
      first_reusable_arp_neighbour_read s now 8 0#usize (by decide) (by decide)
    refine ⟨index, { run := ?_, le := upper, found := ?_, full := ?_ }⟩
    · unfold fictionet_layer_link.Link.free_place
      rw [scan, Std.bind_ok, count, Std.bind_ok, ite_eq_right inside]
      unfold fictionet_layer_link.Link.first_free
      rw [count, Std.bind_ok]
      exact run
    · intro small
      obtain ⟨row, entry, reusable⟩ := found small
      exact ⟨row, entry, Or.inr reusable⟩
    · intro atEnd row member
      obtain ⟨prior, bound, rfl⟩ := List.getElem_of_mem member
      have real : prior < 8 := by
        have size : s.neighbours.val.length = 8 := s.neighbours.property
        omega
      have entry := List.getElem?_eq_getElem (l := s.neighbours.val) bound
      exact ⟨skippedFresh prior (by scalar_tac) _ entry, skipped prior (Nat.zero_le _) (by omega) _ entry⟩

private theorem failed4_loop_read (neighbours : Slice Neighbour) (now : U64) (address : U32) :
    ∀ (fuel : Nat) (index : Usize), neighbours.length - index.val = fuel →
      ∃ result, fictionet_layer_link.Link.failed4_loop now address neighbours index = ok result ∧
        (result = true ↔ ∃ n ∈ neighbours.val.drop index.val,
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
    by_cases live : row.kept = .Empty ∧ row.address = address ∧ now.val < row.until.val
    · rw [live.1]
      have before : now < row.until := live.2.2
      simp only [Std.bind_ok, ↓reduceIte, live.2.1, before]
      exact ⟨true, rfl, fun _ => ⟨row, by simp [entries], live⟩, fun _ => rfl⟩
    · have continued : rest = true ↔ ∃ n ∈ neighbours.val.drop index.val,
          n.kept = .Empty ∧ n.address = address ∧ now.val < n.until.val := by
        rw [readRest, entries]
        constructor
        · rintro ⟨n, member, classified⟩
          exact ⟨n, List.mem_cons_of_mem _ member, classified⟩
        · rintro ⟨n, member, classified⟩
          rcases List.mem_cons.mp member with rfl | tail
          · exact (live classified).elim
          · exact ⟨n, tail, classified⟩
      refine ⟨rest, ?_, continued⟩
      cases kept : row.kept with
      | Empty =>
        simp only [Std.bind_ok, ↓reduceIte]
        by_cases same : row.address = address
        · have expired : ¬ now < row.until := fun active => live ⟨kept, same, active⟩
          simp [same, expired, increment, Std.bind_ok, recurse]
        · simp [same, increment, Std.bind_ok, recurse]
      | Unresolved | Resolved =>
        simp [increment, Std.bind_ok, recurse]

/-- The native ARP lookup finds exactly the unexpired cooldown for this next hop. -/
theorem failed4_read_at (s : ArrayLink) (now : U64) (target : U32) :
    ∃ result, fictionet_layer_link.Link.failed4 Mem s now target = ok result ∧
      (result = true ↔ ∃ row ∈ s.neighbours.val,
        row.kept = .Empty ∧ row.address = target ∧ now.val < row.until.val) := by
  obtain ⟨result, read, exactRead⟩ := failed4_loop_read s.neighbours.to_slice now
    target s.neighbours.to_slice.length 0#usize (Nat.sub_zero _)
  refine ⟨result, ?_, ?_⟩
  · unfold fictionet_layer_link.Link.failed4
    rw [mem_nb_ref, Std.bind_ok]
    exact read
  · simpa only [Array.val_to_slice, show (0#usize).val = 0 by rfl, List.drop_zero] using exactRead

/-- A next hop in cooldown does not open a new ARP resolution round. -/
theorem resolve4_during_cooldown (s : ArrayLink) (now : U64) (target : U32)
    (cooling : ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = target ∧ now.val < row.until.val) :
    fictionet_layer_link.Link.resolve4 Mem s now target = ok s := by
  obtain ⟨group, groupRead, _⟩ := LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s target)
  obtain ⟨failed, read, reflects⟩ := failed4_read_at s now target
  unfold fictionet_layer_link.Link.resolve4
  rw [groupRead, Std.bind_ok]
  cases group <;> simp [read, reflects.mpr cooling, Std.bind_ok]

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
    (nextHop : request.next_hop = .V4 address) (fits : ¬ request.bytes > MTU)
    (unresolved : fictionet_layer_link.Link.destination Mem s (.V4 address) = ok none)
    (failure : ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.until.val) :
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Mem s request = ok (.Never .LocalNetwork) := by
  obtain ⟨result, read, reflects⟩ := resolution_failed4_read s address
  rw [LinkStationSend.header_eth Mem s request address ethernet nextHop, ite_eq_right fits,
    unresolved, Std.bind_ok, read, reflects.mpr failure]
  simp [core.option.Option.is_some, Std.bind_ok]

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
